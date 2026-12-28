#!/usr/bin/env lua
-- law_check.lua — validates a law catalog (laws.lua) against the real harness.
-- ============================================================================
-- Read-only by construction: it opens repo files, runs one read-only git
-- command (`git diff --stat -- crates/`), and writes nothing anywhere.
--
--   usage: lua law_check.lua [--strict] [--audit] [--quiet] [REPO_ROOT]
--
--   default REPO_ROOT: /home/halim/workspace/lua_llvm
--   --strict   hygiene-observed violations (e.g. dirty crates/) fail the run
--   --audit    additionally report COMPILE_DIFF_ALLOWED entries no law claims
--   --quiet    only problems and the summary
--
-- Verdicts per law:
--   OK          every trigger resolved (skips noted)
--   UNENFORCED  no resolvable harness trigger (non-residual law)
--   ROTTED      a scope path, anchor needle, or trigger no longer exists
--   RESIDUAL    residual law with no live trigger (by design)
--   SCHEMA      the record itself is malformed
--
-- Local stores lock/ and tests/goldens/ are gitignored generated state: a
-- missing STORE is a SKIP (fresh-clone condition, README §5), not rot; a
-- missing entry inside a present store is rot. tests/census/ is tracked, so
-- a missing snapshot is rot.

local REPO
local STRICT, AUDIT, QUIET = false, false, false
for _, a in ipairs(arg) do
  if a == "--strict" then STRICT = true
  elseif a == "--audit" then AUDIT = true
  elseif a == "--quiet" then QUIET = true
  elseif REPO == nil then REPO = a
  end
end
-- default: the directory this script lives in (the repo root when checked
-- in beside conf.lua) — a law check that only works from one absolute
-- path would be a law about one machine
REPO = REPO or ((arg[0] or "./"):match("^(.*[/\\])") or "./")

-- ---------------------------------------------------------------- helpers

local function path(p) return REPO .. "/" .. p end

local function read_file(p)
  local f = io.open(p, "r")
  if not f then return nil end
  local c = f:read("*a")
  f:close()
  return c
end

-- io.open on a directory succeeds (r-only) on Linux; "dir/." only for dirs
local function exists(p)
  local f = io.open(p, "r")
  if f then f:close() return true end
  return false
end

local function is_dir(p)
  local f = io.open(p .. "/.", "r")
  if f then f:close() return true end
  return false
end

local function split_lines(s)
  local t = {}
  if not s then return t end
  s = s:gsub("\r\n", "\n")
  for line in (s .. "\n"):gmatch("(.-)\n") do table.insert(t, line) end
  return t
end

-- decode a Lua double-quoted string literal body (the subset the harness
-- uses): \\ \" \' \n \t \r pass through; everything else is literal
-- (notably %-: Lua string literals do not interpret it, and the refusal
-- patterns NEED it literal)
local function unescape(s)
  local out = {}
  local i, n = 1, #s
  while i <= n do
    local c = s:sub(i, i)
    if c == "\\" and i < n then
      local e = s:sub(i + 1, i + 1)
      local map = { ["\\"] = "\\", ['"'] = '"', ["'"] = "'",
                    n = "\n", t = "\t", r = "\r" }
      out[#out + 1] = map[e] or e
      i = i + 2
    else
      out[#out + 1] = c
      i = i + 1
    end
  end
  return table.concat(out)
end

-- --------------------------------------------------- conf.lua parse_pins
-- Port of conf.lua:104-176 (the pin grammar): the EXPECT family regex
-- admits digits in the tail; other metadata keys stay CAPS/underscore.

local function parse_pins(content)
  local pins = { expect = {}, expect_lua54 = {}, build_fail = {}, panic = {},
                 unknown = {}, flags = nil, args = nil, xfail = nil }
  local function splitlines(s)
    local t = {}
    if s == "" then return t end
    s = s:gsub("\r\n", "\n"):gsub("\r", "\n")
    if s:sub(-1) == "\n" then s = s:sub(1, -2) end
    for line in (s .. "\n"):gmatch("(.-)\n") do table.insert(t, line) end
    return t
  end
  for _, line in ipairs(splitlines(content)) do
    local prefix, rest = line:match("^%s*%-%-%s*(EXPECT[_A-Z0-9]*):%s?(.*)$")
    local key
    if not prefix then key, rest = line:match("^%s*%-%-%s*([A-Z][A-Z_]*):%s*(.*)$") end
    if prefix then
      if prefix == "EXPECT" then table.insert(pins.expect, rest)
      elseif prefix == "EXPECT_LUA54" then table.insert(pins.expect_lua54, rest)
      elseif prefix == "EXPECT_BUILD_FAIL" then table.insert(pins.build_fail, rest)
      elseif prefix == "EXPECT_PANIC" then table.insert(pins.panic, rest)
      else table.insert(pins.unknown, prefix) end
    elseif key == "FLAGS" then pins.flags = rest
    elseif key == "ARGS" then pins.args = rest
    elseif key == "XFAIL" then pins.xfail = rest
    end
  end
  return pins
end

local KIND_OF_PIN = {
  EXPECT = "expect", EXPECT_LUA54 = "expect_lua54",
  EXPECT_BUILD_FAIL = "build_fail", EXPECT_PANIC = "panic",
}

-- --------------------------------------- test.lua table/extract machinery

-- Extract `local NAME = { ... }` entries `key = "value"` from test.lua,
-- scanning from the declaration line until a line whose first char is `}`.
local function extract_string_table(test_lua, name)
  local out, inside = {}, false
  for _, line in ipairs(split_lines(test_lua)) do
    if not inside then
      if line:match("^%s*local " .. name .. " = {") then inside = true end
    else
      if line:match("^}") then break end
      if not line:match("^%s*%-%-") then
        local k, v = line:match('^%s*([%w_]+)%s*=%s*"(.*)"%s*,?%s*$')
        if k then out[k] = unescape(v) end
      end
    end
  end
  return out, inside
end

-- Extract CATALOG law ids (test.lua:901-918): scan from `local CATALOG = {`
-- to `local CATALOG_BY_ID`.
local function extract_catalog_ids(test_lua)
  local out, inside = {}, false
  for _, line in ipairs(split_lines(test_lua)) do
    if not inside then
      if line:match("^local CATALOG = {") then inside = true end
    else
      if line:match("^local CATALOG_BY_ID") then break end
      local id = line:match('id%s*=%s*"([^"]*)"')
      if id then out[id] = true end
    end
  end
  return out, inside
end

-- ------------------------------------------------------------ resolution

local tests_lua = read_file(path("test.lua"))
if not tests_lua then
  io.stderr:write("law_check: cannot read test.lua under " .. REPO .. "\n")
  os.exit(2)
end

local CD_ALLOWED, cd_found = extract_string_table(tests_lua, "COMPILE_DIFF_ALLOWED")
local CATALOG_IDS, cat_found = extract_catalog_ids(tests_lua)

local function table_len(t)
  local n = 0
  for _ in pairs(t) do n = n + 1 end
  return n
end

-- case pin cache: cases/<name>.lua -> pins
local pin_cache = {}
local function pins_of_case(name)
  if pin_cache[name] == nil then
    local text = read_file(path("cases/" .. name .. ".lua"))
    if not text then
      pin_cache[name] = false
    else
      pin_cache[name] = parse_pins(text)
    end
  end
  return pin_cache[name]
end

-- needle search: a file, or all *.rs under a directory
local function contains_needle(relpath, needle)
  local p = path(relpath)
  if is_dir(p) then
    local ls = io.popen("find '" .. p .. "' -name '*.rs' -type f 2>/dev/null")
    local hit = false
    for f in ls:lines() do
      local text = read_file(f)
      if text and text:find(needle, 1, true) then hit = true break end
    end
    ls:close()
    return hit
  end
  local text = read_file(p)
  return text ~= nil and text:find(needle, 1, true) ~= nil
end

-- resolve one trigger -> "ok" | "skip" | "fail", message
local function resolve_trigger(t)
  local keys, kind = 0, nil
  for k in pairs(t) do keys = keys + 1 kind = k end
  if keys ~= 1 then
    return "fail", "trigger must have exactly one key (got " .. keys .. ")"
  end
  local v = t[kind]

  if kind == "compile_diff" then
    if type(v) ~= "table" or not v.case or not v.pattern then
      return "fail", "compile_diff needs { case, pattern }"
    end
    if not cd_found then return "fail", "COMPILE_DIFF_ALLOWED not found in test.lua" end
    local pat = CD_ALLOWED[v.case]
    if pat == nil then
      return "fail", "no COMPILE_DIFF_ALLOWED entry for case '" .. v.case .. "'"
    end
    if pat ~= v.pattern then
      return "fail", "pattern mismatch for '" .. v.case .. "': law says '"
        .. v.pattern .. "', test.lua says '" .. pat .. "'"
    end
    if not exists(path("want_cases/" .. v.case .. ".lua")) then
      return "fail", "want_cases/" .. v.case .. ".lua missing"
    end
    return "ok", "allowlist entry matches exactly; case present"

  elseif kind == "case" then
    if type(v) ~= "table" or not v.name or not v.pin or not v.pattern then
      return "fail", "case needs { name, pin, pattern }"
    end
    local pins = pins_of_case(v.name)
    if not pins then return "fail", "cases/" .. v.name .. ".lua missing" end
    local bucket = KIND_OF_PIN[v.pin]
    if not bucket then return "fail", "unknown pin kind '" .. v.pin .. "'" end
    for _, p in ipairs(pins[bucket]) do
      if p == v.pattern then
        return "ok", v.pin .. " pin found verbatim in cases/" .. v.name .. ".lua"
      end
    end
    return "fail", v.pin .. " pin '" .. v.pattern .. "' not pinned verbatim in cases/" .. v.name .. ".lua"

  elseif kind == "want" then
    if type(v) ~= "table" or not v.name or not v.directive then
      return "fail", "want needs { name, directive [, pattern] }"
    end
    local text = read_file(path("want_cases/" .. v.name .. ".want"))
    if not text then return "fail", "want_cases/" .. v.name .. ".want missing" end
    for line in text:gmatch("[^\n]+") do
      local l = line:gsub("%s+$", "")
      if l ~= "" and not l:match("^#") then
        local key, rest = l:match("^(%S+)%:%s*(.+)$")
        if key == v.directive and (not v.pattern or rest == v.pattern) then
          return "ok", "directive '" .. v.directive .. "' present in " .. v.name .. ".want"
        end
      end
    end
    return "fail", "directive '" .. v.directive .. "' not found in " .. v.name .. ".want"

  elseif kind == "pin" then
    if type(v) ~= "table" or not v.suite then
      return "fail", "pin needs { suite [, mentions] }"
    end
    if not exists(path(v.suite)) then
      return "fail", "suite '" .. v.suite .. "' missing"
    end
    if v.mentions then
      if not contains_needle(v.suite, v.mentions) then
        return "fail", "suite '" .. v.suite .. "' no longer mentions '" .. v.mentions .. "'"
      end
      return "ok", "suite " .. v.suite .. " present and names the law"
    end
    return "ok", "suite " .. v.suite .. " present"

  elseif kind == "census" then
    if type(v) ~= "table" or not v.file or not v.suite then
      return "fail", "census needs { file, suite }"
    end
    if not exists(path(v.file)) then
      -- tests/census is tracked: a missing snapshot is rot, not a fresh clone
      return "fail", "census snapshot '" .. v.file .. "' missing (tracked file)"
    end
    if not exists(path(v.suite)) then
      return "fail", "census suite '" .. v.suite .. "' missing"
    end
    local base = v.file:match("([^/]+)$")
    -- the suites reference a census by its KIND (common::check(kind, ...));
    -- the snapshot file is <kind>.txt — so the stem is the honest needle
    local stem = base:match("^(.*)%.txt$") or base
    if not contains_needle(v.suite, stem) then
      return "fail", "suite '" .. v.suite .. "' no longer reads census kind '" .. stem .. "'"
    end
    return "ok", v.file .. " present; " .. v.suite .. " reads census kind '" .. stem .. "'"

  elseif kind == "lock" then
    if type(v) ~= "table" or not v.case then return "fail", "lock needs { case }" end
    if not is_dir(path("lock")) then
      return "skip", "lock/ store absent (fresh clone; `lua run.lua --pin` mints it)"
    end
    if not exists(path("lock/" .. v.case .. ".ll")) then
      return "fail", "lock/" .. v.case .. ".ll missing (store present)"
    end
    return "ok", "lock/" .. v.case .. ".ll present"

  elseif kind == "golden" then
    if type(v) ~= "table" or not v.store or not v.path then
      return "fail", "golden needs { store, path }"
    end
    if not is_dir(path("tests/goldens")) then
      return "skip", "tests/goldens/ absent (fresh clone; `lua run.lua --pin` mints it)"
    end
    if not exists(path("tests/goldens/" .. v.store .. "/" .. v.path)) then
      return "fail", "tests/goldens/" .. v.store .. "/" .. v.path .. " missing"
    end
    return "ok", "tests/goldens/" .. v.store .. "/" .. v.path .. " present"

  elseif kind == "dialect_law" then
    if type(v) ~= "table" or not v.id then return "fail", "dialect_law needs { id }" end
    if not cat_found then return "fail", "CATALOG not found in test.lua" end
    if not CATALOG_IDS[v.id] then
      return "fail", "no CATALOG entry with id '" .. v.id .. "'"
    end
    return "ok", "dialect catalog names '" .. v.id .. "'"

  elseif kind == "hygiene" then
    if type(v) ~= "table" or not v.check or not v.documented_in or not v.doc_needle then
      return "fail", "hygiene needs { check, documented_in, doc_needle }"
    end
    if not contains_needle(v.documented_in, v.doc_needle) then
      return "fail", "documentation '" .. v.documented_in
        .. "' no longer states '" .. v.doc_needle .. "'"
    end
    -- the observed state (read-only)
    local pipe = io.popen("cd '" .. REPO .. "' && " .. v.check .. " 2>/dev/null")
    local body = pipe:read("*a") or ""
    pipe:close()
    if body:match("%S") then
      local msg = "PROCEDURAL check `" .. v.check .. "` currently reports changes:\n"
      for line in body:gmatch("[^\n]+") do msg = msg .. "        " .. line .. "\n" end
      if STRICT then return "fail", msg .. "(--strict: a hygiene violation fails the run)" end
      return "ok", msg .. "(procedural; pass --strict to fail on this)"
    end
    return "ok", "procedural; `" .. v.check .. "` currently clean"
  end

  return "fail", "unknown trigger kind '" .. tostring(kind) .. "'"
end

-- ------------------------------------------------------------------- run

local script_dir = (arg[0] or "./"):match("^(.*[/\\])") or "./"
local ok_cat, catalog = pcall(dofile, script_dir .. "laws.lua")
if not ok_cat or type(catalog) ~= "table" or type(catalog.laws) ~= "table" then
  io.stderr:write("law_check: laws.lua did not load as a catalog table\n")
  os.exit(2)
end

local counts = { ok = 0, unenforced = 0, rotted = 0, residual = 0 }
local schema_errors = 0
local id_seen = {}
local claimed_diff_cases = {}
local out = {}
local function say(s) out[#out + 1] = s end

say(string.format("alm law_check · repo=%s · laws=%d · allowlist entries=%s · dialect laws=%s",
  REPO, #catalog.laws,
  cd_found and tostring(table_len(CD_ALLOWED)) or "NOT FOUND",
  cat_found and tostring(table_len(CATALOG_IDS)) or "NOT FOUND"))

for _, law in ipairs(catalog.laws) do
  local label = "[?]"
  local errs = {}
  local n_ok, n_skip, n_fail = 0, 0, 0
  local skip_msgs, fail_msgs = {}, {}

  -- ---------- schema
  if type(law) ~= "table" then
    schema_errors = schema_errors + 1
    say("  SCHEMA    <malformed law (not a table)>")
    goto next_law
  end
  if type(law.id) ~= "string" or law.id == "" then
    errs[#errs + 1] = "id missing/empty"
  elseif id_seen[law.id] then
    errs[#errs + 1] = "duplicate id"
  else
    id_seen[law.id] = true
    label = law.id
  end
  if type(law.kind) ~= "string" then
    errs[#errs + 1] = "kind missing"
  else
    local known
    for _, k in ipairs(catalog.kinds or {}) do if k == law.kind then known = true end end
    if not known then errs[#errs + 1] = "kind '" .. tostring(law.kind) .. "' not in the kind enum" end
  end
  if type(law.status) ~= "string" then
    errs[#errs + 1] = "status missing"
  else
    local known
    for _, s in ipairs(catalog.statuses or {}) do if s == law.status then known = true end end
    if not known then errs[#errs + 1] = "status '" .. tostring(law.status) .. "' not in the status enum" end
  end
  if type(law.statement) ~= "string" or law.statement == "" then
    errs[#errs + 1] = "statement missing/empty"
  end
  if type(law.rationale) ~= "string" or law.rationale == "" then
    errs[#errs + 1] = "rationale missing/empty"
  end
  if type(law.scope) ~= "table" or #law.scope == 0 then
    errs[#errs + 1] = "scope missing/empty"
  end
  if type(law.enforced_by) ~= "table" then
    errs[#errs + 1] = "enforced_by missing"
  end

  if #errs > 0 then
    schema_errors = schema_errors + 1
    say("  SCHEMA    " .. label .. " — " .. table.concat(errs, "; "))
    goto next_law
  end

  -- ---------- rot: scope paths must exist
  for _, p in ipairs(law.scope) do
    if not exists(path(p)) then
      say("  ROTTED    " .. label .. " — scope path vanished: " .. p)
      counts.rotted = counts.rotted + 1
      goto next_law
    end
  end

  -- ---------- rot: anchors must resolve
  for _, a in ipairs(law.anchors or {}) do
    if type(a) ~= "table" or type(a.file) ~= "string" or type(a.needle) ~= "string" then
      say("  ROTTED    " .. label .. " — malformed anchor record")
      counts.rotted = counts.rotted + 1
      goto next_law
    end
    if not contains_needle(a.file, a.needle) then
      say("  ROTTED    " .. label .. " — anchor gone: " .. a.file
        .. " no longer contains '" .. a.needle .. "'")
      counts.rotted = counts.rotted + 1
      goto next_law
    end
  end

  -- ---------- residual laws may carry no live trigger
  if law.status == "residual" and #law.enforced_by == 0 then
    counts.residual = counts.residual + 1
    if not QUIET then
      say("  RESIDUAL  " .. label .. " — kept on record, no live trigger (by design)")
    end
    goto next_law
  end

  if #law.enforced_by == 0 then
    counts.unenforced = counts.unenforced + 1
    say("  UNENFORCED " .. label .. " — enforced_by is empty")
    goto next_law
  end

  -- ---------- resolve triggers
  for i, t in ipairs(law.enforced_by) do
    local res, msg = resolve_trigger(t)
    if res == "ok" then
      n_ok = n_ok + 1
      if not (QUIET and not msg:find("PROCEDURAL")) then
        for line in (msg .. "\n"):gmatch("(.-)\n") do
          say("      · [" .. i .. "] " .. line)
        end
      end
      if t.compile_diff and t.compile_diff.case then
        claimed_diff_cases[t.compile_diff.case] = true
      end
    elseif res == "skip" then
      n_skip = n_skip + 1
      skip_msgs[#skip_msgs + 1] = "[" .. i .. "] " .. (msg:gsub("\n.*", ""))
    else
      n_fail = n_fail + 1
      fail_msgs[#fail_msgs + 1] = "[" .. i .. "] " .. msg
    end
  end

  if n_fail > 0 then
    counts.rotted = counts.rotted + 1
    say("  ROTTED    " .. label .. " — " .. n_fail .. " of "
      .. #law.enforced_by .. " triggers dead:")
    for _, m in ipairs(fail_msgs) do say("      x " .. m) end
  elseif n_ok == 0 then
    counts.unenforced = counts.unenforced + 1
    say("  UNENFORCED " .. label .. " — no resolvable trigger (" .. n_skip .. " skipped):")
    for _, m in ipairs(skip_msgs) do say("      - " .. m) end
  else
    counts.ok = counts.ok + 1
    if not QUIET then
      say(string.format("  OK        %s — %d/%d triggers resolve%s", label,
        n_ok, #law.enforced_by,
        n_skip > 0 and string.format(" (%d skipped)", n_skip) or ""))
    end
  end

  ::next_law::
end

-- audit: allowlist coverage — entries no law claims
if AUDIT then
  local unclaimed = {}
  for name in pairs(CD_ALLOWED) do
    if not claimed_diff_cases[name] then unclaimed[#unclaimed + 1] = name end
  end
  table.sort(unclaimed)
  say(string.format("  AUDIT     allowlist coverage: %d/%d entries claimed by a law · %d unclaimed",
    table_len(claimed_diff_cases), table_len(CD_ALLOWED), #unclaimed))
  for _, name in ipairs(unclaimed) do say("      ? " .. name) end
end

say(string.format(
  "summary: ok %d · unenforced %d · rotted %d · residual %d · schema-errors %d",
  counts.ok, counts.unenforced, counts.rotted, counts.residual, schema_errors))

print(table.concat(out, "\n"))

local failed = counts.rotted > 0 or counts.unenforced > 0 or schema_errors > 0
os.exit(failed and 1 or 0)
