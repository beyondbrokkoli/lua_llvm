#!/usr/bin/env lua
-- law_check.lua — validates a law catalog (laws.lua) against the real harness.
-- ============================================================================
-- Read-only by construction: it opens repo files, runs one read-only git
-- command (`git diff --stat -- crates/`), and writes nothing anywhere.
--
--   usage: lua law_check.lua [--strict] [--audit] [--quiet] [--facts]
--             [--bin P] [--allow-stale] [--only SUBSTR] [--timeout S]
--             [REPO_ROOT]
--
--   default REPO_ROOT: the directory this script lives in
--   --strict        hygiene-observed violations (e.g. dirty crates/) fail the run
--   --audit         additionally report COMPILE_DIFF_ALLOWED entries no law claims
--   --quiet         only problems and the summary
--   --facts         EXECUTE the law-linked triggers (see below)
--   --bin P         binary for --facts (else $ALM_BIN, else target/release/alm)
--   --allow-stale   --facts: run a stale binary anyway (its facts prove nothing)
--   --only SUBSTR   --facts: only laws whose id contains SUBSTR
--   --timeout S     --facts per-command timeout (default 30)
--
-- FACTS MODE (--facts) — the cold hard facts. The text pass proves a
-- trigger EXISTS; facts prove it FIRES:
--   compile_diff  the default lane must still ACCEPT the case, and the
--                 compiled twin (--compile=compiled) must still REFUSE
--                 through the law's own pattern — diag_core-normalized,
--                 unanchored over the full stderr, exactly the
--                 differential's grading (test.lua allow_refuses). An ICE
--                 or a timeout is RED through every path: an aborting
--                 compiler satisfies no law (Card 1a).
--   case          EXPECT_BUILD_FAIL: a check-mode compile refuses with the
--                 pin's substring on stderr (the case's FLAGS ride along).
--                 EXPECT_PANIC: the exe builds, runs, and the pin's
--                 substring hits stderr; the binary is deleted right
--                 after its run (the Disk Law).
--   cases whose .want carries a lib: pre-build are SKIPped (facts v1 has
--   no lib machinery — the real differential owns that).
-- Scratch: <repo>/target/law_facts/<pid>/, wiped at the end; nothing
-- outside target/ is written.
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
local STRICT, AUDIT, QUIET, FACTS = false, false, false, false
local FACTS_BIN, FACTS_ALLOW_STALE, FACTS_ONLY, FACTS_TMO
do
  local i = 1
  local function val(what)
    i = i + 1
    local v = arg[i]
    if not v then
      io.stderr:write("law_check: " .. what .. " needs a value\n")
      os.exit(2, true)
    end
    return v
  end
  while i <= #arg do
    local a = arg[i]
    if a == "--strict" then STRICT = true
    elseif a == "--audit" then AUDIT = true
    elseif a == "--quiet" then QUIET = true
    elseif a == "--facts" then FACTS = true
    elseif a == "--allow-stale" then FACTS_ALLOW_STALE = true
    elseif a == "--bin" then FACTS_BIN = val("--bin")
    elseif a == "--only" then FACTS_ONLY = val("--only")
    elseif a == "--timeout" then FACTS_TMO = tonumber(val("--timeout"))
    elseif REPO == nil then REPO = a
    else
      io.stderr:write("law_check: unknown argument '" .. a .. "'\n")
      os.exit(2, true)
    end
    i = i + 1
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

-- ------------------------------------------------------------ facts --
-- EXECUTE the law-linked triggers. Scratch under target/law_facts/<pid>:
-- every binary is deleted right after its final run (the Disk Law) and
-- the directory is removed at the end; nothing outside target/ is written.

local FACTS_OUTPUT = {}
local FACTS_SCRATCH
local function fsay(s) FACTS_OUTPUT[#FACTS_OUTPUT + 1] = s end

local function decode_exit(ok, kind, code)
  if ok == true then return 0 end
  if type(ok) == "number" then
    local status = ok >= 256 and math.floor(ok / 256) or ok
    return status
  end
  if kind == "exit" then return code or -1 end
  if kind == "signal" then return 128 + (code or 0) end
  return -1
end

local function shq(s) return "'" .. s:gsub("'", "'\\''") .. "'" end

-- run <args> under timeout from the repo root; returns rc, out, err
local function facts_exec(cmd_args, tmo)
  local out_f = FACTS_SCRATCH .. "/out"
  local err_f = FACTS_SCRATCH .. "/err"
  local parts = {}
  for _, a in ipairs(cmd_args) do parts[#parts + 1] = shq(a) end
  local ok, kind, code = os.execute("cd " .. shq(REPO) .. " && timeout " .. tmo
    .. " " .. table.concat(parts, " ") .. " >" .. shq(out_f) .. " 2>" .. shq(err_f))
  local f = io.open(out_f, "r"); local o = f and f:read("*a") or ""; if f then f:close() end
  f = io.open(err_f, "r"); local e = f and f:read("*a") or ""; if f then f:close() end
  return decode_exit(ok, kind, code), o, e
end

local function is_ice(rc, err)
  return rc >= 128 or err:find("panicked at", 1, true) ~= nil
end

local function diag_core(line)
  return line:match("Error:%s*(.*)$") or line
end

-- test.lua allow_refuses' exact normalization: every non-empty line is
-- diag_core-ed and the pattern is an unanchored find over the joined text
local function normalize_stderr(err)
  local t = {}
  for line in (err .. "\n"):gmatch("(.-)\n") do
    if line ~= "" then t[#t + 1] = diag_core(line) end
  end
  return table.concat(t, "\n")
end

local function first_line(s) return (s:match("^(.-)\r?\n") or s) end

local function want_has_lib(case)
  local text = read_file(path("want_cases/" .. case .. ".want"))
  if not text then return false end
  for line in text:gmatch("[^\n]+") do
    if line:match("^lib:") then return true end
  end
  return false
end

local function case_flag_tokens(name)
  local pins = pins_of_case(name)
  if not pins then return {} end
  local t = {}
  if pins.flags then
    for tok in pins.flags:gmatch("%S+") do t[#t + 1] = tok end
  end
  return t
end

local function facts_run(catalog)
  local tmo = FACTS_TMO or 30
  local STALE_NOTE
  local bin = FACTS_BIN or os.getenv("ALM_BIN") or (REPO .. "/target/release/alm")
  bin = bin:gsub("^~", os.getenv("HOME") or "~")
  if not exists(bin) then
    fsay("  FACT-SKIP  no binary at " .. bin .. " — build it, or pass --bin")
    return 0, 0, 1
  end
  -- the freshness law, same face as test.lua and alm_fast: a stale binary
  -- proves nothing, so its facts skip loudly instead of lying
  if not FACTS_ALLOW_STALE then
    local p = io.popen("cd " .. shq(REPO)
      .. " && find src crates Cargo.toml Cargo.lock -type f -newer " .. shq(bin)
      .. " -print -quit 2>/dev/null")
    local hit = p and p:read("*l")
    if p then p:close() end
    if hit and hit ~= "" then
      if FACTS_ALLOW_STALE then
        STALE_NOTE = " · STALE (" .. hit .. " newer — facts describe the stale binary)"
      else
        fsay("  FACT-SKIP  binary is STALE (" .. hit .. " is newer) — rebuild, or pass --allow-stale")
        return 0, 0, 1
      end
    end
  end
  -- collect + dedupe the executable triggers
  local jobs, order, seen = {}, {}, {}
  for _, law in ipairs(catalog.laws) do
    if type(law) == "table" and type(law.id) == "string" and law.status ~= "residual"
        and (not FACTS_ONLY or law.id:find(FACTS_ONLY, 1, true)) then
      for _, t in ipairs(law.enforced_by or {}) do
        if type(t) == "table" then
          local cd = t.compile_diff
          if type(cd) == "table" and cd.case and cd.pattern then
            local key = "cd:" .. cd.case .. ":" .. cd.pattern
            if not seen[key] then
              seen[key] = true
              order[#order + 1] = { kind = "compile_diff", case = cd.case,
                                    pattern = cd.pattern, law = law.id }
            end
          end
          local cs = t.case
          if type(cs) == "table" and cs.name and cs.pin and cs.pattern
              and (cs.pin == "EXPECT_BUILD_FAIL" or cs.pin == "EXPECT_PANIC") then
            local key = "case:" .. cs.name .. ":" .. cs.pin .. ":" .. cs.pattern
            if not seen[key] then
              seen[key] = true
              order[#order + 1] = { kind = cs.pin, name = cs.name,
                                    pattern = cs.pattern, law = law.id }
            end
          end
        end
      end
    end
  end
  local n_ok, n_red, n_skip = 0, 0, 0
  if #order == 0 then
    fsay("  FACT-SKIP  no executable triggers" ..
      (FACTS_ONLY and (" matching --only " .. FACTS_ONLY) or ""))
    return n_ok, n_red, n_skip
  end
  fsay(string.format("  FACTS     binary %s%s · %d job(s)%s",
    bin, STALE_NOTE or "", #order, FACTS_ONLY and (" · only " .. FACTS_ONLY) or ""))
  -- the scratch: PID-scoped under target/law_facts, wiped on exit
  local pid = "0"
  do
    local f = io.popen("echo $PPID")
    local v = f and f:read("*l")
    if f then f:close() end
    if v and v:match("^%d+$") then pid = v end
  end
  FACTS_SCRATCH = REPO .. "/target/law_facts/" .. pid
  os.execute("rm -rf " .. shq(FACTS_SCRATCH) .. " && mkdir -p " .. shq(FACTS_SCRATCH))
  local per_law = {}
  for _, job in ipairs(order) do
    local verdict, why
    if job.kind == "compile_diff" then
      if want_has_lib(job.case) then
        verdict, why = "skip", ".want carries a lib: pre-build — the real differential owns it"
      else
        local src = REPO .. "/want_cases/" .. job.case .. ".lua"
        local rc1, _, e1 = facts_exec({ bin, src }, tmo)
        if rc1 ~= 0 then
          verdict, why = "red", "default lane no longer accepts (rc=" .. rc1 .. "): "
            .. first_line(e1)
        else
          local rc2, _, e2 = facts_exec({ bin, "--compile=compiled", src }, tmo)
          if rc2 == 0 then
            verdict, why = "red", "compiled twin ACCEPTS — the wall is gone (RED-guard-gone)"
          elseif rc2 == 124 then
            verdict, why = "red", "compiled twin timed out"
          elseif is_ice(rc2, e2) then
            verdict, why = "red", "compiled twin ICEd — an aborting compiler satisfies no law: "
              .. first_line(e2)
          elseif not normalize_stderr(e2):find(job.pattern, 1, false) then
            verdict, why = "red", "refuses but NOT through the law's pattern: " .. first_line(e2)
          else
            verdict = "ok"
          end
        end
      end
    else -- case: EXPECT_BUILD_FAIL | EXPECT_PANIC
      local src = REPO .. "/cases/" .. job.name .. ".lua"
      local flags = case_flag_tokens(job.name)
      local cmd = { bin }
      for _, f in ipairs(flags) do cmd[#cmd + 1] = f end
      if job.kind == "EXPECT_BUILD_FAIL" then
        cmd[#cmd + 1] = src
        local rc, _, e = facts_exec(cmd, tmo)
        if rc == 0 then
          verdict, why = "red", "the case no longer refuses — the guard is gone"
        elseif is_ice(rc, e) then
          verdict, why = "red", "ICE — an aborting compiler satisfies no law: " .. first_line(e)
        elseif not e:find(job.pattern, 1, true) then
          verdict, why = "red", "refuses but the pin's wording is gone: " .. first_line(e)
        else
          verdict = "ok"
        end
      else -- EXPECT_PANIC
        local exe = FACTS_SCRATCH .. "/" .. job.name .. ".bin"
        cmd[#cmd + 1] = "--exe"
        cmd[#cmd + 1] = "-o"
        cmd[#cmd + 1] = exe
        cmd[#cmd + 1] = src
        local brc, _, be = facts_exec(cmd, tmo)
        if brc ~= 0 then
          verdict, why = "red", "a panic case must build — refused (rc=" .. brc .. "): "
            .. first_line(be)
        else
          local pins = pins_of_case(job.name)
          local run_cmd = { exe }
          if pins and pins.args then
            for tok in pins.args:gmatch("%S+") do run_cmd[#run_cmd + 1] = tok end
          end
          local rrc, _, re = facts_exec(run_cmd, tmo)
          os.remove(exe)               -- the Disk Law: right after its final run
          if not re:find(job.pattern, 1, true) then
            verdict, why = "red", "ran (rc=" .. rrc .. ") but the pin's wording is gone: "
              .. first_line(re)
          else
            verdict = "ok"
          end
        end
      end
    end
    local tag = job.law .. " · " .. (job.case or job.name)
    if verdict == "ok" then
      n_ok = n_ok + 1
      per_law[job.law] = (per_law[job.law] or 0) + 1
      if not QUIET then fsay("      ✓ " .. tag .. " — the trigger fires") end
    elseif verdict == "skip" then
      n_skip = n_skip + 1
      fsay("      - " .. tag .. " — SKIP: " .. why)
    else
      n_red = n_red + 1
      fsay("      x " .. tag .. " — FACT-RED: " .. why)
    end
  end
  if not QUIET then
    for law, n in pairs(per_law) do
      fsay("  FACT-OK    " .. law .. " — " .. n .. " trigger(s) fired")
    end
  end
  os.execute("rm -rf " .. shq(FACTS_SCRATCH))
  FACTS_SCRATCH = nil
  return n_ok, n_red, n_skip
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
  if law.diag ~= nil and (type(law.diag) ~= "string" or law.diag == "") then
    errs[#errs + 1] = "diag must be a non-empty string when present"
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

local text_failed = counts.rotted > 0 or counts.unenforced > 0 or schema_errors > 0

if FACTS then
  if text_failed or not cd_found then
    print("facts: skipped — the text pass must be green first (and the allowlist must load)")
  else
    local f_ok, f_red, f_skip = facts_run(catalog)
    print(table.concat(FACTS_OUTPUT, "\n"))
    print(string.format("facts summary: fired %d · red %d · skipped %d", f_ok, f_red, f_skip))
    os.exit((f_red > 0) and 1 or 0, true)
  end
end

os.exit(text_failed and 1 or 0, true)
