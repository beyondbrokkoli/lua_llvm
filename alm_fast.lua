#!/usr/bin/env lua
-- alm_fast.lua — the surgical single-case runner (minimal, built from scratch).
--
-- Composes the existing triple harness, never replaces it: one case through
-- dual-oracle lanes + 3-kind dump A/B + run A/B against a saved baseline.
-- Grading is marker-based, exactly like test.lua: compile ICE (rc >= 128 or
-- "panicked at") > REFUSE > OK; runtime TIMEOUT(124) > FATAL ("alm fatal:")
-- > LEAK ("alm leak error: N" — red even at rc 0) > EFAIL > NONDET > OK.
-- Zero repo mutations; state lives in .alm_fast/; scratch under
-- .alm_fast/tmp/run.<ppid>/ with every .bin deleted right after its run.
-- Location: the runner lives beside the repos (workspace root) or inside
-- one of them — repo paths and the state root resolve through
-- repo_dir()/state_dir() either way, so the same file works from both
-- homes and existing baselines stay found.
--
-- Verbs:
--   alm_fast.lua snap <tag> [--bin P] [--repo R] [--force] [--allow-stale] [--allow-debug]
--   alm_fast.lua list
--   alm_fast.lua run <target...> [options]
--   alm_fast.lua laws [--strict] [--audit] [--facts] [--only S] [--bin P]
--                     [--allow-stale] [--timeout S]   (lua_llvm only)
--   alm_fast.lua clean
--
-- run options:
--   --repo <lua_llvm|compiler|alm_bridge>  (default: auto from CWD, else lua_llvm)
--   --bin <path>         target alm (default <repo>/target/release/alm)
--   --base <tag|path>    baseline for dump+run A/B
--   --dumps ir,shape,own|ast,tokens,llvm|all|none   (default ir,shape,own with --base;
--                        without --base the requested dumps are printed for inspection)
--   --lanes one|fast|full   one=default lane; fast=default+2 compat (default); full=34
--   --flag <f>           repeatable; replaces the lane set with one custom lane
--                        (also forwarded to dump-ab / run-ab)
--   --no-gate            skip `lua test.lua <name>` for corpus cases
--   --no-laws            skip the law-catalog preflight (lua_llvm only)
--   --no-oracle          skip lua5.5/luajit oracle runs
--   --no-shift           do not materialize the base-1 spelling
--   --churn              expand `-- @churn` markers (fail loud if none)
--   --repeat N           determinism check (fails on any variation)
--   --diff               print `diff -u` for MOVED dumps / runs
--   --allow-moved        MOVED/REFUSE-SIDE/REFUSE-BOTH(diff) A/B is informational
--   --timeout <sec>      per-run timeout (default RIG_TIMEOUT or 10)
--   --allow-stale        skip the freshness guard
--   --allow-debug        permit debug-profile binaries (and mixing)
--   --build              cargo build --release --workspace in <repo> first
-- Exit codes: 0 green (with --allow-moved for moved faces), 1 red,
-- 2 usage / config / stale binary.
--
-- Leg selection for corpus targets: the gate (`lua test.lua <name>`) is the
-- authoritative grader and runs alone by default — refusals, fatals,
-- catalogued splits and `--@` cases are the gate's verdicts, never the
-- standalone lanes'. The standalone leg (dual oracle + lanes) runs when the
-- gate is skipped (--no-gate, explicit --lanes/--flag/--churn/--repeat) or
-- for plain files. A/B legs run whenever --base is given.
--
-- Known scope limits (on purpose, kept honest): the in-script shifter is the
-- safe subset of test.lua's Frame-S/A materialization — bracket integer
-- literals only, comments and strings untouched; a `--@` frame marker fails
-- loud (grade such cases with the real rig); `[(expr)]` spellings stay
-- verbatim, matching test.lua's Frame-A default.

local function shq(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local script_dir = (arg and arg[0] and arg[0]:match("^(.*)[/\\]")) or "."
local W = script_dir
do
  local f = io.popen("realpath " .. shq(script_dir) .. " 2>/dev/null")
  local v = f and f:read("*l")
  if f then f:close() end
  if v and v ~= "" then W = v end
end
local STATE = W .. "/.alm_fast"
local REPOS = { lua_llvm = true, compiler = true, alm_bridge = true }

-- Path law: the runner may live beside the repos (the workspace root —
-- the classic spot) or inside one of them; every repo path and the state
-- root resolve through repo_dir()/state_dir(), never through
-- W .. "/" .. name alone.
local function is_dir(p)
  local f = io.open(p .. "/.", "r")
  if f then f:close() return true end
  return false
end

local function repo_dir(repo)
  local nested = W .. "/" .. repo
  if is_dir(nested) then return nested end
  -- the script itself may sit inside the repo it names
  if W:match("[/\\]" .. repo .. "$") then return W end
  return nested
end

-- the state root follows the script: beside the repos when the script is
-- there; when the script lives inside a repo, the workspace-level state
-- wins if it exists (existing baselines stay found)
local function state_dir()
  if is_dir(W .. "/.alm_fast") then return W .. "/.alm_fast" end
  local parent = W:match("^(.*)[/\\][^/\\]+$")
  if parent and is_dir(parent .. "/.alm_fast") then return parent .. "/.alm_fast" end
  return W .. "/.alm_fast"
end
STATE = state_dir()

local RED, GREEN, DIM, BOLD = "\27[31m", "\27[32m", "\27[2m", "\27[1m"
local SCRATCH = nil
local o_timeout = 10

local function cleanup()
  if SCRATCH then os.execute("rm -rf " .. shq(SCRATCH)); SCRATCH = nil end
end
local function die(code, msg)
  cleanup()
  io.stderr:write(RED .. "alm_fast: " .. msg .. "\27[0m\n")
  os.exit(code, true)
end
local function read(p)
  local f = io.open(p, "rb"); if not f then return nil end
  local d = f:read("*a"); f:close(); return d
end
local function write(p, d)
  local f = assert(io.open(p, "wb")); f:write(d); f:close()
end
local function exists(p)
  local f = io.open(p, "rb")
  if not f then return false end
  f:close(); return true
end
local function canon(p)
  local f = io.popen("realpath " .. shq(p) .. " 2>/dev/null")
  local v = f and f:read("*l")
  if f then f:close() end
  return (v and v ~= "") and v or p
end
-- os.execute under lua 5.4/5.5: true | nil, "exit"|"signal", code
local function decode(ok, kind, code)
  if ok == true then return 0 end
  if kind == "exit" then return code or -1 end
  if kind == "signal" then return 128 + (code or 0) end
  return -1
end
local function sh(cmd, outfile, errfile)
  local c = cmd
  if outfile then c = c .. " > " .. shq(outfile) end
  if errfile then c = c .. " 2> " .. shq(errfile) end
  return decode(os.execute(c))
end
local function norm(s) return (s or ""):gsub("0x%x+", "0xADDR") end
local function wall()
  local f = io.popen("date +%s.%N")
  local v = tonumber(f and f:read("*l")) or os.time()
  if f then f:close() end
  return v
end

-- --------------------------------------------------------------- scratch --
local function prune_dead_tmp()
  -- find, not ls -d with a quoted glob: shq() would freeze the pattern
  -- and the prune would never prune (found by the laws handoff's own
  -- dead-run leftover, 12-28)
  local p = io.popen("find " .. shq(STATE .. "/tmp")
    .. " -maxdepth 1 -name 'run.*' -type d 2>/dev/null")
  if not p then return end
  for d in p:lines() do
    local pid = d:match("run%.(%d+)$")
    if pid and os.execute("test -d /proc/" .. pid) ~= true then
      os.execute("rm -rf " .. shq(d))
    end
  end
  p:close()
end
local function fresh_scratch()
  prune_dead_tmp()
  local pid = "0"
  do
    local f = io.popen("echo $PPID")
    local v = f and f:read("*l")
    if f then f:close() end
    if v and v:match("^%d+$") then pid = v end
  end
  SCRATCH = STATE .. "/tmp/run." .. pid
  os.execute("rm -rf " .. shq(SCRATCH))
  os.execute("mkdir -p " .. shq(SCRATCH))
end

-- ------------------------------------------------------------ freshness --
local function freshness_stale(repo, bin)
  if not exists(bin) then return false end
  bin = canon(bin)
  local f = io.popen("cd " .. shq(repo)
    .. " && find src crates/alm-abi crates/alm-driver Cargo.toml Cargo.lock"
    .. " -type f -newer " .. shq(bin) .. " -print -quit 2>/dev/null")
  local hit = f and f:read("*l")
  if f then f:close() end
  return hit ~= nil and hit ~= ""
end
local function profile_of(bin) return bin:match("target/([^/]+)/alm$") or "foreign" end

-- ------------------------------------------------- lexer-aware shift -----
local function inc_digits(d)
  local r, carry, out = d:reverse(), 1, {}
  for ch in r:gmatch(".") do
    if carry == 1 and ch:match("%d") then
      if ch == "9" then out[#out + 1] = "0"
      else out[#out + 1] = string.char(ch:byte() + 1); carry = 0 end
    else out[#out + 1] = ch end
  end
  if carry == 1 then out[#out + 1] = "1" end
  return table.concat(out):reverse()
end
local function scan_string(src, i) -- src:sub(i,i) is the quote; return index past close
  local q = src:sub(i, i); local j = i + 1
  while j <= #src do
    local c = src:sub(j, j)
    if c == "\\" then j = j + 2
    elseif c == q then return j + 1 end
    j = j + 1
  end
  return nil
end
local function skip_long(src, i, opener) -- opener "[==[" / "--[==["; return past closer
  local eq = opener:match("%[(=*)%[")
  local closer = "]" .. eq .. "]"
  local e = src:find(closer, i + #opener, true)
  if not e then return nil end
  return e + #closer
end
-- shifts bracket integer literals in code; comments and strings verbatim.
-- returns shifted text, or nil + reason (fail-loud cases).
local function shift_source(src)
  local out, i, n = {}, 1, #src
  while i <= n do
    local c = src:sub(i, i)
    if c == "\n" then out[#out + 1] = c; i = i + 1
    elseif src:sub(i, i + 1) == "--" then
      local opener = src:match("^%-%-%[=*%[", i)
      if opener then
        local nxt = skip_long(src, i, opener)
        if not nxt then return nil, "unterminated long comment" end
        out[#out + 1] = src:sub(i, nxt - 1); i = nxt
      else
        local e = src:find("\n", i, true) or n + 1
        if src:sub(i + 2, e - 1):gsub("%s+", "") == "@" then
          return nil, "source uses a `--@` Frame-A marker — grade it with `lua test.lua` (exact materialization), not alm_fast"
        end
        out[#out + 1] = src:sub(i, e - 1); i = e
      end
    elseif c == '"' or c == "'" then
      local j = scan_string(src, i)
      if not j then return nil, "unterminated string literal" end
      out[#out + 1] = src:sub(i, j - 1); i = j
    elseif c == "[" then
      local opener = src:match("^%[=*%[", i)
      if opener then
        local nxt = skip_long(src, i, opener)
        if not nxt then return nil, "unterminated long string" end
        out[#out + 1] = src:sub(i, nxt - 1); i = nxt
      else
        local ws1, digits, ws2 = src:match("^%[(%s*)(%d+)(%s*)%]", i)
        if digits then
          out[#out + 1] = "[" .. ws1 .. inc_digits(digits) .. ws2 .. "]"
          i = i + 2 + #ws1 + #digits + #ws2
        else
          out[#out + 1] = c; i = i + 1
        end
      end
    else out[#out + 1] = c; i = i + 1 end
  end
  return table.concat(out)
end

-- --------------------------------------------------------------- lanes ---
local FAMILIES = {
  "--index-base=1", "--for-limit=inclusive", "--len=run",
  "--floor-div=refuse", "--div=runtime",
}
local PRESETS = { "--compat=lua5.4", "--compat=luajit" }
local function lanes_of(kind)
  if kind == "one" then return { { label = "default", flags = {} } } end
  if kind == "full" then
    local out = { { label = "default", flags = {} } }
    for i = 1, 2 ^ #FAMILIES - 1 do
      local flags, names = {}, {}
      for k = 1, #FAMILIES do
        if math.floor(i / 2 ^ (k - 1)) % 2 == 1 then
          flags[#flags + 1] = FAMILIES[k]
          names[#names + 1] = FAMILIES[k]:sub(3)
        end
      end
      out[#out + 1] = { label = table.concat(names, "+"), flags = flags }
    end
    for _, p in ipairs(PRESETS) do
      out[#out + 1] = { label = "compat:" .. p:match("=(.+)$"), flags = { p } }
    end
    return out                                   -- 1 + 31 + 2 = 34
  end
  return {                                       -- fast (default)
    { label = "default", flags = {} },
    { label = "compat:lua5.4", flags = { "--compat=lua5.4" } },
    { label = "compat:luajit", flags = { "--compat=luajit" } },
  }
end
local function needs_shift(ln)
  for _, f in ipairs(ln.flags) do
    if f == "--index-base=1" or f == "--compat=lua5.4" or f == "--compat=luajit" then
      return true
    end
  end
  return false
end

-- ------------------------------------------------------------- grading ---
local function grade_compile(rc, errtext)
  if rc >= 128 or errtext:find("panicked at", 1, true) then return "ICE" end
  if rc ~= 0 then return "REFUSE" end
  return "OK"
end
local function grade_run(rc, errtext)
  if rc == 124 then return "TIMEOUT" end
  if errtext:find("alm fatal:", 1, true) then return "FATAL" end
  local n = errtext:match("alm leak error:%s*(%d+)")
  if n then return "LEAK", tonumber(n) end
  if rc ~= 0 then return "EFAIL" end
  return "OK"
end
local function leak_count(errtext)
  return tonumber(errtext:match("alm leak error:%s*(%d+)")) or 0
end
-- The A/B bookkeeping law: SAME / REFUSE-BOTH(same) are green; ICE is ALWAYS
-- red (allow-moved never excuses it); MOVED*, REFUSE-SIDE* and
-- REFUSE-BOTH(diff) count as moved faces — red unless --allow-moved.
local function ab_flags(cls, allow_moved)
  if cls:find("^SAME") or cls == "REFUSE-BOTH(same)" then
    return GREEN, false, false
  end
  if cls:find("^ICE") then
    return RED, false, true
  end
  return RED, true, not allow_moved
end

-- -------------------------------------------------------------- verbs ----
local function usage()
  io.stderr:write([[alm_fast.lua — surgical single-case runner
  snap <tag> [--bin P] [--repo R] [--force] [--allow-stale] [--allow-debug]
  list
  run <target...> [--base T] [--dumps CSV] [--lanes one|fast|full] [--flag F]
      [--no-gate] [--no-oracle] [--no-shift] [--churn] [--repeat N] [--diff]
      [--allow-moved] [--timeout S] [--allow-stale] [--allow-debug] [--build]
  laws [--strict] [--audit] [--facts] [--only S] [--bin P] [--allow-stale]
       [--timeout S]                       (lua_llvm only; hands off to law_check.lua)
  clean
targets: a .lua path, or a case name/substring in <repo>/cases/.
exit: 0 green, 1 red, 2 usage/config/stale.
]])
end

local function meta_get(m, k)
  return ("\n" .. (m or "")):match("\n" .. k .. "=([^\n]+)")
end

local function cmd_list()
  local p = io.popen("ls -1 " .. shq(STATE .. "/baselines") .. " 2>/dev/null")
  local any = false
  if p then
    for tag in p:lines() do
      if not tag:match("%.meta$") then
        any = true
        local m = read(STATE .. "/baselines/" .. tag .. ".meta")
        print(string.format("%-22s %-8s %-6s %-10s %s", tag,
          meta_get(m, "profile") or "?", meta_get(m, "dirty") or "?",
          meta_get(m, "commit") or "?", meta_get(m, "saved_at") or "?"))
      end
    end
    p:close()
  end
  if not any then print("(no snapshots — save one with: alm_fast.lua snap <tag>)") end
end

local function cmd_snap(tag, o)
  if not tag or not tag:match("^[A-Za-z0-9._-]+$") then
    die(2, "snap needs a tag matching [A-Za-z0-9._-]")
  end
  local bin = canon(o.bin or (repo_dir(o.repo) .. "/target/release/alm"))
  if not exists(bin) then die(2, "no binary at " .. bin) end
  if profile_of(bin) == "debug" and not o.allow_debug then
    die(2, "refusing to snapshot a DEBUG binary (" .. bin .. ") — pass --allow-debug")
  end
  if not o.allow_stale and freshness_stale(repo_dir(o.repo), bin) then
    die(2, "STALE BINARY — sources are newer than " .. bin .. " (rebuild, or --allow-stale)")
  end
  os.execute("mkdir -p " .. shq(STATE .. "/baselines"))
  local dest = STATE .. "/baselines/" .. tag
  if not o.force and exists(dest) then
    die(2, "snapshot '" .. tag .. "' exists — pass --force to overwrite")
  end
  os.execute("cp " .. shq(bin) .. " " .. shq(dest) .. " && chmod +x " .. shq(dest))
  local gh = io.popen("cd " .. shq(repo_dir(o.repo)) .. " && git rev-parse --short HEAD 2>/dev/null")
  local commit = gh and gh:read("*l") or "?"
  if gh then gh:close() end
  local gd = io.popen("cd " .. shq(repo_dir(o.repo)) .. " && git status --porcelain 2>/dev/null")
  local dirty = (gd and gd:read("*a") or "") ~= ""
  if gd then gd:close() end
  write(dest .. ".meta", table.concat({
    "repo=" .. o.repo, "bin=" .. bin, "profile=" .. profile_of(bin),
    "commit=" .. (commit or "?"), "dirty=" .. (dirty and "yes" or "no"),
    "saved_at=" .. os.date("%Y-%m-%dT%H:%M:%S"),
  }, "\n") .. "\n")
  print(GREEN .. "snap " .. tag .. "\27[0m  <- " .. bin .. " (" .. profile_of(bin)
    .. ", " .. (commit or "?") .. (dirty and "-dirty" or "") .. ")")
end

local function cmd_clean()
  prune_dead_tmp()
  os.remove(STATE .. "/tmp/fresh.txt")
  os.execute("du -sh " .. shq(STATE) .. " 2>/dev/null")
  os.execute("du -sh " .. shq(repo_dir("lua_llvm") .. "/target/rig") .. " 2>/dev/null | sed 's/^/rig (read-only): /'")
end

-- ------------------------------------------------------- laws handoff ---
-- The law catalog's specialty check: law_check.lua validates the catalog
-- (schema, triggers, rot) and --facts replays every law-linked refusal
-- through the real binary. Compose, don't duplicate — the same rule the
-- test.lua gate leg already follows.
local function cmd_laws(_, o)
  if o.repo ~= "lua_llvm" then
    die(2, "law_check.lua lives in lua_llvm — pass --repo lua_llvm or run from lua_llvm/")
  end
  local lc = repo_dir("lua_llvm") .. "/law_check.lua"
  if not exists(lc) then die(2, "no law_check.lua at " .. lc) end
  local parts = { "lua", shq(lc) }
  if o.laws_quiet then parts[#parts + 1] = "--quiet" end
  if o.laws_strict then parts[#parts + 1] = "--strict" end
  if o.laws_audit then parts[#parts + 1] = "--audit" end
  if o.laws_facts then parts[#parts + 1] = "--facts" end
  if o.laws_only then parts[#parts + 1] = "--only"; parts[#parts + 1] = o.laws_only end
  if o.bin then parts[#parts + 1] = "--bin"; parts[#parts + 1] = canon(o.bin) end
  if o.allow_stale then parts[#parts + 1] = "--allow-stale" end
  if o.timeout then parts[#parts + 1] = "--timeout"; parts[#parts + 1] = tostring(o.timeout) end
  os.exit(sh(table.concat(parts, " ")), true)
end

-- ------------------------------------------------------------ run verb ---
local function resolve_target(t, repo)
  if t:find("%.lua$") then
    local full = t
    if t:sub(1, 1) ~= "/" then full = (os.getenv("PWD") or ".") .. "/" .. t end
    if exists(full) then
      local name = full:match("([^/]+)%.lua$")
      local in_cases = full:find("/" .. repo .. "/cases/") ~= nil
      return full, name, in_cases
    end
  end
  local exact = repo_dir(repo) .. "/cases/" .. t .. ".lua"
  if exists(exact) then return exact, t, true end
  local p = io.popen("cd " .. shq(repo_dir(repo) .. "/cases")
    .. " && ls *.lua 2>/dev/null | grep -F " .. shq(t) .. " | LC_ALL=C sort")
  local matches = {}
  if p then for l in p:lines() do matches[#matches + 1] = l:gsub("%.lua$", "") end; p:close() end
  if #matches == 0 then die(2, "no case matches '" .. t .. "' in " .. repo .. "/cases/") end
  if #matches > 1 then
    die(2, "'" .. t .. "' matches " .. #matches .. " cases (" ..
      table.concat(matches, " ") .. ") — pick one (surgical = explicit)")
  end
  return repo_dir(repo) .. "/cases/" .. matches[1] .. ".lua", matches[1], true
end

local function alm(bin, flags, args, outfile, errfile)
  local parts = { shq(bin) }
  for _, f in ipairs(flags) do parts[#parts + 1] = shq(f) end
  for _, a in ipairs(args) do parts[#parts + 1] = shq(a) end
  return sh(table.concat(parts, " "), outfile or (SCRATCH .. "/alm.out"), errfile)
end

-- runs <binpath> under timeout, captures stdout/stderr to files; the
-- CALLER deletes the binary right after its final run (the Disk Law)
local function run_binary(binpath, out, err)
  local rc = decode(os.execute("timeout " .. o_timeout .. " " .. shq(binpath)
    .. " > " .. shq(out) .. " 2> " .. shq(err)))
  return { rc = rc, out = read(out) or "", err = read(err) or "" }
end

local function cmd_run(targets, o)
  if #targets == 0 then usage(); die(2, "run needs at least one target") end
  o_timeout = o.timeout or tonumber(os.getenv("RIG_TIMEOUT")) or 10
  if not o_timeout or o_timeout < 1 or math.floor(o_timeout) ~= o_timeout then
    die(2, "--timeout / RIG_TIMEOUT needs a positive whole number of seconds")
  end
  if o.repeat_n then
    if o.repeat_n < 1 or math.floor(o.repeat_n) ~= o.repeat_n then
      die(2, "--repeat needs a positive whole number")
    end
  end
  local repo = repo_dir(o.repo)
  local bin = canon(o.bin or (repo .. "/target/release/alm"))
  if o.build then
    print(DIM .. "building " .. o.repo .. " (release)..." .. "\27[0m")
    if sh("cd " .. shq(repo) .. " && cargo build --release --workspace --quiet") ~= 0 then
      die(2, "cargo build failed in " .. repo)
    end
  end
  if not exists(bin) then die(2, "no binary at " .. bin .. " (pass --build or --bin)") end
  if not o.allow_stale and freshness_stale(repo, bin) then
    die(2, "STALE BINARY — " .. bin .. " is older than sources (rebuild, or --allow-stale)")
  end
  local base_bin, base_profile = nil, nil
  if o.base then
    if exists(STATE .. "/baselines/" .. o.base) then
      base_bin = STATE .. "/baselines/" .. o.base
      base_profile = meta_get(read(base_bin .. ".meta"), "profile")
    elseif exists(o.base) then
      base_bin = canon(o.base)
      base_profile = profile_of(base_bin)
    else
      die(2, "--base: no snapshot or file '" .. o.base .. "'")
    end
    local tp = profile_of(bin)
    if (base_profile == "debug") ~= (tp == "debug") and not o.allow_debug then
      die(2, "profile mismatch: base=" .. tostring(base_profile) .. " target=" .. tp
        .. " (--allow-debug to override)")
    end
  end
  fresh_scratch()
  local dumps = o.dumps or (o.base and "ir,shape,own" or "none")
  if dumps == "all" then dumps = "ir,shape,own,ast,tokens,llvm" end
  local dump_kinds = {}
  if dumps ~= "none" then
    for k in dumps:gmatch("[^,]+") do dump_kinds[#dump_kinds + 1] = "--dump-" .. k end
  end
  local ab_flags_custom = o.custom_lane and o.custom_lane[1].flags or {}
  local any_red = false

  -- leg 0: the law-catalog preflight (lua_llvm only) — text-tier, cheap,
  -- quiet when green. A catalog that no longer matches the tree reds the
  -- run before any case does: the law layer is load-bearing too. The full
  -- execution pass is `alm_fast.lua laws --facts`.
  if o.repo == "lua_llvm" and not o.no_laws then
    local lc = repo_dir("lua_llvm") .. "/law_check.lua"
    if exists(lc) then
      local lo = SCRATCH .. "/laws.out"
      local rc = sh("cd " .. shq(repo_dir("lua_llvm")) .. " && lua " .. shq(lc) .. " --quiet", lo)
      local txt = read(lo) or ""
      if rc == 0 then
        local n = txt:match("summary: ok (%d+)")
        print(DIM .. "  laws      ok" .. (n and (" · " .. n .. " laws green") or "") .. "\27[0m")
      else
        print(RED .. "  laws      RED — the law catalog no longer matches the tree" .. "\27[0m")
        io.stdout:write(txt)
        any_red = true
      end
    end
  end

  for _, t in ipairs(targets) do
    local t0 = wall()
    local case_red, case_moved = false, 0
    local full, name, in_cases = resolve_target(t, o.repo)
    local src = read(full) or die(2, "cannot read " .. full)
    print(BOLD .. "== " .. name .. "\27[0m " .. DIM ..
      (in_cases and ("(corpus, " .. o.repo .. ")") or "(standalone)") .. "\27[0m")

    -- leg 1: the authoritative gate for corpus cases (compose, don't duplicate).
    -- It grades refusals, fatals, catalogued splits and `--@` materializations;
    -- the standalone leg would false-red on exactly those, so when the gate
    -- runs it runs ALONE.
    local gate_ran = false
    if in_cases and not o.no_gate and not o.lanes and not o.custom_lane
        and not o.churn and not o.repeat_n then
      gate_ran = true
      local t1 = wall()
      local g_out, g_err = SCRATCH .. "/gate.out", SCRATCH .. "/gate.err"
      local rc = sh("cd " .. shq(repo) .. " && ALM_BIN=" .. shq(bin) .. " lua test.lua " .. shq(name),
        g_out, g_err)
      local gtxt = read(g_out) or ""
      local multi
      do
        local mp = io.popen("cd " .. shq(repo .. "/cases")
          .. " && ls *.lua 2>/dev/null | grep -Fc " .. shq(name))
        multi = tonumber(mp and mp:read("*l")) or 1
        if mp then mp:close() end
      end
      if rc == 0 then
        print("  gate      " .. GREEN .. "OK" .. "\27[0m " .. (gtxt:match("ALL GREEN — .*$") or "")
          .. (multi > 1 and ("  " .. RED .. "note: the filter matched " .. multi .. " cases" .. "\27[0m") or "")
          .. string.format(DIM .. " (%.1fs)" .. "\27[0m", wall() - t1))
      else
        print("  gate      " .. RED .. "RED" .. "\27[0m " .. (gtxt:match("RED — .*$") or ("rc=" .. rc))
          .. string.format(DIM .. " (%.1fs)" .. "\27[0m", wall() - t1))
        case_red = true
      end
    end

    -- source prep: churn markers (always — the A/B legs grade this same
    -- source). The base-1 materialization is prepared only for the
    -- standalone leg: a corpus `--@` or unterminated-literal case must pass
    -- straight from the gate into the A/B legs without the shifter firing.
    local work = src
    if o.churn then
      local markers = 0
      for _ in work:gmatch("%-%- @churn") do markers = markers + 1 end
      if markers == 0 then
        die(2, "--churn needs at least one `-- @churn` marker line (placed between the suspect free and the suspect read)")
      end
      work = "local function _alm_churn() for _ci = 1, 200 do local _j = {999900 + _ci, _ci} end end\n\n"
        .. work:gsub("%-%- @churn", "_alm_churn()")
    end
    local s_orig, s_shift = SCRATCH .. "/src.lua", SCRATCH .. "/src.shift.lua"
    write(s_orig, work)
    if not gate_ran then
      local shifted, why = work, nil
      if not o.no_shift then shifted, why = shift_source(work) end
      if not shifted then die(2, "shift: " .. why) end
      write(s_shift, shifted)
    end

    -- standalone leg (oracles + lanes) — only when the gate did NOT run
    if not gate_ran then
      local oracle_out = {}
      if not o.no_oracle then
        for _, orb in ipairs({ { name = "lua", bin = o.lua }, { name = "luajit", bin = o.luajit } }) do
          local oo, oe = SCRATCH .. "/orb." .. orb.name .. ".out", SCRATCH .. "/orb." .. orb.name .. ".err"
          local rc = sh("timeout " .. o_timeout .. " " .. shq(orb.bin) .. " " .. shq(s_shift), oo, oe)
          oracle_out[#oracle_out + 1] = { name = orb.name, rc = rc, out = read(oo) or "", err = read(oe) or "" }
        end
      end
      local lanes = o.custom_lane or lanes_of(o.lanes or "fast")
      local lane_lines = {}
      for _, ln in ipairs(lanes) do
        local lsrc = (not o.no_shift and needs_shift(ln)) and s_shift or s_orig
        local ce = SCRATCH .. "/c.err"
        local crc = alm(bin, ln.flags, { "--exe", "-o", SCRATCH .. "/case.bin", lsrc }, nil, ce)
        local ck = grade_compile(crc, read(ce) or "")
        if ck ~= "OK" then
          lane_lines[#lane_lines + 1] = ln.label .. " " .. RED .. ck .. "\27[0m"
          case_red = true
        else
          local sigs, label, lk = {}, nil, 0
          for _ = 1, (o.repeat_n or 1) do
            local r = run_binary(SCRATCH .. "/case.bin", SCRATCH .. "/r.out", SCRATCH .. "/r.err")
            local vk, leakn = grade_run(r.rc, r.err)
            lk = leakn or lk
            if vk ~= "OK" then label = vk; case_red = true; break end
            if not o.no_oracle then
              local survivors, matched, names = 0, 0, {}
              for _, orb in ipairs(oracle_out) do
                if orb.rc == 0 then
                  survivors = survivors + 1
                  if orb.out == r.out then matched = matched + 1; names[#names + 1] = orb.name end
                end
              end
              if survivors == 0 then label = "NO-ORACLE"
              elseif matched == survivors then
                label = "AGREE(" .. table.concat(names, "+") .. ")"
                if #names < #oracle_out then label = "AGREE-sole(" .. table.concat(names, "+") .. ")" end
              else label = "SPLIT"; case_red = true end
            else label = "OK" end
            sigs[#sigs + 1] = tostring(r.rc) .. "\0" .. r.out .. "\0" .. norm(r.err)
          end
          if label == "OK" or (label or ""):find("^AGREE") then
            if (o.repeat_n or 1) > 1 then
              for i = 2, #sigs do
                if sigs[i] ~= sigs[1] then label = "NONDET"; case_red = true end
              end
            end
          end
          os.remove(SCRATCH .. "/case.bin")
          local color = (label and (label:find("^AGREE") or label == "OK")) and GREEN or RED
          lane_lines[#lane_lines + 1] = ln.label .. " " .. color .. label ..
            (lk > 0 and (" leak=" .. lk) or "") .. "\27[0m"
        end
      end
      print("  lanes     " .. table.concat(lane_lines, "  ·  "))
    end

    -- inspection dumps (a --dumps request without --base prints them)
    if dumps ~= "none" and not o.base then
      for _, kind in ipairs(dump_kinds) do
        local do_, de = SCRATCH .. "/show.out", SCRATCH .. "/show.err"
        local drc = alm(bin, ab_flags_custom, { kind, s_orig }, do_, de)
        if drc ~= 0 then
          io.stderr:write(read(de) or "")
        end
        print("  dump      " .. DIM .. kind:gsub("^%-%-dump%-", "") .. "\27[0m")
        io.stdout:write(read(do_) or "")
      end
    end

    -- dump A/B + run A/B against the baseline (on the possibly-churned source)
    if base_bin then
      local dparts = {}
      for _, kind in ipairs(dump_kinds) do
        local bo, be = SCRATCH .. "/bd.out", SCRATCH .. "/bd.err"
        local no_, ne = SCRATCH .. "/nd.out", SCRATCH .. "/nd.err"
        local brc = alm(base_bin, ab_flags_custom, { kind, s_orig }, bo, be)
        local nrc = alm(bin, ab_flags_custom, { kind, s_orig }, no_, ne)
        local bt, nt = read(bo) or "", read(no_) or ""
        local berr, nerr = read(be) or "", read(ne) or ""
        local bice = brc >= 128 or berr:find("panicked at", 1, true) ~= nil
        local nice = nrc >= 128 or nerr:find("panicked at", 1, true) ~= nil
        local cls
        if bice or nice then
          cls = "ICE(" .. (bice and "base" or "") .. ((bice and nice) and "+" or "")
            .. (nice and "new" or "") .. ")"
        elseif brc ~= 0 and nrc ~= 0 then
          cls = norm(berr) == norm(nerr) and "REFUSE-BOTH(same)" or "REFUSE-BOTH(diff)"
        elseif brc ~= 0 then cls = "REFUSE-SIDE(base)"
        elseif nrc ~= 0 then cls = "REFUSE-SIDE(new)"
        elseif bt == nt then cls = "SAME"
        else cls = "MOVED" end
        local col, ismov, isred = ab_flags(cls, o.allow_moved)
        case_moved = case_moved + (ismov and 1 or 0)
        if isred then case_red = true end
        dparts[#dparts + 1] = kind:gsub("^%-%-dump%-", "") .. " " .. col .. cls .. "\27[0m"
        if o.diff and (cls:find("^MOVED") or cls == "REFUSE-BOTH(diff)" or cls:find("^REFUSE%-SIDE")) then
          write(SCRATCH .. "/d.a", bt); write(SCRATCH .. "/d.b", nt)
          os.execute("diff -u " .. shq(SCRATCH .. "/d.a") .. " " .. shq(SCRATCH .. "/d.b")
            .. " 2>/dev/null | head -40")
          if cls:find("^REFUSE%-SIDE") or cls == "REFUSE-BOTH(diff)" then
            print(DIM .. "            base stderr: " .. norm(berr) .. "\27[0m")
            print(DIM .. "            new  stderr: " .. norm(nerr) .. "\27[0m")
          end
        end
      end
      print("  dump-ab   " .. table.concat(dparts, "  "))

      if not o.no_run_ab then
        local results = {}
        for _, side in ipairs({ { who = "base", bin = base_bin }, { who = "new", bin = bin } }) do
          local ab_bin = SCRATCH .. "/ab." .. side.who .. ".bin"
          local ce = SCRATCH .. "/ab." .. side.who .. ".err"
          local crc = alm(side.bin, ab_flags_custom, { "--exe", "-o", ab_bin, s_orig }, nil, ce)
          local ck = grade_compile(crc, read(ce) or "")
          local r = { rc = -1, out = "", err = "" }
          if ck == "OK" then
            r = run_binary(ab_bin, SCRATCH .. "/ab.out", SCRATCH .. "/ab.err")
          else
            r.err = read(ce) or ""
          end
          os.remove(ab_bin)                 -- the Disk Law: right after its run
          results[#results + 1] = { who = side.who, ck = ck, rc = r.rc, out = r.out, err = r.err }
        end
        local a, b = results[1], results[2]
        local cls
        local aice, bice = a.ck == "ICE", b.ck == "ICE"
        if aice or bice then
          cls = "ICE(" .. (aice and "base" or "") .. ((aice and bice) and "+" or "")
            .. (bice and "new" or "") .. ")"
        elseif a.ck ~= b.ck then
          cls = "REFUSE-SIDE(" .. (a.ck ~= "OK" and "base" or "new") .. ":" ..
            (a.ck ~= "OK" and a.ck or b.ck) .. ")"
        elseif a.ck ~= "OK" then
          cls = norm(a.err) == norm(b.err) and "REFUSE-BOTH(same)" or "REFUSE-BOTH(diff)"
        elseif a.rc ~= b.rc or a.out ~= b.out or leak_count(a.err) ~= leak_count(b.err)
            or norm(a.err) ~= norm(b.err) then cls = "MOVED(run)"
        else cls = "SAME" end
        local col, ismov, isred = ab_flags(cls, o.allow_moved)
        case_moved = case_moved + (ismov and 1 or 0)
        if isred then case_red = true end
        print("  run-ab    " .. col .. cls .. "\27[0m")
        if o.diff and (cls:find("^MOVED") or cls == "REFUSE-BOTH(diff)" or cls:find("^REFUSE%-SIDE")) then
          if a.rc ~= b.rc then
            print(DIM .. "            rc: base=" .. a.rc .. " new=" .. b.rc .. "\27[0m") end
          local la, lb = leak_count(a.err), leak_count(b.err)
          if la ~= lb then
            print(DIM .. "            leak: base=" .. la .. " new=" .. lb .. "\27[0m") end
          if a.out ~= b.out then
            write(SCRATCH .. "/r.a", a.out); write(SCRATCH .. "/r.b", b.out)
            os.execute("diff -u " .. shq(SCRATCH .. "/r.a") .. " " .. shq(SCRATCH .. "/r.b")
              .. " | head -40")
          end
          if norm(a.err) ~= norm(b.err) then
            print(DIM .. "            base stderr: " .. norm(a.err) .. "\27[0m")
            print(DIM .. "            new  stderr: " .. norm(b.err) .. "\27[0m")
          end
        end
      end
    end
    if case_red then any_red = true end
    print("  verdict   " ..
      (case_red and (RED .. "RED" .. "\27[0m") or (GREEN .. "GREEN" .. "\27[0m")) ..
      (case_moved > 0 and
        (DIM .. "  · " .. case_moved .. " MOVED" ..
          (o.allow_moved and " (informational)" or "") .. "\27[0m") or "") ..
      string.format(DIM .. " (%.2fs)" .. "\27[0m", wall() - t0))
  end
  cleanup()
  os.exit(any_red and 1 or 0, true)
end

-- --------------------------------------------------------------- main ----
local function main()
  os.execute("mkdir -p " .. shq(STATE .. "/tmp") .. " " .. shq(STATE .. "/baselines"))
  local verb = table.remove(arg, 1)
  local o = { repo = "lua_llvm", lua = os.getenv("LUA55") or "lua",
              luajit = os.getenv("LUAJIT") or "luajit" }
  local cwd = os.getenv("PWD") or ""
  for r in pairs(REPOS) do
    if cwd:find("/" .. r .. "(/|$)") then o.repo = r end
  end
  local targets = {}
  while #arg > 0 do
    local a = table.remove(arg, 1)
    local function val(what)
      local v = table.remove(arg, 1)
      if not v then die(2, what .. " needs a value") end
      return v
    end
    local function posint(what)
      local v = tonumber(val(what))
      if not v or v < 1 or math.floor(v) ~= v then die(2, what .. " needs a positive whole number") end
      return v
    end
    if a == "--repo" then
      o.repo = val("--repo")
      if not REPOS[o.repo] then die(2, "unknown repo " .. o.repo) end
    elseif a == "--bin" then o.bin = val("--bin")
    elseif a == "--base" then o.base = val("--base")
    elseif a == "--dumps" then o.dumps = val("--dumps")
    elseif a == "--lanes" then
      o.lanes = val("--lanes")
      if not ({ one = true, fast = true, full = true })[o.lanes] then
        die(2, "--lanes is one|fast|full")
      end
    elseif a == "--flag" then
      o.custom_lane = o.custom_lane or { { label = "custom", flags = {} } }
      o.custom_lane[1].flags[#o.custom_lane[1].flags + 1] = val("--flag")
    elseif a == "--no-gate" then o.no_gate = true
    elseif a == "--no-laws" then o.no_laws = true
    elseif a == "--quiet" then o.laws_quiet = true
    elseif a == "--strict" then o.laws_strict = true
    elseif a == "--audit" then o.laws_audit = true
    elseif a == "--facts" then o.laws_facts = true
    elseif a == "--only" then o.laws_only = val("--only")
    elseif a == "--no-oracle" then o.no_oracle = true
    elseif a == "--no-shift" then o.no_shift = true
    elseif a == "--no-run-ab" then o.no_run_ab = true
    elseif a == "--churn" then o.churn = true
    elseif a == "--diff" then o.diff = true
    elseif a == "--allow-moved" then o.allow_moved = true
    elseif a == "--allow-stale" then o.allow_stale = true
    elseif a == "--allow-debug" then o.allow_debug = true
    elseif a == "--build" then o.build = true
    elseif a == "--force" then o.force = true
    elseif a == "--repeat" then o.repeat_n = posint("--repeat")
    elseif a == "--timeout" then o.timeout = posint("--timeout")
    elseif a:match("^%-%-") then usage(); die(2, "unknown flag " .. a)
    else targets[#targets + 1] = a end
  end

  if verb == "snap" then cmd_snap(targets[1], o); cleanup(); os.exit(0, true)
  elseif verb == "list" then cmd_list()
  elseif verb == "clean" then cmd_clean()
  elseif verb == "laws" then cmd_laws(targets, o)
  elseif verb == "run" then cmd_run(targets, o)
  else usage(); die(2, verb and ("unknown verb '" .. verb .. "'") or "no verb") end
end

xpcall(main, function(e)
  cleanup()
  io.stderr:write(RED .. "alm_fast: internal error: " .. tostring(e) .. "\27[0m\n")
  os.exit(2, true)
end)
