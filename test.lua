#!/usr/bin/env lua
-- test.lua — the minimal proof engine.
--
-- Three standards arbitrate every case:
--   1. the dialect's own laws   (.want pins + the law catalog)
--   2. lua5.4
--   3. luajit
-- The two Luas arbitrate each other; alm is judged against their
-- agreement; a runtime pair that cannot arbitrate yields its own
-- verdict, never a pass. A split is green only when the law catalog
-- (below) names the law that explains it — an unnamed split is a finding.
--
-- Cases live in want_cases/ as plain .lua files. Expectations live beside
-- them as <name>.want, frozen from observation (`--freeze`), never
-- written first. A case without a .want is a probe: the rig observes
-- and reports, and the gate stays green while you explore.
--
-- Two things the gate will not grade, both Card 1. An ice — the
-- compiler aborting (exit >= 128, or a stderr carrying Rust's
-- "panicked at") — is its own verdict, red on every lane and on probes
-- too: an aborting case cannot be green, and --freeze dies on it
-- instead of pinning the crash. A refusal pattern may not be empty:
-- it would match anything — and no pin's pattern may be malformed: a
-- pattern that cannot compile dies at its line at load, validated
-- statically (a byte-probe only caught the shapes its traversal
-- reached — /foo[/ loaded clean, /f[/ raised). A compile that hangs
-- (timeout) and an exe exiting nonzero with no fatal or leak marker
-- (efail) are their own verdicts, red like the ice.
-- And the tree is guarded against the binary
-- it runs: a source of the resolved binary (src/,
-- crates/alm-abi, crates/alm-driver, the manifests) newer than that
-- binary, or a file under crates/alm-rt newer than the runtime the
-- binary links, is a config error naming that channel's build. The
-- channel is the release one — target/release/alm, the end product —
-- unless ALM_BIN names a binary under target/<profile>/, which grades
-- with that profile's runtime and is guarded like the release one; a
-- binary outside target/ is foreign, and whoever names it owns its
-- freshness.
--
-- Shift routing: cases are canonical base-0 programs — the default
-- lane and every lane without --index-base=1 run the file verbatim.
-- test.lua materializes the base-1 spelling under Per-Table Frame
-- Coherence: bracket integer literals [k] travel to [k+1] (Frame S)
-- unless a trailing `--@` comment holds that line's literals in
-- Frame A; dynamic indices [e] stay unshifted (Frame A) unless
-- parenthesized `[(expr)]` opts that single suffix into Frame S as
-- `[(expr) + 1]` (a parenthesized decimal literal `[(k)]` stays a
-- literal and increments in place; combining `--@` and `[(...)]` on
-- the same line is a config error). Strings, comments, negative keys
-- and for headers never move. lua5.4, luajit and every
-- --index-base=1 lane run the materialization, so those arbitrate
-- byte-identical programs. The transform sits on the arbitrated side,
-- never the pinned side: a mis-shift shows up as base-0 lanes
-- disagreeing with the Luas — split:?, red (note: coinciding absent
-- or equal slots are silent to stdout, so cases using `--@` or
-- `[(...)]` declare each table's frame in their header comment).
-- `shift: off` runs the verbatim file everywhere (dialect cases:
-- position-encoding output, sparse-key probes, Frame-S + `#` tables).
--
-- The Lua-side copy: the dialect's sys_alloc_count()/sys_exec_count()
-- read runtime counters no real Lua has, so the copy the Luas run
-- defines the counters a source names as no-ops. The alm lanes never
-- see it (a local would shadow the real builtin); a count that reaches
-- the output cannot agree and splits, red — the shim buys arbitration
-- of the program, never agreement of counters.
--
-- The matrix: every case runs on every surface — 32 toggle
-- combinations (the five independent flags) plus the two compat
-- presets = 34 lanes. A .want may trim: `matrix: minimal` = default +
-- single flips + presets; `matrix: off` = the default lane alone;
-- `lanes:` replaces the matrix with explicit flag lanes (comma-separated
-- flagsets, each `--flag=value` or a --compat=X preset whose implied set
-- expands like a preset lane's) — the lane economy for new toggles: a
-- case grades exactly the surfaces its law needs and no family doubles
-- the matrix for anyone. matrix: and lanes: are mutually exclusive.
--
-- .want grammar (one directive per line, # comments, unknown = error):
--   alm: accept | refuse /lua-pattern/
--   exe: agree | out /pat/ | fatal /pat/ | leak
--   stdout: out /pat/                      (Card 40: the default lane's
--     stdout pinned regardless of the run's kind — the companion of
--     exe: fatal, whose pin grades the stderr message and cannot
--     grade the lines printed before the fatal)
--   lib: <file> [flags]                    (Card 41: the two-stage case
--     shape — <file> is an underscore-prefixed sibling source,
--     compiled --lib into the lane's work directory before the
--     case's own build, so the program's ffi.load finds it by its
--     relative name; one per case, a duplicate is a config error)
--   liberr: /pat/                          (Card 41: the lib: pre-build's
--     stderr pinned — the boundary report it prints is the only
--     surface that shows the arg table's esize)
--   alm@<lane>: accept | refuse /pat/      (criterion 6: the named
--   exe@<lane>: agree | out /pat/ | fatal /pat/ | leak   lane's own verdict —
--     <lane> is one of this case's labels: `default`, a matrix label
--     (index-base=1, …, compat:lua5.4) or a lanes: label (nil=minimal,
--     nil=minimal+dynamic=minimal, …). A pin naming no lane of the
--     case is a load error. The unnamed alm:/exe: stay the default
--     lane's pins; an @-pin grades its own lane's check (alm@) or run
--     (exe@) with the same kind/pattern law. Pattern bodies carry no
--     colon (the lex quirk every directive shares).)
--   lua54: runs | out /pat/ | fails /pat/
--   luajit: runs | out /pat/ | fails /pat/
--   Card 40: every out pattern (exe:, exe@:, lua54:, luajit:, stdout:)
--   may carry the two-character token \n — the loader decodes it to a
--   real newline before matching, and \\ to one backslash, so output
--   containing a literal backslash-n encodes unambiguously (the freeze
--   doubles every literal backslash before joining the lines with \n).
--   Freeze-minted out pins cover the whole stdout, anchored ^…$;
--   existing first-line pins stay valid — matching is an unanchored
--   find, and a preserved pin keeps its text verbatim.
--   pair: agree | split
--   split: <divergence id from the catalog>
--   split@<lane>: <divergence id from the catalog>   (Card 22: the
--     per-lane split pin — the named lane's divergence is excused by
--     its own law, not by the default lane's stdout matching. The
--     selector is one of this case's labels, validated like the
--     alm@/exe@ selectors; `?` grades red like split: ?. The Anchor
--     Law: a non-default split@<lane> carrying a real id requires
--     exe@<lane>: out /pat/ on the same lane — the anchor is what
--     pins the excused output, since the sibling rule (the lane's
--     stdout == the default lane's) cannot hold on an opt-in lane.
--     split: and split@default: are the same pin; both at once is a
--     load error. A split@ whose law does not apply to its lane's
--     surface grades split:?, red, like any unnamed split.)
--   stable: refuse | agree      (matrix law: holds on every lane)
--   matrix: full | minimal | off
--   lanes: <flagset>[, <flagset>…]  (explicit lanes; excludes matrix:)
--   shift: on | off             (default on; off = every lane verbatim)
--   oracle: lua-fails           (declared when both Luas fail the source)
-- alm/exe/split are judged on the default lane; stable on all lanes;
-- an @-pinned lane is judged by its own pin (a split@<lane> excuses
-- its own lane's divergence through its own law, anchored by that
-- lane's exe@ pin). A split is green only
-- where the .want pins its catalog id AND — for the default-scoped
-- split: — the excused lane's stdout matches the default lane's; an
-- unpinned mismatch is split:?, red, on every lane. One surviving
-- interpreter arbitrates too (verdict agree-one, tallied apart);
-- pair-none — both Luas failing the source — needs `oracle: lua-fails`
-- declared.
--
-- Usage:
--   lua test.lua                 gate: every case, its full matrix
--   lua test.lua <substr>        only cases whose name contains substr
--   lua test.lua --lanes=check   compile lane only (no builds, no runs)
--   lua test.lua --freeze NAME   observe NAME, write want_cases/NAME.want
--                                (add --no-shift to freeze unshifted)
--   lua test.lua --shift <substr>  print the base-1 materializations
--   lua test.lua --list          list cases and their matrix settings
--
-- Exit codes: 0 green · 1 red · 2 config error.

local function die(msg)
  io.stderr:write("test.lua: " .. msg .. "\n")
  os.exit(2)
end

local script_dir = arg[0]:match("^(.*)[/\\][^/\\]+$") or "."
local function shq(s) return "'" .. s:gsub("'", "'\\''") .. "'" end

local function resolve_dir(d)
  local f = io.popen("cd " .. shq(d) .. " 2>/dev/null && pwd")
  local out = f and f:read("*l")
  if f then f:close() end
  return (out and out ~= "") and out or nil
end

-- canonical spelling of a path: the directory is resolved (cd + pwd),
-- so `.`/`..`/symlink spellings collapse to the one form a prefix test
-- can match — ./target/debug/alm must be seen as target/debug/alm, or
-- the profile stays unnamed and the guard silently skips (measured: the
-- ./ spelling graded a stale channel green). A directory that does not
-- resolve returns the path unchanged; the existence check below
-- reports it.
local function canonical_path(p)
  local dir, base = p:match("^(.*)/([^/]+)$")
  if not dir then dir, base = ".", p end
  if dir == "" then dir = "/" end
  local rdir = resolve_dir(dir)
  if not rdir then return p end
  return (rdir == "/" and "" or rdir) .. "/" .. base
end

local ROOT = resolve_dir(script_dir)
if not ROOT then die("cannot resolve the repo root from " .. script_dir) end

-- the channel the gate grades. With no ALM_BIN set: the release
-- channel — target/release/alm, the end product; the debug build is
-- never taken silently. ALM_BIN names a binary and with it a channel:
-- a relative name resolves against the repo root (the root is where
-- every exec runs) and is canonicalized (cd + pwd over its directory),
-- so ./target/debug/alm and .. spellings name — and guard — the same
-- channel as the plain spelling; a binary under target/<profile>/ is
-- this tree's build of that profile — its runtime rides the same
-- directory
-- (ALM_TARGET_DIR is compiled into the driver per profile, measured:
-- the debug driver links target/debug/libalm_rt.a, the release driver
-- the release one), and the guard below guards the whole channel. A
-- binary outside target/ is foreign: whoever names it owns its
-- freshness. An empty ALM_BIN is no name.
local NAMED = os.getenv("ALM_BIN")
if NAMED == "" then NAMED = nil end
local ALM = canonical_path(
  NAMED and (NAMED:sub(1, 1) == "/" and NAMED or ROOT .. "/" .. NAMED)
    or ROOT .. "/target/release/alm")
do
  local f = io.open(ALM, "r")
  if not f then
    if NAMED then die("ALM_BIN names no binary: " .. ALM) end
    die("no target/release/alm — run cargo build --release --workspace, or set ALM_BIN")
  end
  f:close()
end
-- this tree's profile for the named binary, or nil for a foreign one;
-- the ROOT prefix is checked first so a foreign path cannot match by
-- substring accident
local PROFILE
if ALM:sub(1, #ROOT + 1) == ROOT .. "/" then
  PROFILE = ALM:sub(#ROOT + 2):match("^target/([^/]+)/alm$")
end

local LUA54 = os.getenv("LUA54") or "lua5.4"
local LUAJIT = os.getenv("LUAJIT") or "luajit"
-- whole seconds only: exec formats the timeout with %d, which raises
-- "number has no integer representation" on a fraction under lua 5.3+ —
-- a fractional RIG_TIMEOUT is a config error here, at load, not a
-- mid-gate traceback
local TMO_RAW = os.getenv("RIG_TIMEOUT") or "10"
local TMO = tonumber(TMO_RAW)
if not TMO or TMO <= 0 or math.floor(TMO) ~= TMO then
  die("invalid RIG_TIMEOUT: " .. TMO_RAW)
end
local CASES = ROOT .. "/want_cases"
local SCRATCH = ROOT .. "/target/rig"
local HAVE54, HAVEJIT = false, false
local PID, scratch_ready = nil, false
io.stdout:setvbuf("line")

-- the scratch directory is made on first use, not at load: --list and
-- --shift run nothing and touch nothing. PID (the rig's own, read once
-- as the popen shell's $PPID) namespaces every file and workdir the
-- run writes, so two rigs sharing target/rig cannot clobber each other.
local function ensure_scratch()
  if scratch_ready then return end
  os.execute("mkdir -p " .. shq(SCRATCH))
  local f = io.popen("echo $PPID")
  local p = f and f:read("*l")
  if f then f:close() end
  PID = (p and p:match("^%d+$")) or "0"
  scratch_ready = true
end

-- ---------------------------------------------------------------- exec

-- os.execute's shape is the host's: lua5.4/5.5 return true or
-- nil + "exit"|"signal" + code, luajit returns the raw POSIX wait
-- status — an exit of 1 arrives as 256, and 256 read raw is >= 128, so
-- under luajit every refusal graded as an abort (measured: the whole
-- gate red, `ice 34` with exit 256). n<<8 decodes as n, a signal lands
-- at 128 + n (the core-dump bit rides the % 128 away), true is 0.
local function decode_exit(ok, kind, code)
  if ok == true then return 0 end
  if type(ok) == "number" then
    if ok == 0 then return 0 end
    if ok % 256 == 0 then return math.floor(ok / 256) end
    return 128 + (ok % 128)
  end
  if kind == "exit" then return code or 1 end
  return 128 + (code or 1)
end

local seq = 0
local function exec(dir, cmd, tmo)
  ensure_scratch()
  seq = seq + 1
  local out = SCRATCH .. "/out." .. PID .. "." .. seq
  local errf = SCRATCH .. "/err." .. PID .. "." .. seq
  local ok, kind, code = os.execute(string.format(
    "cd %s && timeout -k 1 %d %s >%s 2>%s", shq(dir), tmo or TMO, cmd, shq(out), shq(errf)))
  local rf, ef = io.open(out, "r"), io.open(errf, "r")
  local o = rf and rf:read("*a") or ""
  local e = ef and ef:read("*a") or ""
  if rf then rf:close() end
  if ef then ef:close() end
  os.remove(out)
  os.remove(errf)
  return { code = decode_exit(ok, kind, code), out = o, err = e }
end

local function first_line(s) return (s:match("^(.-)\r?\n") or s):gsub("%s+$", "") end

local function installed(bin)
  local ok = os.execute("command -v " .. shq(bin) .. " >/dev/null 2>&1")
  return ok == true or (type(ok) == "number" and ok == 0)
end

-- ---------------------------------------------------------------- lanes

-- The five independent toggle families; the first value is the default.
local FAMILIES = {
  { flag = "--index-base", vals = { "0", "1" } },
  { flag = "--for-limit",  vals = { "exclusive", "inclusive" } },
  { flag = "--len",        vals = { "reserve", "run" } },
  { flag = "--floor-div",  vals = { "allow", "refuse" } },
  { flag = "--div",        vals = { "const", "runtime" } },
}

local function bit(i, k) return math.floor(i / 2 ^ (k - 1)) % 2 end

-- The default lane is always combos[1]; the compat presets ride last
-- (an explicit toggle conflict-errors against a preset, so a preset is
-- its own lane, never mixed into the 32).
-- The rig's mirror of what each compat preset implies (the catalog
-- matches on the RESOLVED surface — a lane's flags plus, for a preset
-- lane, the flags the preset implies — so this must track presets.rs;
-- combos()'s matrix preset lanes stay the fixed lua5.4/luajit pair,
-- never an iteration over this table).
-- Card 42b rider (Patch C): the presets imply --dynamic=any — presets.rs
-- mints DynamicMode::Any for all three and cli.rs's HELP documents it.
-- The table must match, or a dynamic-token law misclassifies every
-- preset lane.
local PRESET_IMPLIED = {
  ["--compat=alm"] = { "--index-base=0", "--for-limit=exclusive", "--len=reserve",
    "--floor-div=allow", "--div=const", "--nil=minimal", "--dynamic=any" },
  ["--compat=lua5.4"] = { "--index-base=1", "--for-limit=inclusive", "--len=run",
    "--floor-div=allow", "--div=runtime", "--nil=minimal", "--dynamic=any" },
  ["--compat=luajit"] = { "--index-base=1", "--for-limit=inclusive", "--len=run",
    "--floor-div=refuse", "--div=runtime", "--nil=minimal", "--dynamic=any" },
}

local function combos(mode)
  local out = { { label = "default", flags = {} } }
  if mode == "off" then return out end
  if mode == "minimal" then
    for _, fam in ipairs(FAMILIES) do
      out[#out + 1] = {
        label = fam.flag:sub(3) .. "=" .. fam.vals[2],
        flags = { fam.flag .. "=" .. fam.vals[2] },
      }
    end
  else
    local n = #FAMILIES
    for i = 1, 2 ^ n - 1 do
      local flags, names = {}, {}
      for k = 1, n do
        if bit(i, k) == 1 then
          flags[#flags + 1] = FAMILIES[k].flag .. "=" .. FAMILIES[k].vals[2]
          names[#names + 1] = FAMILIES[k].flag:sub(3) .. "=" .. FAMILIES[k].vals[2]
        end
      end
      out[#out + 1] = { label = table.concat(names, "+"), flags = flags }
    end
  end
  for _, p in ipairs({ "lua5.4", "luajit" }) do
    out[#out + 1] = {
      label = "compat:" .. p, flags = { "--compat=" .. p },
      implied = PRESET_IMPLIED["--compat=" .. p],
    }
  end
  return out
end

-- the surface a lane actually runs under, as a set: its flags plus,
-- for a preset lane, the flags the preset implies (the catalog matches
-- on this, not on the bare CLI args)
local function lane_surface(combo)
  local set = {}
  for _, f in ipairs(combo.flags) do set[f] = true end
  for _, f in ipairs(combo.implied or {}) do set[f] = true end
  return set
end

-- a lanes: spec: comma-separated flagsets, each one lane — space-separated
-- --flag=value tokens, or a --compat=X preset whose implied set expands
-- like a preset lane's. The default lane always rides first; the
-- compiler refuses an unknown flag loudly on every lane that passes it.
-- This is the lane economy for new toggles: a case grades exactly the
-- surfaces its law needs, and no family doubles the matrix for anyone.
local function lanes_combos(name, ln, spec)
  local out = { { label = "default", flags = {} } }
  for raw in (spec .. ","):gmatch("([^,]+),") do
    local entry = raw:gsub("^%s+", ""):gsub("%s+$", "")
    if entry == "" then
      die(name .. ".want line " .. ln .. ": empty lanes entry")
    end
    local flags, names, implied = {}, {}, nil
    for tok in entry:gmatch("%S+") do
      if PRESET_IMPLIED[tok] then
        implied = PRESET_IMPLIED[tok]
        names[#names + 1] = tok:gsub("^%-%-compat=", "compat:")
        flags[#flags + 1] = tok
      else
        local fname, fval = tok:match("^%-%-([%w%-]+)=(.+)$")
        if not fname then
          die(name .. ".want line " .. ln .. ": bad lanes token '" .. tok
            .. "' — expected --flag=value")
        end
        names[#names + 1] = fname .. "=" .. fval
        flags[#flags + 1] = tok
      end
    end
    out[#out + 1] = { label = table.concat(names, "+"), flags = flags, implied = implied }
  end
  return out
end

local function alm_cmd(flags)
  local parts = { shq(ALM) }
  for _, f in ipairs(flags) do parts[#parts + 1] = shq(f) end
  return table.concat(parts, " ")
end

local function is_ice(r)
  return r.code >= 128 or r.err:find("panicked at", 1, true) ~= nil
end

local function alm_check(src, flags, libspec)
  -- Card 41: a lib: case is exe-mode — the rig builds it --exe and
  -- its program may ffi.load — so the check rides --exe too (the ffi
  -- gate reads the mode; the default is lib, where ffi.load refuses).
  local cmd = alm_cmd(flags)
  if libspec then cmd = cmd .. " --exe" end
  local r = exec(ROOT, cmd .. " " .. shq(src))
  if r.code == 0 then return { kind = "accept" } end
  -- a hang is its own verdict too: timeout's own exit code, named
  -- before the refusal path can swallow it as a message-less refusal
  if r.code == 124 then return { kind = "timeout", err = r.err, code = r.code } end
  -- an abort is not a refusal (Card 1a): a signal death, or any stderr
  -- carrying Rust's panic header, is its own verdict — a crashed
  -- compiler satisfies no refuse pin
  if is_ice(r) then
    return { kind = "ice", err = r.err, code = r.code }
  end
  return { kind = "refuse", err = r.err }
end

local function alm_run(src, flags, dir, libspec)
  os.execute("mkdir -p " .. shq(dir))
  -- Card 41: the lib: pre-build — the case's sibling module compiles
  -- --lib into the lane's work directory first, so the program's
  -- ffi.load finds it by its relative name (the runtime's ./ prefix
  -- resolves against the lane dir the exe runs in). A failure here is
  -- the lane's bfail, exactly like the case's own build failing; the
  -- boundary report the build prints on stderr is the liberr pin's
  -- subject and rides every run verdict.
  local liberr = nil
  if libspec then
    local out = libspec.file:gsub("%.lua$", ".so")
    local lb = exec(dir, alm_cmd(libspec.flags)
      .. " -o " .. shq(out) .. " --lib " .. shq(CASES .. "/" .. libspec.file))
    if lb.code ~= 0 then
      if lb.code == 124 then return { kind = "timeout", err = lb.err, code = lb.code } end
      if is_ice(lb) then return { kind = "ice", err = lb.err, code = lb.code } end
      return { kind = "bfail", err = lb.err, code = lb.code }
    end
    liberr = lb.err
  end
  local rb = exec(dir, alm_cmd(flags) .. " -o a --exe " .. shq(src))
  -- the build phase is the compiler too: a panic or a hang during
  -- --exe is the same ice/timeout verdict (reported "during build"),
  -- not a plain build failure
  if rb.code ~= 0 then
    if rb.code == 124 then return { kind = "timeout", err = rb.err, code = rb.code } end
    if is_ice(rb) then return { kind = "ice", err = rb.err, code = rb.code } end
    return { kind = "bfail", err = rb.err, code = rb.code }
  end
  local rr = exec(dir, shq("./a"))
  -- the runtime fatal aborts (SIGABRT): the message decides, the code
  -- confirms. Two marker spellings carry deliberate deaths — "alm
  -- fatal:" (the invariant deaths: double free, released row) and
  -- "alm runtime error:" (the Lua-faithful user deaths: the nil
  -- index/len arms, the runtime n/0, the tonumber parse). Both are
  -- alm_fatal! sites; the worded death must grade fatal, not crash —
  -- criterion 6 (the per-lane pin) exists because these shapes could
  -- not be pinned while the marker law knew one spelling.
  if rr.err:find("alm fatal:", 1, true)
    or rr.err:find("alm runtime error:", 1, true) then
    return { kind = "fatal", out = rr.out, err = rr.err, code = rr.code, liberr = liberr }
  end
  if rr.err:find("alm leak error", 1, true) then
    return { kind = "leak", out = rr.out, err = rr.err, code = rr.code, liberr = liberr }
  end
  if rr.code == 124 then return { kind = "timeout", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
  if rr.code >= 128 then return { kind = "crash", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
  -- a clean-stderr nonzero exit is its own verdict (efail): the
  -- runtime's contract is exit 0 on success and stderr markers for
  -- fatal/leak, and an unexplained code must not grade as ran — the old
  -- shape could ride the out pins to agree, green
  if rr.code ~= 0 then return { kind = "efail", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
  return { kind = "ran", out = rr.out, err = rr.err, liberr = liberr }
end

local function interp(bin, src, tmo)
  -- Card 42b rider (Patch A): a pinned interpreter timeout re-verifies
  -- the hang at a 1s cap instead of burning RIG_TIMEOUT every gate.
  local r = exec(CASES, shq(bin) .. " " .. shq(src), tmo)
  if r.code == 124 then return { kind = "timeout", out = r.out, err = r.err } end
  if r.code >= 128 then return { kind = "crash", out = r.out, err = r.err } end
  if r.code ~= 0 then return { kind = "fails", out = r.out, err = r.err } end
  return { kind = "ran", out = r.out }
end

-- ---------------------------------------------------------------- shift
-- shift_up — the base-1 materialization of a canonical base-0 source.
-- Completes the 2x2 frame basis under Per-Table Frame Coherence:
--   - Bracket decimal integers [k] default to Frame S ([k+1]); a
--     trailing `--@` line comment holds that line's literal keys in
--     Frame A ([k]). A hold on a line with no bracket integer is a
--     config error (typo).
--   - Dynamic indices [e] default to Frame A ([e]); wrapping the full
--     bracket interior in balanced parentheses — `[(expr)]` — opts
--     that single suffix into Frame S (`[(expr) + 1]`), shifting any
--     nested brackets inside `expr` recursively. A parenthesized
--     decimal literal `[(k)]` stays a literal (`[(k+1)]`, never
--     `[(k) + 1]`). Combining `--@` and `[(...)]` on the same line is
--     a config error.
-- Strings (short and long), long comments, line comments, negative
-- keys ([-1] is a sparse identity, not a slot), constructor value
-- positions, numeric for headers, and `#` never move; constructor
-- table keys ({ [0] = x }, { [(k)] = x }) are brackets like any other.
-- The matrix cross-checks the transform by construction: a mis-shift
-- changes the base-1 spellings, the Luas arbitrate those bytes, and
-- the base-0 lanes then disagree with the consensus — split:? red
-- (note: coinciding absent/equal slots escape the stdout backstop, so
-- marked cases declare per-table Frame A / Frame S membership).

-- [k] travels with the base: k+1 in exact decimal — tostring(tonumber)
-- loses digits past 2^53, so the increment runs on the characters
-- (leading zeros collapse; the value is what shifts)
local function inc_digits(s)
  s = s:match("^0*(%d+)$") or "0"
  local carry, out = 1, {}
  for i = #s, 1, -1 do
    local d = (s:byte(i) - 48) + carry
    if d == 10 then
      out[i] = "0"
    else
      out[i] = string.char(48 + d)
      carry = 0
    end
  end
  local res = table.concat(out)
  return carry == 1 and ("1" .. res) or res
end

local function count_newlines(s, from, to)
  local c = 0
  local pos = from
  while true do
    local nl = s:find("\n", pos, true)
    if not nl or nl > to then return c end
    c = c + 1
    pos = nl + 1
  end
end

-- scan a short quoted string starting at the opening quote `i`.
-- Returns next_i, new_line, nil on success, or nil, nil, err on an
-- unterminated string (the transform refuses to guess past a broken
-- string; a lexer-error probe case runs shift: off).
local function scan_quoted_string(src, i, line, name)
  local q = src:sub(i, i)
  i = i + 1
  while true do
    local d = src:sub(i, i)
    if d == "" then
      return nil, nil, name .. ": unterminated string at line " .. line
    end
    if d == "\\" then
      -- a backslash-newline continues the string; \r and \r\n are
      -- newlines to Lua too
      local nxt = src:sub(i + 1, i + 1)
      if nxt == "\n" then
        line, i = line + 1, i + 2
      elseif nxt == "\r" and src:sub(i + 2, i + 2) == "\n" then
        line, i = line + 1, i + 3
      elseif nxt == "\r" then
        line, i = line + 1, i + 2
      else
        i = i + 2
      end
    elseif d == q then
      return i + 1, line, nil
    elseif d == "\n" then
      return nil, nil, name .. ": unterminated string at line " .. line
    else
      i = i + 1
    end
  end
end

-- find the `)` matching `(` at `p_open`, skipping nested strings and
-- comments so parens inside literals (e.g. `t[(f(")"))]`) never break
-- balance. Returns p_close, close_line, nil; nil, nil, nil if
-- unbalanced; or nil, nil, err on an unterminated string.
local function find_matching_paren(src, p_open, line, name)
  local n = #src
  local j, depth, cur_line = p_open + 1, 1, line
  while j <= n do
    local c = src:sub(j, j)
    if c == "\n" then
      cur_line, j = cur_line + 1, j + 1
    elseif c == "-" and src:sub(j, j + 1) == "--" then
      local opener = src:match("^--%[=*%[", j)
      if opener then
        local closer = "]" .. string.rep("=", #opener - 4) .. "]"
        local e = src:find(closer, j + #opener, true)
        local to = e and (e + #closer - 1) or n
        cur_line = cur_line + count_newlines(src, j, to)
        j = to + 1
      else
        j = src:find("\n", j, true) or (n + 1)
      end
    elseif c == '"' or c == "'" then
      local nxt, nline, err = scan_quoted_string(src, j, cur_line, name)
      if err then return nil, nil, err end
      j, cur_line = nxt, nline
    elseif c == "[" then
      local opener = src:match("^%[=*%[", j)
      if opener then
        local closer = "]" .. string.rep("=", #opener - 2) .. "]"
        local e = src:find(closer, j + #opener, true)
        local to = e and (e + #closer - 1) or n
        cur_line = cur_line + count_newlines(src, j, to)
        j = to + 1
      else
        j = j + 1
      end
    elseif c == "(" then
      depth = depth + 1
      j = j + 1
    elseif c == ")" then
      depth = depth - 1
      if depth == 0 then return j, cur_line, nil end
      j = j + 1
    else
      j = j + 1
    end
  end
  return nil, nil, nil
end

local function shift_up_try(src, name, line_offset)
  local n = #src
  local i, line = 1, 1 + (line_offset or 0)
  local tokens, holds = {}, {}
  while i <= n do
    local c = src:sub(i, i)
    if c == "\n" then
      line, i = line + 1, i + 1
    elseif c == "-" and src:sub(i, i + 1) == "--" then
      local opener = src:match("^--%[=*%[", i)
      if opener then
        local closer = "]" .. string.rep("=", #opener - 4) .. "]"
        local e = src:find(closer, i + #opener, true)
        local to = e and (e + #closer - 1) or n
        line = line + count_newlines(src, i, to)
        i = to + 1
      else
        local e = src:find("\n", i, true) or (n + 1)
        if (src:sub(i + 2, e - 1):gsub("%s+", "")) == "@" then holds[line] = true end
        i = e
      end
    elseif c == '"' or c == "'" then
      local nxt, nline, err = scan_quoted_string(src, i, line, name)
      if err then return nil, err end
      i, line = nxt, nline
    elseif c == "[" then
      local opener = src:match("^%[=*%[", i)
      if opener then
        local closer = "]" .. string.rep("=", #opener - 2) .. "]"
        local e = src:find(closer, i + #opener, true)
        local to = e and (e + #closer - 1) or n
        line = line + count_newlines(src, i, to)
        i = to + 1
      else
        local ws1, digits, ws2 = src:match("^%[(%s*)(%d+)(%s*)%]", i)
        if digits then
          local len = 2 + #ws1 + #digits + #ws2
          local to = i + len - 1
          local end_line = line + count_newlines(src, i, to)
          tokens[#tokens + 1] = {
            from = i, to = to, from_line = line, to_line = end_line,
            kind = "literal",
            repl = "[" .. ws1 .. inc_digits(digits) .. ws2 .. "]",
          }
          line = end_line
          i = to + 1
        else
          local pws1 = src:match("^%[(%s*)", i)
          local p_open = i + 1 + #pws1
          local matched = false
          if src:sub(p_open, p_open) == "(" then
            local open_line = line + count_newlines(src, i, p_open)
            local p_close, close_line, err = find_matching_paren(src, p_open, open_line, name)
            if err then return nil, err end
            if p_close then
              local pws2, close_br = src:match("^(%s*)(%]?)", p_close + 1)
              local inner = src:sub(p_open + 1, p_close - 1)
              if close_br == "]" and not inner:match("^%s*$") then
                local to = p_close + 1 + #pws2
                local end_line = close_line + count_newlines(src, p_close, to)
                local iws1, idigits, iws2 = inner:match("^(%s*)(%d+)(%s*)$")
                if idigits then
                  tokens[#tokens + 1] = {
                    from = i, to = to, from_line = line, to_line = end_line,
                    kind = "literal",
                    repl = "[" .. pws1 .. "(" .. iws1 .. inc_digits(idigits)
                      .. iws2 .. ")" .. pws2 .. "]",
                  }
                else
                  local shifted_inner, serr = shift_up_try(inner, name, open_line - 1)
                  if not shifted_inner then return nil, serr end
                  tokens[#tokens + 1] = {
                    from = i, to = to, from_line = line, to_line = end_line,
                    kind = "travel",
                    repl = "[" .. pws1 .. "(" .. shifted_inner .. ") + 1" .. pws2 .. "]",
                  }
                end
                line = end_line
                i = to + 1
                matched = true
              end
            end
          end
          if not matched then i = i + 1 end
        end
      end
    else
      i = i + 1
    end
  end
  -- contradiction check before dead-hold check: a hold (--@) and a
  -- travel mark ([(...)]) on the same line issue opposing frame decrees
  local litline = {}
  for _, t in ipairs(tokens) do
    for ln = t.from_line, t.to_line do
      if t.kind == "travel" and holds[ln] then
        return nil, name .. ": contradictory hold (--@) and travel mark ([(...)]) on line " .. ln
      elseif t.kind == "literal" then
        litline[ln] = true
      end
    end
  end
  for ln in pairs(holds) do
    if not litline[ln] then
      return nil, name .. ": hold marker (--@) on line " .. ln .. " names no bracket integer"
    end
  end
  local out, cur = {}, 1
  for _, t in ipairs(tokens) do
    local held = false
    for ln = t.from_line, t.to_line do
      if holds[ln] then held = true break end
    end
    if held then
      out[#out + 1] = src:sub(cur, t.to)
    else
      out[#out + 1] = src:sub(cur, t.from - 1)
      out[#out + 1] = t.repl
    end
    cur = t.to + 1
  end
  out[#out + 1] = src:sub(cur)
  return table.concat(out), nil
end

local function shift_up(src, name)
  local out, err = shift_up_try(src, name)
  if not out then die(err) end
  return out
end

local function write_shifted(src, name)
  ensure_scratch()
  local f = io.open(src, "r")
  if not f then die("cannot read " .. src) end
  local text = f:read("*a")
  f:close()
  local path = SCRATCH .. "/" .. name .. "." .. PID .. ".s1.lua"
  local g = assert(io.open(path, "w"))
  g:write(shift_up(text, name))
  g:close()
  return path, text
end

-- the Lua-arbiter copy. The dialect's sys_alloc_count()/sys_exec_count()
-- read runtime counters (crates/alm-rt's ALLOC_COUNT, the exec count)
-- that no real Lua has: a case naming one is pair-none today — the Luas
-- die `attempt to call a nil value` — and alm's stdout grades without
-- consensus. The copy the Luas run therefore defines the counters the
-- source names as no-ops, one local each before the program; alm lanes
-- never see it (a local would shadow the real builtin). A count that
-- reaches the output cannot agree — alm counts real allocations, the
-- Luas print 0 — and surfaces as a split, red: the shim buys arbitration
-- of the program, never agreement of counters. Same scratch laws as the
-- shifted file: pid-scoped, written only when a counter is named.
local function write_luaarb(text, name)
  local shims = {}
  if text:find("sys_alloc_count", 1, true) then
    shims[#shims + 1] = "local sys_alloc_count = function() return 0 end"
  end
  if text:find("sys_exec_count", 1, true) then
    shims[#shims + 1] = "local sys_exec_count = function() return 0 end"
  end
  if #shims == 0 then return nil end
  ensure_scratch()
  local path = SCRATCH .. "/" .. name .. "." .. PID .. ".lx.lua"
  local g = assert(io.open(path, "w"))
  g:write(table.concat(shims, "\n") .. "\n" .. text)
  g:close()
  return path
end

-- the arb copy is what the Luas run, so the shim derives from its bytes
-- (the materialization when the shift is on, the verbatim file when not)
local function luaarb_for(arb, src, shifton, name)
  local f = io.open(shifton and arb or src, "r")
  if not f then return arb end
  local text = f:read("*a")
  f:close()
  return write_luaarb(text, name) or arb
end

-- the rewriter guards itself before anything runs: a broken shift
-- must fail loud here, not as a mysterious matrix-wide red
do
  local cases = {
    -- T0 literal & hold baseline
    { "local r = a[0]\nprint(r[0])\n", "local r = a[1]\nprint(r[1])\n" },
    { 'print("a[0] and [9]")\n', 'print("a[0] and [9]")\n' },
    { "local s = 't[1] .. [2]'\nlocal x = a[0]\n",
      "local s = 't[1] .. [2]'\nlocal x = a[1]\n" },
    { "--[[ a[0] stays ]]\nlocal x = a[0]\n", "--[[ a[0] stays ]]\nlocal x = a[1]\n" },
    { "-- a[0] noted\nlocal x = a[0]\n", "-- a[0] noted\nlocal x = a[1]\n" },
    { "local s = [[x[0] kept]]\nlocal x = a[0]\n",
      "local s = [[x[0] kept]]\nlocal x = a[1]\n" },
    { "local r = a[0] --@\nlocal x = t[-1]\n", "local r = a[0] --@\nlocal x = t[-1]\n" },
    { "local t = { [0] = 5 }\n", "local t = { [1] = 5 }\n" },
    { "local x = a[i] + a[i + 1] + a[0x2]\n",
      "local x = a[i] + a[i + 1] + a[0x2]\n" },
    { "local x = a[ 3 ]\n", "local x = a[ 4 ]\n" },
    { "local x = t.x[0]\n", "local x = t.x[1]\n" },
    { "local x = a[99999999999999999999]\n", "local x = a[100000000000000000000]\n" },
    -- Card S1: per-suffix [(expr)] travel marker
    { "print(u[a][(b)])\n", "print(u[a][(b) + 1])\n" },
    { "local x = t[ (b) ]\n", "local x = t[ (b) + 1 ]\n" },
    { "local x = t[(a + b)]\n", "local x = t[(a + b) + 1]\n" },
    { "local x = t[(a or 0)]\n", "local x = t[(a or 0) + 1]\n" },
    { "local x = t[(a + b) * 2]\n", "local x = t[(a + b) * 2]\n" },
    { "local x = t[(a[0] + b) * 2]\n", "local x = t[(a[1] + b) * 2]\n" },
    { "local x = t[((a + b) * 2)]\n", "local x = t[((a + b) * 2) + 1]\n" },
    { "local x = t[(i)][(j)]\n", "local x = t[(i) + 1][(j) + 1]\n" },
    { "local x = t[(idx[0])]\n", "local x = t[(idx[1]) + 1]\n" },
    { "local x = t[(idx[(k)])]\n", "local x = t[(idx[(k) + 1]) + 1]\n" },
    { "local t = { [(k)] = 5 }\n", "local t = { [(k) + 1] = 5 }\n" },
    { "local x = t[(0)] + t[ ( 3 ) ]\n", "local x = t[(1)] + t[ ( 4 ) ]\n" },
    { "local x = t[(0)] --@\n", "local x = t[(0)] --@\n" },
    { 'local x = t[(f(")"))]\n', 'local x = t[(f(")")) + 1]\n' },
    { "local s = [[(b)]]\nlocal x = u[a][(b)]\n",
      "local s = [[(b)]]\nlocal x = u[a][(b) + 1]\n" },
  }
  for _, c in ipairs(cases) do
    local got = shift_up(c[1], "shift self-test")
    if got ~= c[2] then
      die("shift self-test failed:\n-- in --\n" .. c[1] .. "-- out --\n" .. got
        .. "-- want --\n" .. c[2])
    end
  end
  local bad = {
    { "print(u[a][(b)]) --@\n", "contradictory hold" },
    { "local x = a[0] + u[a][(b)] --@\n", "contradictory hold" },
    { "local x = u[a][b] --@\n", "names no bracket integer" },
    { 'local s = "unterminated\n', "unterminated string" },
  }
  for _, c in ipairs(bad) do
    local got, err = shift_up_try(c[1], "shift self-test")
    if got ~= nil or not (err and err:find(c[2], 1, true)) then
      die("shift negative self-test failed for:\n" .. c[1]
        .. "-- expected error matching: " .. c[2]
        .. "\n-- got: " .. tostring(err or got))
    end
  end
end

-- ---------------------------------------------------------------- catalog
-- The lawful splits. A split verdict is green only where the case's
-- .want pins the law's id (the lead's per-case grant, never a rig
-- blanket) AND the pinned id applies to that lane AND — for the
-- default-scoped split: — the excused lane's stdout matches the
-- default lane's; a split@<lane> pin is anchored instead by that
-- lane's own exe@<lane>: out pin (Card 22's Anchor Law). A catalogued
-- split cannot excuse a different wrong answer on a sibling lane. An
-- unpinned mismatch is split:?, red. `closes` names the surface
-- setting(s) whose presence in a lane closes the divergence (the law
-- applies to lanes lacking all of them); `opens` (Card 22) names the
-- setting(s) whose presence a lane requires for the law to apply at
-- all; an entry with neither applies everywhere. A pinned id that no
-- lane ever needs stays idle — that
-- is the point: the law is on record, the pardon is hand-granted.

local CATALOG = {
  { id = "base0-rows",
    law = "rows index from 0; real Lua indexes tables from 1",
    closes = "--index-base=1" },
  { id = "for-limit-exclusive",
    law = "the numeric for-limit excludes the limit; Lua runs it inclusive",
    closes = "--for-limit=inclusive" },
  { id = "len-reserve-base0",
    law = "under --len=reserve, # renders the reserve's stamp — the reserved "
      .. "span or the stored keys' high-water, whichever stands higher (both "
      .. "row bases; a base-1 fill whose first key lands below physical zero "
      .. "reserves the plain bound) — Lua's border runs the contiguous prefix",
    closes = "--len=run" },
  { id = "int-flt-cross-tag",
    law = "an Any cell's Int == Flt stays false — the dialect's strict "
      .. "numeric separation; the Luas cross the int/float line (NaN64 Ruling 2)",
  },
}

-- the catalog is indexed once at load: ids are unique and never "?"
-- (the .want's unnamed-split pin), closes tokens are pre-split, and a
-- `split:` pin naming an unknown id is a config error at load instead
-- of a pardon that can never apply
local CATALOG_BY_ID = {}
for _, e in ipairs(CATALOG) do
  if type(e.id) ~= "string" or e.id == "" or e.id == "?" or type(e.law) ~= "string" then
    die("catalog entry '" .. tostring(e.id) .. "' is malformed")
  end
  if CATALOG_BY_ID[e.id] then
    die("duplicate catalog id '" .. e.id .. "'")
  end
  -- Card 22: the `opens` family, symmetric with `closes`. A law may
  -- scope itself positively — applies only where the tokens are
  -- PRESENT (a closes-only law cannot exclude the post-flip default
  -- lane, whose surface set is empty — the ratified sheet's amendment
  -- 2). The zero-render-absent entry rode opens from the flip until
  -- Card 62 retired it; the polarity guard below exercises the
  -- machinery so it did not land untested.
  e.open_tokens, e.close_tokens = {}, {}
  for _, spec in ipairs({ { field = "opens", dst = e.open_tokens },
                          { field = "closes", dst = e.close_tokens } }) do
    if e[spec.field] then
      for tok in e[spec.field]:gmatch("%S+") do
        if not tok:match("^%-%-%S+=") then
          die("catalog entry '" .. e.id .. "': bad " .. spec.field
            .. " token '" .. tok .. "'")
        end
        spec.dst[#spec.dst + 1] = tok
      end
    end
  end
  CATALOG_BY_ID[e.id] = e
end

-- Every entry whose opening settings are all present and whose closing
-- settings are all absent from the lane's surface applies to it;
-- unconditional entries (neither field) apply everywhere.
local function catalog_applies(id, surface)
  local e = CATALOG_BY_ID[id]
  if not e then return false end
  for _, tok in ipairs(e.open_tokens) do
    if not surface[tok] then return false end
  end
  for _, tok in ipairs(e.close_tokens) do
    if surface[tok] then return false end
  end
  return true
end

-- load-time polarity guard: the matcher's two token families must
-- answer exactly as the comment above says. The synthetic probe entry
-- exercises the opens family beside the live catalog entries
-- and is removed before any case can name it.
do
  local e = { id = "@polarity-probe", open_tokens = { "--nil=zero" },
              close_tokens = { "--nil=minimal" } }
  CATALOG_BY_ID[e.id] = e
  assert(not catalog_applies("@polarity-probe", {}),
    "opens must require its tokens present")
  assert(catalog_applies("@polarity-probe", { ["--nil=zero"] = true }),
    "opens must apply where its tokens are present")
  assert(not catalog_applies("@polarity-probe",
    { ["--nil=zero"] = true, ["--nil=minimal"] = true }),
    "closes must close the law even where opens holds")
  CATALOG_BY_ID[e.id] = nil
  assert(catalog_applies("int-flt-cross-tag", {}),
    "int-flt-cross-tag is a dialect law — it applies on every surface")
  assert(catalog_applies("base0-rows", {}),
    "a closes law applies where its tokens are absent")
  assert(not catalog_applies("base0-rows", { ["--index-base=1"] = true }),
    "a closes law closes where its tokens are present")
end

-- ---------------------------------------------------------------- want

local PAT_MAGIC = "[%%%(%)%[%]%.%+%-%*%?%^%$]"
local function pat(s) return (s:gsub(PAT_MAGIC, "%%%0")) end

-- Card 40: the loader's twin of out_pin_pattern's encoding (below) —
-- the two-character token \n becomes a real newline, \\ one real
-- backslash, scanned left to right. The scan is unambiguous because
-- the encoding doubles every literal backslash first: a decoded \n is
-- always a join, a \\ always an escaped backslash. A pattern carrying
-- no backslash decodes to itself (every pin frozen before Card 40).
local function decode_out_pattern(p)
  if not p:find("\\", 1, true) then return p end
  local out, i, n = {}, 1, #p
  while i <= n do
    local c = p:sub(i, i)
    if c == "\\" and i < n then
      local nx = p:sub(i + 1, i + 1)
      if nx == "n" then
        out[#out + 1] = "\n"
        i = i + 2
      elseif nx == "\\" then
        out[#out + 1] = "\\"
        i = i + 2
      else
        out[#out + 1] = c
        i = i + 1
      end
    else
      out[#out + 1] = c
      i = i + 1
    end
  end
  return table.concat(out)
end

-- a pin's pattern must compile, and the check cannot depend on the
-- subject it will later traverse: whether a malformed pattern errors
-- is a property of the traversal (find("", "a[") is a clean nil;
-- find("abc", "a[") raises — both measured), so a byte-probe validated
-- only the shapes its traversal reached. Measured, the probe's reach
-- was narrower than designed: its byte run contains no "foo" (the
-- letters ride it only as the bare alphabet), so /foo[/ returned nil —
-- clean load — while /f[/ raised, and an anchored /^foo%1/ died at the
-- anchor before its break; both loaded silently and failed shapelessly
-- at grade time. The validator walks the pattern the way lstrlib
-- compiles it — charsets ([]a], [^]a], [%]], escapes), %bxy, %f[set],
-- capture balance and the 32-capture ceiling, backrefs only to
-- captures already closed, quantifiers — and a final pcall against the
-- empty subject catches whatever the walk does not model. Uncompilable
-- stays the empty-pattern law's sibling: config error, exit 2, at its
-- line, with the interpreter's own word for what is wrong.
local function scan_charset(p, i)
  local n = #p
  local j = i + 1
  if j <= n and p:sub(j, j) == "^" then j = j + 1 end
  while true do
    if j > n then return nil, "malformed pattern (missing ']')" end
    if p:sub(j, j) == "%" then
      j = j + 1
      if j > n then return nil, "malformed pattern (ends with '%')" end
      j = j + 1
    else
      j = j + 1
    end
    if j <= n and p:sub(j, j) == "]" then return j + 1 end
  end
end

local function validate_pattern(p)
  local n = #p
  local i = p:sub(1, 1) == "^" and 2 or 1
  local stack, closed, ncap = {}, {}, 0
  while i <= n do
    local c = p:sub(i, i)
    if c == "(" then
      ncap = ncap + 1
      if ncap > 32 then return nil, "too many captures" end
      if p:sub(i + 1, i + 1) == ")" then
        closed[ncap] = true
        i = i + 2
      else
        stack[#stack + 1] = ncap
        i = i + 1
      end
    elseif c == ")" then
      if #stack == 0 then return nil, "invalid pattern capture" end
      closed[stack[#stack]] = true
      stack[#stack] = nil
      i = i + 1
    elseif c == "$" and i == n then
      i = i + 1
    elseif c == "%" then
      if i == n then return nil, "malformed pattern (ends with '%')" end
      local e = p:sub(i + 1, i + 1)
      if e == "b" then
        if i + 3 > n then return nil, "malformed pattern (missing arguments to '%b')" end
        i = i + 4
      elseif e == "f" then
        if p:sub(i + 2, i + 2) ~= "[" then
          return nil, "missing '[' after '%f' in pattern"
        end
        local nxt, err = scan_charset(p, i + 2)
        if not nxt then return nil, err end
        i = nxt
      elseif e >= "0" and e <= "9" then
        local k = tonumber(e)
        if k == 0 or k > ncap or not closed[k] then
          return nil, "invalid capture index %" .. e
        end
        i = i + 2
      else
        i = i + 2
        local q = p:sub(i, i)
        if q == "*" or q == "+" or q == "-" or q == "?" then i = i + 1 end
      end
    elseif c == "[" then
      local nxt, err = scan_charset(p, i)
      if not nxt then return nil, err end
      i = nxt
      local q = p:sub(i, i)
      if q == "*" or q == "+" or q == "-" or q == "?" then i = i + 1 end
    else
      i = i + 1
      local q = p:sub(i, i)
      if q == "*" or q == "+" or q == "-" or q == "?" then i = i + 1 end
    end
  end
  if #stack > 0 then return nil, "unfinished capture" end
  local ok, err = pcall(string.find, "", p)
  if not ok then return nil, err end
  return true
end

-- the validator guards itself before anything depends on it
do
  local good = {
    "^abc$", "[]a]", "[^]a]", "[%]]", "(%a+)%1", "((%d+)%2)",
    "foo$bar", "%b()", "%f[%a_]", "%(foo%)", "a%%*", "()x",
  }
  for _, p in ipairs(good) do
    local ok, err = validate_pattern(p)
    if not ok then die("pattern validator self-test rejected valid /" .. p .. "/: " .. err) end
  end
  local bad = {
    "foo[", "^foo[", "(foo", "foo)", "foo%", "foo%b", "foo%ba",
    "foo%f", "foo%fa", "foo%0", "foo%1", "foo(%1)", "[]", "[^]", "[%]",
  }
  for _, p in ipairs(bad) do
    if validate_pattern(p) then die("pattern validator self-test accepted invalid /" .. p .. "/") end
  end
end

local function pin_pattern(name, ln, p)
  local ok, err = validate_pattern(p)
  if not ok then
    die(name .. ".want line " .. ln .. ": invalid pattern /" .. p .. "/ — " .. err)
  end
end

-- an interpreter's failure line is `<bin>: <path>:<line>: <the message>`;
-- the pin carries the message, never the path or the line number
local function fail_core(err)
  local line = first_line(err)
  return line:match("^%S+:%s*.-:%d+:%s*(.*)$") or line
end

local function load_want(name)
  local f = io.open(CASES .. "/" .. name .. ".want", "r")
  if not f then return nil end
  local w = { matrix = "full", alm_at = {}, exe_at = {}, split_at = {} }
  local seen = {}
  local ln = 0
  for line in f:lines() do
    ln = ln + 1
    local line = line:gsub("%s+$", "")
    if line ~= "" and not line:match("^#") then
      local key, rest = line:match("^(%S+)%:%s*(.+)$")
      local function bad() die(name .. ".want line " .. ln .. ": unknown directive: " .. line) end
      if not key then bad() end
      -- every directive is single-valued: a repeat is a config error at
      -- its second line, not a silent last-one-wins
      if seen[key] then die(name .. ".want line " .. ln .. ": duplicate " .. key .. " directive") end
      seen[key] = true
      -- criterion 6: the lane-qualified forms alm@<lane>: and
      -- exe@<lane>: pin a named lane's compile or run. The selector is
      -- the case's own lane label (validated against the lane list
      -- after load); the body parses exactly like the unqualified
      -- form. Greedy lexing hands the key through the last colon
      -- before the first space, so a preset label (compat:lua5.4)
      -- selects fine — the body just may not carry a colon itself
      -- (the lex quirk every directive shares).
      local lbase, lsel = key:match("^([%a]+)@(.+)$")
      if lbase == "alm" or lbase == "exe" or lbase == "split" then
        local tbl = lbase == "alm" and w.alm_at
          or lbase == "exe" and w.exe_at or w.split_at
        if lbase == "split" then
          -- Card 22: the per-lane split pin. The id must exist in the
          -- catalog (or be `?`, which grades red in judge like the
          -- unnamed `split: ?`); the selector is validated against the
          -- lane list after load, beside the alm@/exe@ selectors.
          if rest ~= "?" and not CATALOG_BY_ID[rest] then
            die(name .. ".want line " .. ln .. ": unknown split id '" .. rest .. "'")
          end
          tbl[lsel] = rest
        elseif lbase == "alm" then
          if rest == "accept" then
            tbl[lsel] = { kind = "accept" }
          else
            local p = rest:match("^refuse%s+/(.*)/$")
            if not p then bad() end
            if p == "" then die(name .. ".want line " .. ln
              .. ": empty refusal pattern — it would match anything") end
            pin_pattern(name, ln, p)
            tbl[lsel] = { kind = "refuse", pat = p }
          end
        else
          if rest == "agree" then
            tbl[lsel] = { kind = "agree" }
          elseif rest == "leak" then
            tbl[lsel] = { kind = "leak" }
          else
            local kind, p = rest:match("^(%a+)%s+/(.*)/$")
            if not kind or (kind ~= "out" and kind ~= "fatal") then bad() end
            if p == "" then die(name .. ".want line " .. ln
              .. ": empty exe pattern — it would match anything") end
            if kind == "out" then p = decode_out_pattern(p) end
            pin_pattern(name, ln, p)
            tbl[lsel] = { kind = kind, pat = p }
          end
        end
      elseif key == "matrix" then
        if seen.lanes then
          die(name .. ".want line " .. ln .. ": matrix: and lanes: are mutually exclusive")
        end
        if rest ~= "full" and rest ~= "minimal" and rest ~= "off" then bad() end
        w.matrix = rest
      elseif key == "lanes" then
        if seen.matrix then
          die(name .. ".want line " .. ln .. ": matrix: and lanes: are mutually exclusive")
        end
        w.lanes = lanes_combos(name, ln, rest)
      elseif key == "alm" then
        if rest == "accept" then w.alm = "accept"
        else
          local p = rest:match("^refuse%s+/(.*)/$")
          if not p then bad() end
          if p == "" then die(name .. ".want line " .. ln
            .. ": empty refusal pattern — it would match anything") end
          pin_pattern(name, ln, p)
          w.alm, w.alm_pat = "refuse", p
        end
      elseif key == "exe" then
        if rest == "agree" then w.exe = "agree"
        elseif rest == "leak" then w.exe = "leak"
        else
          local kind, p = rest:match("^(%a+)%s+/(.*)/$")
          if not kind or (kind ~= "out" and kind ~= "fatal") then bad() end
          if p == "" then die(name .. ".want line " .. ln
            .. ": empty exe pattern — it would match anything") end
          if kind == "out" then p = decode_out_pattern(p) end
          pin_pattern(name, ln, p)
          w.exe, w.exe_pat = kind, p
        end
      elseif key == "stdout" then
        -- Card 40: the default lane's stdout pinned regardless of the
        -- run's kind — the companion of exe: fatal (whose pin grades
        -- the stderr message, never the lines printed before it)
        local kind, p = rest:match("^(%a+)%s+/(.*)/$")
        if not kind or kind ~= "out" then bad() end
        if p == "" then die(name .. ".want line " .. ln
          .. ": empty stdout pattern — it would match anything") end
        p = decode_out_pattern(p)
        pin_pattern(name, ln, p)
        w.stdout = { kind = "out", pat = p }
      elseif key == "lib" then
        -- Card 41: the two-stage case shape. <file> is an
        -- underscore-prefixed sibling source — invisible to discovery
        -- by construction — compiled --lib into the lane's work
        -- directory before the case's own build. The optional flags
        -- are raw tokens: a --flag=value or a --compat=X preset.
        local file, flagspec = rest:match("^(%S+)%s*(.-)$")
        if not file then bad() end
        if file:sub(1, 1) ~= "_" then
          die(name .. ".want line " .. ln .. ": lib: '" .. file
            .. "' does not start with '_' — the sibling would be discovered as a case")
        end
        if file:sub(-4) ~= ".lua" then
          die(name .. ".want line " .. ln .. ": lib: '" .. file .. "' does not end .lua")
        end
        local lf = io.open(CASES .. "/" .. file, "r")
        if not lf then
          die(name .. ".want line " .. ln .. ": lib: '" .. file .. "' does not exist")
        end
        lf:close()
        local lflags = {}
        if flagspec ~= "" then
          for tok in flagspec:gmatch("%S+") do
            if not PRESET_IMPLIED[tok] and not tok:match("^%-%-([%w%-]+)=(.+)$") then
              die(name .. ".want line " .. ln .. ": bad lib: flag '" .. tok
                .. "' — expected --flag=value or a --compat=X preset")
            end
            lflags[#lflags + 1] = tok
          end
        end
        w.lib = { file = file, flags = lflags }
      elseif key == "liberr" then
        -- Card 41: the pre-build's stderr pinned. The boundary report
        -- ([alm host] boundary: …) prints on the --lib build and is
        -- the only surface that shows the arg table's esize; ASLR
        -- pointers live in the cell decode, so the pattern pins the
        -- stable header.
        local p = rest:match("^/(.*)/$")
        if not p then bad() end
        if p == "" then die(name .. ".want line " .. ln
          .. ": empty liberr pattern — it would match anything") end
        pin_pattern(name, ln, p)
        w.liberr = p
      elseif key == "lua54" or key == "luajit" then
        local slot = key == "lua54" and "l54" or "ljit"
        -- Card 42b rider (Patch A): `timeout` pins a known interpreter
        -- hang; the gate re-verifies it at the 1s cap.
        if rest == "runs" or rest == "timeout" then w[slot] = rest
        else
          local kind, p = rest:match("^(%a+)%s+/(.*)/$")
          if not kind or (kind ~= "out" and kind ~= "fails") then bad() end
          if p == "" then die(name .. ".want line " .. ln
            .. ": empty lua pattern — it would match anything") end
          if kind == "out" then p = decode_out_pattern(p) end
          pin_pattern(name, ln, p)
          w[slot], w[slot .. "_pat"] = kind, p
        end
      elseif key == "pair" then
        if rest ~= "agree" and rest ~= "split" then bad() end
        w.pair = rest
      elseif key == "split" then
        if rest ~= "?" and not CATALOG_BY_ID[rest] then
          die(name .. ".want line " .. ln .. ": unknown split id '" .. rest .. "'")
        end
        w.split_id = rest
      elseif key == "shift" then
        if rest ~= "on" and rest ~= "off" then bad() end
        w.shift = rest
      elseif key == "oracle" then
        if rest ~= "lua-fails" then bad() end
        w.oracle = rest
      elseif key == "stable" then
        if rest ~= "refuse" and rest ~= "agree" then bad() end
        w.stable = rest
      else
        bad()
      end
    end
  end
  f:close()
  -- Card 22: the split@ laws. `split:` and `split@default:` are the
  -- same pin on the same lane — both at once is a config error, not a
  -- silent last-one-wins. And the Anchor Law: a non-default
  -- split@<lane> pardon cannot be checked against the default lane's
  -- stdout (the sibling rule's guard is meaningless on an opt-in
  -- lane), so the excused output must be pinned outright —
  -- exe@<lane>: out /pat/ on the same lane grades it, and a split@
  -- without its anchor would excuse whatever the lane printed.
  if w.split_id and w.split_at["default"] then
    die(name .. ".want: duplicate default split (both split: and split@default:)")
  end
  if w.liberr and not w.lib then
    die(name .. ".want: liberr: names no lib: pre-build to grade")
  end
  for sel, sid in pairs(w.split_at) do
    if sel ~= "default" and sid ~= "?" then
      local ep = w.exe_at[sel]
      if not ep or ep.kind ~= "out" then
        die(name .. ".want: split@" .. sel .. ": " .. sid
          .. " requires exe@" .. sel .. ": out /pat/ to anchor the excused output")
      end
    end
  end
  return w
end

-- ---------------------------------------------------------------- observe

local function verdict_of(check, run, pair, surface, check_only, pinned, lane_pin, default_out)
  if check.kind == "ice" then return "ice" end
  -- a hung compile is its own verdict, before the refusal path can
  -- dress it as a message-less refusal
  if check.kind == "timeout" then return "timeout" end
  if check.kind == "refuse" then return "refuse" end
  if check_only then return "accept?" end
  if run.kind ~= "ran" then return run.kind end
  if pair.kind ~= "consensus" then return pair.kind end
  if run.out == pair.out then return pair.sole and "agree-one" or "agree" end
  -- Card 22: the per-lane split pin (split@<lane>) answers first. The
  -- Anchor Law pinned this lane's excused output at load (exe@<lane>:
  -- out /pat/), so the pardon needs no default_out comparison — the
  -- anchor's own grading is what holds the lane to its pin. A `?` id
  -- never pardons: it falls through to split:? below.
  if lane_pin and lane_pin ~= "?" and catalog_applies(lane_pin, surface) then
    return "split:" .. lane_pin
  end
  -- the pardon is hand-granted and narrow: the .want pins the law, the
  -- law applies to this lane, and the lane's stdout matches the
  -- default lane's — a catalogued split cannot excuse a different
  -- wrong answer on a sibling lane. Anything else is a finding.
  if pinned and default_out and run.out == default_out and catalog_applies(pinned, surface) then
    return "split:" .. pinned
  end
  return "split:?"
end

local function observe(name, src, arb, luaarb, lanes, check_only, pinned, pinned_at, libspec, want)
  ensure_scratch()
  -- the workdir is PID-scoped and wiped at the start of every observe;
  -- whether it survives the case is the caller's law (a red case keeps
  -- its artifacts for inspection, a clean one leaves no clutter)
  local workdir = SCRATCH .. "/" .. name .. "." .. PID
  os.execute("rm -rf " .. shq(workdir))
  -- `lanes` arrives prebuilt: combos(matrix) for the auto matrix, or the
  -- case's own lanes: list — observe never re-derives it

  -- the Luas always arbitrate the Lua-side copy (luaarb: the base-1
  -- materialization, plus the counter shim when the source names a
  -- dialect counter); every --index-base=1 alm lane runs the bare
  -- materialization (arb), the rest the verbatim file. One surviving
  -- interpreter arbitrates too (sole):
  -- weaker than a two-Lua consensus, never wasted. pair-none is
  -- distinguished: both failing the source (a case property, needs
  -- `oracle: lua-fails`) vs an interpreter missing (environment).
  local luasrc = luaarb or arb
  -- Card 42b rider (Patch A): a pinned interpreter timeout still
  -- verifies the hang, at a 1s cap instead of RIG_TIMEOUT.
  local tmo54 = (want and want.l54 == "timeout") and math.min(TMO, 1) or nil
  local tmojit = (want and want.ljit == "timeout") and math.min(TMO, 1) or nil
  local l54 = HAVE54 and interp(LUA54, luasrc, tmo54) or nil
  local ljit = HAVEJIT and interp(LUAJIT, luasrc, tmojit) or nil
  local pair
  if l54 and ljit then
    if l54.kind == "ran" and ljit.kind == "ran" then
      pair = (l54.out == ljit.out) and { kind = "consensus", out = l54.out }
        or { kind = "pair-split" }
    else
      local surv = (l54.kind == "ran" and l54) or (ljit.kind == "ran" and ljit)
      if surv then
        pair = { kind = "consensus", out = surv.out, sole = true }
      else
        pair = { kind = "pair-none", cause = "source" }
      end
    end
  else
    pair = { kind = "pair-none", cause = "missing" }
  end
  local details = {}
  for ci, combo in ipairs(lanes) do
    local surface = lane_surface(combo)
    local lsrc = surface["--index-base=1"] and arb or src
    local check = alm_check(lsrc, combo.flags, libspec)
    local run
    if check.kind == "accept" and not check_only then
      run = alm_run(lsrc, combo.flags, workdir .. "/" .. ci, libspec)
    end
    details[ci] = { combo = combo, surface = surface, check = check, run = run }
  end
  -- verdicts second pass: the sibling rule needs the default lane's
  -- stdout (details[1] is the default lane), and a per-lane split pin
  -- rides the lane's own label (Card 22)
  local dout = details[1].run and details[1].run.kind == "ran" and details[1].run.out
  for _, dt in ipairs(details) do
    local lane_pin = pinned_at and pinned_at[dt.combo.label] or nil
    dt.v = verdict_of(dt.check, dt.run, pair, dt.surface, check_only, pinned, lane_pin, dout)
  end
  return { l54 = l54, ljit = ljit, pair = pair, details = details }
end

-- ---------------------------------------------------------------- judge

-- Card 66: the lua pin's law as one comparison for two callers — the
-- gate's judge below, and the freeze's still-matches check (a
-- re-freeze must not preserve a pin the fresh observation contradicts).
-- Returns the discrepancy text (label-less; the judge prefixes its
-- label), nil when the pin holds.
local function lua_pin_discrepancy(kind, patv, res)
  if not res then return " is not installed — the pin cannot be verified" end
  if kind == "runs" and res.kind ~= "ran" then
    return ": runs — but it failed:\n" .. (res.err or "")
  elseif kind == "timeout" and res.kind ~= "timeout" then
    return ": timeout — observed " .. res.kind .. ":\n"
      .. (res.err ~= "" and res.err or res.out or "")
  elseif kind == "out" and res.kind ~= "ran" then
    return ": out /" .. patv .. "/ — but it failed:\n" .. (res.err or "")
  elseif kind == "out" then
    if not res.out:find(patv, 1, false) then
      return ": out /" .. patv .. "/ — stdout was:\n" .. res.out
    end
  elseif kind == "fails" and res.kind == "ran" then
    return ": fails /" .. patv .. "/ — but it ran clean, stdout:\n" .. res.out
  elseif kind == "fails" then
    if not (res.err or ""):find(patv, 1, false) then
      return ": fails /" .. patv .. "/ — stderr was:\n" .. (res.err or "")
    end
  end
  return nil
end

local function judge_lua_slot(want, slot, res, label, add)
  local kind, patv = want[slot], want[slot .. "_pat"]
  if not kind then return end
  local disc = lua_pin_discrepancy(kind, patv, res)
  if disc then add(label .. disc) end
end

local function judge(want, obs, check_only, add, note)
  local d = obs.details[1]

  -- an ICE is its own verdict, red wherever it appears (Card 1a): the
  -- pin checks below grade expectations, and a crashed compiler
  -- satisfies none of them meaningfully — the ice report is the story
  local iced
  for _, dt in ipairs(obs.details) do
    -- the verdict decides, not the phase: an abort during the --exe
    -- build is the compiler crashing too
    if dt.v == "ice" then
      iced = true
      local src_res = dt.check.kind == "ice" and dt.check or dt.run
      local phase = dt.check.kind == "ice" and "" or " during build"
      add("ICE" .. phase .. " on lane [" .. dt.combo.label .. "] (exit "
        .. (src_res.code or "?") .. "):\n" .. src_res.err)
    end
  end
  if iced then return end

  for _, dt in ipairs(obs.details) do
    if dt.check.kind == "timeout" then
      add("compile timeout on lane [" .. dt.combo.label .. "]:\n" .. (dt.check.err or ""))
    end
  end

  if want.alm == "accept" and d.check.kind ~= "accept" then
    add("alm: accept — the compile did not accept (" .. d.check.kind .. "):\n"
      .. (d.check.err or ""))
  elseif want.alm == "refuse" then
    if d.check.kind ~= "refuse" then
      add("alm: refuse /" .. want.alm_pat .. "/ — observed " .. d.check.kind)
    elseif not d.check.err:find(want.alm_pat, 1, false) then
      add("alm: refuse /" .. want.alm_pat .. "/ — message mismatch:\n" .. d.check.err)
    end
  end

  if want.stable == "refuse" then
    for _, dt in ipairs(obs.details) do
      if dt.check.kind ~= "refuse" then
        add("stable: refuse — lane [" .. dt.combo.label .. "] is " .. dt.check.kind)
      elseif want.alm_pat and not dt.check.err:find(want.alm_pat, 1, false) then
        add("stable: refuse — lane [" .. dt.combo.label .. "] message mismatch:\n" .. dt.check.err)
      end
    end
  end

  if check_only then
    if want.exe or want.pair or want.split_id or want.stable == "agree"
      or want.stdout or want.liberr
      or next(want.alm_at) or next(want.exe_at) or next(want.split_at) then
      note("check-only: exe/pair/split/agree/stdout/liberr/@-lane pins were not verified this run")
    end
    return
  end

  if want.exe then
    if want.exe == "agree" then
      if obs.pair.kind ~= "consensus" then
        add("exe: agree — the Luas cannot arbitrate (" .. obs.pair.kind .. ")")
      elseif not d.run or d.run.kind ~= "ran" then
        add("exe: agree — the exe did not run clean (" .. tostring(d.run and d.run.kind) .. ")")
      elseif d.run.out ~= obs.pair.out then
        add("exe: agree — the exe diverged:\n-- exe --\n" .. d.run.out
          .. "-- lua --\n" .. obs.pair.out)
      end
    else
      -- the fatal pin's pattern is matched, not just the kind: a
      -- DOUBLE FREE regressing into any other alm fatal must go red
      local okkind
      if want.exe == "fatal" then
        okkind = d.run and d.run.kind == "fatal"
          and d.run.err:find(want.exe_pat, 1, false) ~= nil
      elseif want.exe == "leak" then
        -- the kind is the pin: "the program leaks" is the honest
        -- verdict, and the count rides the failure report
        okkind = d.run and d.run.kind == "leak"
      else
        okkind = d.run and d.run.kind == "ran"
          and d.run.out:find(want.exe_pat, 1, false) ~= nil
      end
      if not okkind then
        add("exe: " .. want.exe .. " /" .. (want.exe_pat or "") .. "/ — observed: "
          .. tostring(d.run and d.run.kind) .. "\n"
          .. (d.run and (d.run.err ~= "" and d.run.err or d.run.out) or "(no run)"))
      end
    end
  end

  -- Card 40: the stdout pin grades the default lane's stdout whatever
  -- the run's kind — the companion of exe: fatal, whose message pin
  -- cannot grade the lines printed before the fatal
  if want.stdout then
    if not d.run then
      add("stdout: out /" .. want.stdout.pat .. "/ — the default lane did not run ("
        .. tostring(d.check.kind) .. ")")
    elseif not d.run.out:find(want.stdout.pat, 1, false) then
      add("stdout: out /" .. want.stdout.pat .. "/ — stdout was:\n" .. d.run.out)
    end
  end

  -- Card 41: the lib pre-build's stderr — the boundary report is the
  -- only surface that prints the arg table's esize, and it prints on
  -- the --lib build of the case's resident module
  if want.liberr then
    if not d.run or d.run.liberr == nil then
      add("liberr: /" .. want.liberr .. "/ — the default lane did not run its lib pre-build ("
        .. tostring(d.check.kind) .. ")")
    elseif not d.run.liberr:find(want.liberr, 1, false) then
      add("liberr: /" .. want.liberr .. "/ — the lib build's stderr was:\n" .. d.run.liberr)
    end
  end

  -- criterion 6: the per-lane pins. A named lane's compile (alm@) and
  -- run (exe@) are graded directly by their own pin — not by
  -- inheritance from the default lane's alm:/exe:. Everything else
  -- about the lane is unchanged: an ICE anywhere is still red, a leak
  -- still red, an unnamed split still red.
  for _, dt in ipairs(obs.details) do
    local ap = want.alm_at[dt.combo.label]
    if ap then
      if ap.kind == "accept" then
        if dt.check.kind ~= "accept" then
          add("alm@" .. dt.combo.label .. ": accept — the compile did not accept ("
            .. dt.check.kind .. "):\n" .. (dt.check.err or ""))
        end
      elseif dt.check.kind ~= "refuse" then
        add("alm@" .. dt.combo.label .. ": refuse /" .. ap.pat .. "/ — observed "
          .. dt.check.kind .. (dt.check.err and ":\n" .. dt.check.err or ""))
      elseif not dt.check.err:find(ap.pat, 1, false) then
        add("alm@" .. dt.combo.label .. ": refuse /" .. ap.pat .. "/ — message mismatch:\n"
          .. dt.check.err)
      end
    end
    local ep = want.exe_at[dt.combo.label]
    if ep then
      local label = "exe@" .. dt.combo.label .. ": " .. ep.kind
      if ep.kind == "agree" then
        if obs.pair.kind ~= "consensus" then
          add(label .. " — the Luas cannot arbitrate (" .. obs.pair.kind .. ")")
        elseif not dt.run or dt.run.kind ~= "ran" then
          add(label .. " — the exe did not run clean ("
            .. tostring(dt.run and dt.run.kind) .. ")")
        elseif dt.run.out ~= obs.pair.out then
          add(label .. " — the exe diverged:\n-- exe --\n" .. dt.run.out
            .. "-- lua --\n" .. obs.pair.out)
        end
      elseif ep.kind == "out" then
        if not dt.run or dt.run.kind ~= "ran" then
          add(label .. " /" .. ep.pat .. "/ — observed: "
            .. tostring(dt.run and dt.run.kind) .. "\n"
            .. (dt.run and (dt.run.err ~= "" and dt.run.err or dt.run.out) or "(no run)"))
        elseif not dt.run.out:find(ep.pat, 1, false) then
          add(label .. " /" .. ep.pat .. "/ — stdout was:\n" .. dt.run.out)
        end
      elseif ep.kind == "leak" then
        -- the kind is the pin (Card 40, beside exe: leak)
        if not dt.run or dt.run.kind ~= "leak" then
          add(label .. " — observed: " .. tostring(dt.run and dt.run.kind) .. "\n"
            .. (dt.run and (dt.run.err ~= "" and dt.run.err or dt.run.out) or "(no run)"))
        end
      else
        if not dt.run or dt.run.kind ~= "fatal" then
          add(label .. " /" .. ep.pat .. "/ — observed: "
            .. tostring(dt.run and dt.run.kind) .. "\n"
            .. (dt.run and (dt.run.err ~= "" and dt.run.err or dt.run.out) or "(no run)"))
        elseif not dt.run.err:find(ep.pat, 1, false) then
          add(label .. " /" .. ep.pat .. "/ — message mismatch:\n" .. dt.run.err)
        end
      end
    end
  end

  judge_lua_slot(want, "l54", obs.l54, "lua54", add)
  judge_lua_slot(want, "ljit", obs.ljit, "luajit", add)

  -- Card 42b rider (Patch A): an interpreter timeout or crash on an
  -- unpinned slot is a fact, never a silent sole-survivor consensus.
  -- A pinned slot is the judge's already (one report per slot), and
  -- `pair:` grades the pair-none spelling — this catches the
  -- one-survivor hole. No double-reporting: only unpinned slots.
  for _, s in ipairs({ { "lua54", "l54", obs.l54 }, { "luajit", "ljit", obs.ljit } }) do
    local res = s[3]
    if res and want[s[2]] == nil
      and (res.kind == "timeout" or res.kind == "crash") then
      add(s[1] .. ": unexpected " .. res.kind
        .. (res.kind == "timeout"
          and " — pin `" .. s[1] .. ": timeout` if this is a known interpreter hang"
          or ""))
    end
  end

  if want.pair then
    local have = obs.pair.kind == "consensus" and "agree"
      or obs.pair.kind == "pair-split" and "split" or nil
    if have ~= want.pair then
      add("pair: " .. want.pair .. " — observed " .. (have or obs.pair.kind))
    end
  end

  if obs.pair.kind == "pair-none" and obs.pair.cause == "source" and not want.oracle then
    local ran = false
    for _, dt in ipairs(obs.details) do
      if dt.run then ran = true break end
    end
    if ran then
      add("pair: both Luas fail this source and no `oracle: lua-fails` is declared"
        .. " — alm's stdout would grade unchecked; declare the reason or make the source portable")
    end
  end

  if want.split_id == "?" then
    add("split: ? — name the law in test.lua's catalog, then pin its id here")
  end
  for sel, sid in pairs(want.split_at) do
    if sid == "?" then
      add("split@" .. sel .. ": ? — name the law in test.lua's catalog, then pin its id here")
    end
  end

  if want.stable == "agree" then
    for _, dt in ipairs(obs.details) do
      -- Card 42b rider (Patch B): agree-one (a sole surviving
      -- interpreter) is still an agreement — the verdict is tallied
      -- apart, never a split.
      if dt.v ~= "agree" and dt.v ~= "agree-one" then
        add("stable: agree — lane [" .. dt.combo.label .. "] is " .. dt.v)
      end
    end
  end

  for _, dt in ipairs(obs.details) do
    local where = "lane [" .. dt.combo.label .. "]"
    if dt.v == "split:?" then
      local why = ""
      local lane_sid = want.split_at[dt.combo.label]
      if lane_sid and lane_sid ~= "?" then
        why = " (split@" .. dt.combo.label .. ": " .. lane_sid
          .. " is pinned but does not apply to this lane's surface)"
      elseif want.split_id and want.split_id ~= "?" then
        why = " (split: " .. want.split_id .. " is pinned but does not excuse this lane"
          .. " — the law is not applicable here, or the lane's stdout differs from the default lane's)"
      end
      add("unnamed split on " .. where .. why .. "\n-- exe --\n" .. ((dt.run and dt.run.out) or "")
        .. "-- lua --\n" .. (obs.pair.out or "(the Luas could not arbitrate)"))
    elseif dt.v == "fatal" then
      if want.exe_at[dt.combo.label] then
        -- the per-lane pin grades this lane's fatal (kind + pattern)
      elseif want.exe ~= "fatal" then
        add("unexpected fatal on " .. where .. ":\n" .. ((dt.run and dt.run.err) or ""))
      elseif not (dt.run and dt.run.err:find(want.exe_pat, 1, false)) then
        add("fatal pattern mismatch on " .. where .. ":\n" .. ((dt.run and dt.run.err) or ""))
      end
    elseif dt.v == "leak" then
      -- Card 40: exe: leak (the default lane's own pin) and
      -- exe@<lane>: leak grade their lane's leak above; an unpinned
      -- leak stays red, exactly like the fatal arm beside it
      if (want.exe == "leak" and dt.combo.label == "default")
        or want.exe_at[dt.combo.label] then
        -- its pin graded it
      else
        add("leak on " .. where .. ":\n" .. ((dt.run and dt.run.err) or ""))
      end
    elseif dt.v == "bfail" or dt.v == "efail" or dt.v == "crash"
        or (dt.v == "timeout" and dt.run and dt.run.kind == "timeout") then
      local extra = dt.v == "efail" and (" (exit " .. tostring(dt.run and dt.run.code) .. ")") or ""
      add(dt.v .. extra .. " on " .. where .. ":\n"
        .. (dt.run and (dt.run.err ~= "" and dt.run.err or dt.run.out) or ""))
    end
  end
end

-- ---------------------------------------------------------------- freeze

local function diag_core(err)
  local line = first_line(err)
  return line:match("Error:%s*(.*)$") or line
end

-- Card 40: the freeze mints the WHOLE stdout, not its first line — a
-- consistently wrong later line can no longer stay green. Every line
-- is pat()-escaped, every literal backslash doubled (so the \n join
-- token and the \\ escape decode unambiguously — decode_out_pattern
-- above), the lines joined with the token, the whole anchored ^…$.
-- The trailing newline is pinned when the program printed one. An
-- empty stdout pins ^$, which the load law accepts (^$ is not the
-- empty pattern; it matches only the empty string).
local function out_pin_pattern(s)
  if s == "" then return "^$" end
  local trailing = s:sub(-1) == "\n"
  local body = trailing and s:sub(1, -2) or s
  local parts = {}
  for line in (body .. "\n"):gmatch("(.-)\n") do
    parts[#parts + 1] = pat(line):gsub("\\", "\\\\")
  end
  return "^" .. table.concat(parts, "\\n") .. (trailing and "\\n" or "") .. "$"
end

-- the whole-stdout grammar guards itself before anything depends on
-- it: the minted shapes, the round-trip through the loader's decode,
-- and the anchoring law (a pin never matches past its subject's end)
do
  local shapes = {
    { "", "^$" },
    { "0", "^0$" },
    { "true\n", "^true\\n$" },
    { "a\nb\n", "^a\\nb\\n$" },
    { "a\\b\n", "^a\\\\b\\n$" },
    { "14\nnil\n6", "^14\\nnil\\n6$" },
  }
  for _, c in ipairs(shapes) do
    local got = out_pin_pattern(c[1])
    if got ~= c[2] then
      die("out_pin_pattern self-test failed for "
        .. string.format("%q", c[1]) .. ": minted /" .. got
        .. "/, wanted /" .. c[2] .. "/")
    end
  end
  for _, s in ipairs({ "", "0", "true\n", "a\nb\n", "a\\b\nc\n", "14\nnil\n6" }) do
    local dec = decode_out_pattern(out_pin_pattern(s))
    if not s:find(dec, 1, false) then
      die("whole-stdout pin self-test: /" .. dec .. "/ does not match its own subject")
    end
    if (s == "" and "extra\n" or s .. "extra\n"):find(dec, 1, false) then
      die("whole-stdout pin self-test: /" .. dec .. "/ matches past its subject's end")
    end
  end
  if decode_out_pattern("x\\ny") ~= "x\ny" or decode_out_pattern("a\\\\b") ~= "a\\b"
    or decode_out_pattern("plain") ~= "plain" then
    die("decode_out_pattern self-test failed")
  end
end

local function lua_pins(obs, w)
  local slots = { { "lua54", obs.l54 }, { "luajit", obs.ljit } }
  for _, s in ipairs(slots) do
    if s[2] then
      if s[2].kind == "ran" then
        -- Card 40: the whole stdout, like the exe pins — the Luas
        -- arbitrate each other here too, and a second line is a fact
        w[#w + 1] = s[1] .. ": out /" .. out_pin_pattern(s[2].out) .. "/"
      elseif s[2].kind == "timeout" then
        -- Card 42b rider (Patch A): a hung interpreter is pinnable —
        -- the freeze records the hang; the gate re-verifies it at the
        -- 1s cap
        w[#w + 1] = s[1] .. ": timeout"
      else
        local fc = fail_core(s[2].err or "")
        if fc ~= "" then
          w[#w + 1] = s[1] .. ": fails /" .. pat(fc) .. "/"
        end
      end
    end
  end
end

-- Card 40: a re-freeze preserves every line the freeze never derives —
-- comments, the @-pins, the directives, and the hand-written split:
-- pins — verbatim, and re-derives only the unqualified default-lane
-- pins (alm:, exe:, pair:), the freeze's own product, at their old
-- positions. A pin the derivation no longer produces (a run pin under
-- a now-refusing compile) drops with its subject; a first freeze
-- derives everything, exactly as before.
-- Card 66: the plain lua54:/luajit: pins join the by-name merge under
-- a still-matches check — the gate's own comparison
-- (lua_pin_discrepancy). A lua pin the fresh observation still
-- matches stays byte-identical; a contradicted one is replaced by the
-- minted line (or drops with its subject when the derivation mints
-- none), so a re-freeze cannot preserve a pin it just watched fail.
-- Without a fresh run (the interpreter is missing) the pin is
-- unverifiable, not contradicted — it stands.
local function freeze_text(src, want_path, want, no_shift)
  -- the shift setting rides the existing .want (a RIG_FORCE re-freeze
  -- of a dialect case must observe what the gate will run); --no-shift
  -- covers the first freeze of a not-yet-declared dialect probe
  local shifton = (not want or want.shift ~= "off") and not no_shift
  local arb = shifton and write_shifted(src, "__freeze") or src
  local luaarb = luaarb_for(arb, src, shifton, "__freeze")
  local obs = observe("__freeze", src, arb, luaarb, combos("off"), false, nil, nil,
    want and want.lib or nil, want)
  local d = obs.details[1]
  local w = {}
  -- record the mode observed: a re-freeze of a dialect case must not
  -- silently re-enable the shift (the minted pins describe the
  -- verbatim runs only when shift: off rides along)
  if not shifton then
    w[#w + 1] = "shift: off"
  end

  -- --freeze pins observations, never a crash (Card 1a): an aborting
  -- compile cannot be frozen, and a refusal whose stderr carries no
  -- message would mint an empty pattern, which matches anything
  if d.v == "ice" then
    local src_res = d.check.kind == "ice" and d.check or d.run
    die("freeze: the compiler ICEd (exit " .. (src_res.code or "?")
      .. ") — an aborting case cannot be frozen:\n" .. src_res.err)
  end
  if d.check.kind == "timeout" then
    die("freeze: the compiler timed out:\n" .. (d.check.err or ""))
  end
  if d.check.kind == "refuse" then
    local msg = diag_core(d.check.err)
    if msg == "" then
      die("freeze: the refusal carries no message — an empty refusal pattern would match anything")
    end
    w[#w + 1] = "alm: refuse /" .. pat(msg) .. "/"
  else
    w[#w + 1] = "alm: accept"
    -- the default lane already ran inside observe — pin that run,
    -- never a second one
    local run = d.run
    if run.kind == "fatal" then
      -- trim at the first 0x: ASLR pointers live there (DOUBLE FREE
      -- lines carry tcache/pointer tails); a stable fatal message
      -- has none — the pattern is matched by judge, so it must be
      -- a prefix of every lane's fatal line
      local msg = (first_line(run.err):gsub("%s+0x%x+.*$", ""))
      -- an empty trimmed message would mint exe: fatal // — a pin the
      -- load law rejects next gate; die instead of poisoning
      if msg == "" then die("freeze: fatal carries no message") end
      w[#w + 1] = "exe: fatal /" .. pat(msg) .. "/"
      if obs.pair.kind == "consensus" then
        w[#w + 1] = "pair: agree"
      end
    elseif run.kind == "leak" then
      -- Card 40: the leak verdict is pinable — the freeze records the
      -- honest verdict; the count lives in the report, not the pin
      w[#w + 1] = "exe: leak"
      if obs.pair.kind == "consensus" then
        w[#w + 1] = "pair: agree"
      end
    elseif run.kind == "ran" then
      if obs.pair.kind == "consensus" then
        if run.out == obs.pair.out then
          w[#w + 1] = "exe: agree"
        else
          -- the law that explains a split is the lead's call: name it
          -- in test.lua's catalog, then pin its id here by hand
          w[#w + 1] = "split: ?"
        end
        w[#w + 1] = "pair: agree"
      elseif obs.pair.kind == "pair-split" then
        w[#w + 1] = "pair: split"
        w[#w + 1] = "exe: out /" .. out_pin_pattern(run.out) .. "/"
      else
        w[#w + 1] = "exe: out /" .. out_pin_pattern(run.out) .. "/"
      end
    else
      die("freeze: the default lane did not run (" .. run.kind .. "):\n"
        .. (run.err ~= "" and run.err or run.out))
    end
    if obs.pair.kind == "pair-none" and obs.pair.cause == "source" then
      w[#w + 1] = "oracle: lua-fails"
    end
    lua_pins(obs, w)
  end

  -- Card 40: the preservation merge. The derived lines meet the
  -- existing file: alm:/exe:/pair: replace their old positions (or
  -- drop the old pins when the derivation no longer produces them),
  -- everything else in the file stands verbatim, and a derived line
  -- whose directive the old file already carries is suppressed in
  -- favour of the preserved original.
  local raw_lines = {}
  do
    local rf = io.open(want_path, "r")
    if rf then
      for line in rf:lines() do raw_lines[#raw_lines + 1] = (line:gsub("%s+$", "")) end
      rf:close()
    end
  end
  if #raw_lines > 0 then
    local function dname(line)
      -- the directive's word: alm:/exe:/pair:/… — an @-selector
      -- (alm@nil=zero:) stops the word at the @ and matches nothing
      return line:match("^([%a%d]+)%:")
    end
    local old_names = {}
    for _, line in ipairs(raw_lines) do
      local nm = dname(line)
      if nm then old_names[nm] = true end
    end
    local by_name = {}
    for _, line in ipairs(w) do
      local nm = dname(line)
      if nm == "alm" or nm == "exe" or nm == "pair"
        or nm == "lua54" or nm == "luajit" then by_name[nm] = line end
    end
    local out_lines, replaced = {}, {}
    for _, line in ipairs(raw_lines) do
      local nm = dname(line)
      if nm == "alm" or nm == "exe" or nm == "pair" then
        if by_name[nm] then
          out_lines[#out_lines + 1] = by_name[nm]
          replaced[nm] = true
        end
      elseif nm == "lua54" or nm == "luajit" then
        -- Card 66: a lua pin survives a re-freeze only when the fresh
        -- observation still matches it — the gate's own comparison
        -- (lua_pin_discrepancy). Matching stays byte-identical;
        -- contradicted is replaced by the minted line, or drops with
        -- its subject when the derivation mints none (the Card 40
        -- law). Without a fresh run (the interpreter is missing) the
        -- pin is unverifiable, not contradicted — it stands, and the
        -- gate stays its judge.
        local slot = nm == "lua54" and "l54" or "ljit"
        if want and want[slot]
          and not lua_pin_discrepancy(want[slot], want[slot .. "_pat"], obs[slot]) then
          out_lines[#out_lines + 1] = line
          replaced[nm] = true
        elseif by_name[nm] then
          out_lines[#out_lines + 1] = by_name[nm]
          replaced[nm] = true
        elseif not obs[slot] then
          out_lines[#out_lines + 1] = line
        end
      else
        out_lines[#out_lines + 1] = line
      end
    end
    for _, line in ipairs(w) do
      local nm = dname(line)
      if nm == "alm" or nm == "exe" or nm == "pair"
        or nm == "lua54" or nm == "luajit" then
        if not replaced[nm] then out_lines[#out_lines + 1] = line end
      elseif not (nm and old_names[nm]) then
        out_lines[#out_lines + 1] = line
      end
    end
    w = out_lines
  end

  -- a successful freeze leaves no scratch behind; a dying one leaves
  -- its artifacts for inspection
  if arb ~= src then os.remove(arb) end
  if luaarb ~= arb and luaarb ~= src then os.remove(luaarb) end
  os.execute("rm -rf " .. shq(SCRATCH .. "/__freeze." .. PID))
  return table.concat(w, "\n") .. "\n"
end

-- ---------------------------------------------------------------- report

local function tally_line(details)
  local order, counts = {}, {}
  for _, dt in ipairs(details) do
    if counts[dt.v] then counts[dt.v] = counts[dt.v] + 1
    else counts[dt.v] = 1 order[#order + 1] = dt.v end
  end
  local parts = {}
  for _, v in ipairs(order) do parts[#parts + 1] = v .. " " .. counts[v] end
  return table.concat(parts, " · ")
end

-- ---------------------------------------------------------------- main

local filter, check_only, freeze_name, list_only, compile_diff = nil, false, nil, false, false
local shift_show, no_shift = nil, false
for _, a in ipairs(arg) do
  if a == "--lanes=check" then check_only = true
  elseif a == "--list" then list_only = true
  elseif a == "--no-shift" then no_shift = true
  elseif a == "--shift" then shift_show = "NEXT"
  elseif a == "--freeze" then freeze_name = "NEXT"
  elseif a == "--compile-diff" then compile_diff = true
  elseif a:match("^%-%-") then die("unknown flag: " .. a)
  elseif shift_show == "NEXT" then shift_show = a filter = filter or a
  elseif freeze_name == "NEXT" then freeze_name = a filter = filter or a
  elseif filter then die("one filter only")
  else filter = a end
end
-- bare --freeze freezes every probe (skipping .want'd cases), bare
-- --shift prints every materialization; the modes never mix
local modes = (list_only and 1 or 0) + (shift_show and 1 or 0) + (freeze_name and 1 or 0)
  + (compile_diff and 1 or 0)
if modes > 1 then die("--list, --shift, --freeze, and --compile-diff are mutually exclusive") end
if compile_diff and check_only then
  die("--compile-diff grades full runs — it cannot ride --lanes=check")
end

local names = {}
do
  -- byte-order sort, independent of the environment's locale: the same
  -- corpus reads in the same order on every machine
  local f = io.popen("cd " .. shq(CASES)
    .. " && find . -maxdepth 1 -name '*.lua' 2>/dev/null | sed 's|^\\./||;s|\\.lua$||' | LC_ALL=C sort")
  if not f then die("cannot read " .. CASES) end
  for n in f:lines() do
    if n ~= "" and n:sub(1, 1) ~= "_" then names[#names + 1] = n end
  end
  f:close()
end
if #names == 0 then die("no cases in " .. CASES) end

if filter then
  local kept = {}
  for _, n in ipairs(names) do
    if n:find(filter, 1, true) then kept[#kept + 1] = n end
  end
  if #kept == 0 then die("no case matches '" .. filter .. "'") end
  names = kept
end

if list_only then
  for _, n in ipairs(names) do
    local w = load_want(n)
    print(string.format("%-28s %s", n, w
      and (w.lanes and ("want · lanes " .. (#w.lanes - 1) .. " listed +default")
        or ("want · matrix " .. w.matrix))
      or "probe (no .want)"))
  end
  os.exit(0)
end

if shift_show then
  for _, n in ipairs(names) do
    local src = CASES .. "/" .. n .. ".lua"
    local f = io.open(src, "r")
    if not f then die("cannot read " .. src) end
    print("=== " .. n .. " — base-1 materialization (what the Luas and the"
      .. " --index-base=1 lanes run)")
    io.write(shift_up(f:read("*a"), n))
    f:close()
  end
  os.exit(0)
end

HAVE54 = installed(LUA54)
HAVEJIT = installed(LUAJIT)

-- Card 1b, the channel law: the guard guards whatever the gate will
-- grade. A tree newer than the resolved binary, or newer than the
-- runtime that binary links, means the gate would grade a build that
-- is not this tree (README.md — a bare cargo build or check touches
-- neither the binary nor the runtime, and the gate runs the stale
-- ones green). Two faces, because the linking splits them: the binary
-- is crates/alm-driver's bin over the alm library and alm-abi, and it
-- never embeds the runtime — libalm_rt.a is linked by path at every
-- --exe, from the binary's own profile directory (ALM_TARGET_DIR is
-- compiled in per profile — measured: the debug driver bakes
-- target/debug, the release driver target/release), so a runtime-only
-- change rebuilds the .a without relinking the binary (measured:
-- cargo recompiled alm-rt and left the binary's mtime alone). The
-- binary's own sources are guarded against the resolved binary;
-- crates/alm-rt is guarded against that profile's libalm_rt.a —
-- libalm_async.so rides the same directory and the same build. The
-- guarded channel is the release one by default, or the profile
-- ALM_BIN names: a stale named build is the same violation, so the
-- §6 opt-out shrinks to what it always meant — a binary outside
-- target/ is foreign, and whoever names it owns its freshness.
-- (ALM_RUNTIME_DIR, the driver's own runtime override, is such a
-- naming too and stays the namer's.) --list skips the guard: it runs
-- nothing.
if PROFILE then
  local recipe = PROFILE == "release" and "cargo build --release --workspace"
    or PROFILE == "debug" and "cargo build --workspace"
    or "cargo build --profile " .. PROFILE .. " --workspace"
  local function newer_than(paths, expr)
    local f = io.popen("cd " .. shq(ROOT) .. " && find " .. paths .. " " .. expr
      .. " -print 2>/dev/null")
    local out = {}
    if f then
      for line in f:lines() do out[#out + 1] = line end
      f:close()
    end
    return out
  end
  local bin_stale = newer_than("src crates/alm-driver crates/alm-abi Cargo.toml Cargo.lock",
    "\\( -name '*.rs' -o -name 'Cargo.toml' -o -name 'Cargo.lock' \\) -newer " .. shq(ALM))
  local rtlib = ROOT .. "/target/" .. PROFILE .. "/libalm_rt.a"
  local rtf = io.open(rtlib, "r")
  if not rtf then
    die("no target/" .. PROFILE .. "/libalm_rt.a — run " .. recipe
      .. (NAMED and "" or ", or set ALM_BIN"))
  end
  rtf:close()
  local rt_stale = newer_than("crates/alm-rt", "-type f -newer " .. shq(rtlib))
  local function summarize(list)
    local head = {}
    for i = 1, math.min(3, #list) do head[i] = list[i] end
    return #list .. " file" .. (#list == 1 and "" or "s") .. " ("
      .. table.concat(head, ", ") .. (#list > 3 and ", …)" or ")")
  end
  local msgs = {}
  if #bin_stale > 0 then
    msgs[#msgs + 1] = "the tree is newer than " .. ALM .. " — " .. summarize(bin_stale)
  end
  if #rt_stale > 0 then
    msgs[#msgs + 1] = "crates/alm-rt is newer than target/" .. PROFILE .. "/libalm_rt.a — "
      .. summarize(rt_stale)
  end
  if #msgs > 0 then
    die(table.concat(msgs, "\n")
      .. "\nthe gate would grade a build that is not this tree — run: " .. recipe
      .. (NAMED and "" or " (or set ALM_BIN)"))
  end
end

-- ---------------------------------------------------------------- compile-diff
-- Card F6a hardening: the --compile-diff differential lane. Every
-- discovered case runs twice on the default surface — the sealed auto
-- lane and a `--compile=compiled` twin — and the twin must reproduce
-- the auto lane: same stdout bytes, same exit kind, leak == 0 on
-- both. A compiled refusal where auto accepts is lawful only through
-- COMPILE_DIFF_ALLOWED (case -> refusal pattern): an F6a residual or
-- Ruling with a name, pinned per case, never a silent pardon — and a
-- pardon the twin no longer needs is reported STALE so the list
-- shrinks as the walls lift. An ICE or a timeout on the twin is red
-- through every path: an aborting compiler satisfies no allowlist
-- (Card 1a). The lane is opt-in — a default run never enters this
-- block, the matrix machinery above is untouched, and every workdir
-- and capture file lives under target/compile_diff/, never target/rig.
--
-- COMPILE_DIFF_ALLOWED: case -> refusal pattern, populated by the
-- Step-1 triage/Batch-2 rulings. Every entry is an `alm: accept` (or
-- pinned-fatal) case whose compiled twin refuses cleanly through a
-- named wall: the F6b horizons (Ruling 4's inner-fn-literal ABI,
-- Ruling 6's env-borrowed returns) and the F7 horizon (the S3
-- compiled-frame ownership walls — cross-frame displacement, release,
-- park, mixed-exit, severed/call-initialized/shared captures, and the
-- per-inline-instance keep verdicts the compiled dispatch cannot
-- mint). Each pattern names its wall's own wording, never a
-- catch-all; a case the twin no longer refuses reports STALE so the
-- entry dies with the wall that justified it.
local COMPILE_DIFF_ALLOWED = {
    -- F6b Stage 2b · the Ruling 4 lift retired this section's blanket
    -- wall: inner fn literals are full compiled members now. Four
    -- entries went STALE (the twin passes outright — cap_do_flat,
    -- cap_do_nested, cap_do_shadow, closure_fill_reentry_while) and
    -- the rest re-point to the DEEPER walls the lift exposed, all F7
    -- territory (the per-inline-instance ownership verdicts a
    -- compiled frame cannot answer without interprocedural
    -- summaries).
    -- F7 · Ruling 3 (the post-body return guard): a compiled fn
    -- returns a CAPTURING closure — the callee's env housing would
    -- cross the frame.
    alias_base_upval_factory_multi_instance = "'make' returns a closure",
    temp_arg_factory_capture = "'make' returns a closure",
    temp_arg_fresh_factory_capture = "'make' returns a closure",
    -- F7 · W7 (the FrameBorrowProbe displacement wall): the Stage 2a
    -- keep lift took the frame-local faces. The two nested-return
    -- shapes now refuse at the DEEPER wall the lift exposed (Ruling 6:
    -- the nested fn returning its captured row); the escape shape
    -- descends past it to the compiled call grammar (a call through a
    -- captured closure value needs the F6b fat-closure machinery).
    alias_base_param_nested_return = "is an env%-borrowed table",
    nested_closure_row_return = "is an env%-borrowed table",
    pd_slot_box_escape = "'g' is not an expansion",
    -- F7 · W2 (the captured-table fresh-row store): the displaced
    -- row's owner lives in the caller's frame.
    nested_closure_row_return_upval = "stores a fresh row into the captured table",
    -- F7 · G' (the shared-capture wall): the binding's env mints in
    -- two compiled frames — the bind-time reach counts field-called
    -- inner closures via the marking collector's parent map.
    cap_rebind_closure_cell = "is shared by 2 compiled fns",
    expansion_shadow_nested_capture = "is shared by 2 compiled fns",
    -- F7 · the cross-frame release wall (the assign face): the
    -- released table's housing lives in the caller's frame.
    captured_param_set_nil = "releases 'p'",
    -- F7 · Ruling 6 — checker/impl_stmt.rs note_env_borrowed_table:
    -- a compiled fn cannot return (or alias-return) an env-borrowed
    -- table; the case's first line is the checker's secondary
    -- recovery diagnostic, the true law sits below it (the full-
    -- stderr match finds it).
    captured_owner_rebound = "is an env%-borrowed table",
    -- F7 · W1 (expand_compiled_call call-site wall): the callee stores
    -- rows through a table parameter whose argument is not a locally
    -- constructed table — the displaced rows are the caller's.
    alias_base_param_caller_borrower = "stores into its parameter",
    f1_arm_gated_repro = "stores into its parameter",
    f1_dangling_store_repro = "stores into its parameter",
    f1_id_arg_repro = "stores into its parameter",
    ffi_mixed_row_freed_fill = "stores into its parameter",
    ffi_mixed_row_freed_zero_iter = "stores into its parameter",
    fn_read_panic = "stores into its parameter",
    freed_header_has_read = "stores into its parameter",
    freed_header_len_read = "stores into its parameter",
    param_displace_cond_double_store = "stores into its parameter",
    param_displace_cond_dyn_key = "stores into its parameter",
    param_displace_cond_panic = "stores into its parameter",
    param_displace_cond_skip = "stores into its parameter",
    param_displace_double_store = "stores into its parameter",
    param_displace_panic = "stores into its parameter",
    -- F7 · W2 (FrameBorrowProbe): a fresh row stored into a
    -- caller-owned capture or its alias displaces the occupant the
    -- caller's frame owns.
    alias_base_upval_borrower_cell_any = "stores a fresh row into the captured table",
    alias_base_upval_exit_double_free = "stores a fresh row into the captured table",
    alias_base_upval_two_call = "stores a fresh row into the captured table",
    captured_store_through_borrower = "stores a fresh row into the captured table",
    closure_store_borrower_first = "stores a fresh row into the captured table",
    closure_store_double_call = "stores a fresh row into the captured table",
    closure_store_later_borrower = "stores a fresh row into the captured table",
    closure_store_shadow = "stores a fresh row into the captured table",
    dyn_key_displacement_upval_covered = "stores a fresh row into the captured table",
    dyn_key_displacement_upval_later = "stores a fresh row into the captured table",
    param_displace_cond_upval_late = "stores a fresh row into the captured table",
    param_rebind_borrowed_record = "stores a fresh row into the captured table",
    probe_second_store_leak = "stores a fresh row into the captured table",
    -- F7 · W2 (row-alias face): a fresh row stored through a row read
    -- of a frame table mutates the caller-housed row itself.
    alias_base_upval_descendant_arg_store = "stores through the borrowed row",
    -- F7 · W3 (FrameBorrowProbe): a compiled fn releases a table
    -- whose housing lives in the caller's frame.
    alias_base_upval_nested_rebind_nil_arm = "the table's housing lives in the caller's frame",
    alias_base_upval_nested_rebind_nil_do = "the table's housing lives in the caller's frame",
    alias_base_upval_nested_rebind_nil_while = "the table's housing lives in the caller's frame",
    nil_through_closure_borrower = "the table's housing lives in the caller's frame",
    nil_through_closure_owner = "the table's housing lives in the caller's frame",
    -- F7 · W6' (capture-channel walls): a compiled fn captures a
    -- call-initialized binding — the capture's cell borrows the
    -- call's return and the env-drain contract is per-creation.
    alias_base_upval_call_through_factory = "captures the call%-initialized binding",
    alias_base_upval_nonliteral_owner = "captures the call%-initialized binding",
    alias_base_upval_nonliteral_owner_nokeep = "captures the call%-initialized binding",
    cap_call_init_sever = "captures the call%-initialized binding",
    nil_through_closure_nokeep = "captures the call%-initialized binding",
    nil_through_closure_retread = "captures the call%-initialized binding",
    -- F7 · W6 (capture-channel walls): a compiled fn captures a
    -- severed binding — the sever's poison and the compiled env drain
    -- disagree across frames.
    -- F7 · G' (capture-channel walls): one binding captured by two or
    -- more compiled fns — each env mints its own box, and the box's
    -- death law is per-inline-instance.
    captured_two_closures = "is shared by %d+ compiled fns",
    ffi_captured_alias_fill = "is shared by %d+ compiled fns",
    -- F7 · W4 (FrameBorrowProbe): parking a frame table into a slot
    -- moves a row whose owner stays in the caller's frame (the p5c
    -- interproc move law's compiled face).
    p5c_noread_accept = "into a table slot",
    p5c_valid_transfer_accept = "into a table slot",
    -- F7 · W4 (record-field face): parking a frame table into a
    -- record field the compiled exit sweep cannot spare.
    e5_base_subtree_borrower = "into a record field",
    -- F7 · W5 (FrameBorrowProbe): a borrowed alias rebound on a
    -- conditional path — the scope-exit ownership diverges across the
    -- compiled frame. (alias_base_upval_mixed_exit_refuse rides no
    -- entry: its auto lane already refuses the shape — the negative
    -- law grades it PASS-negative.)
    -- F7 · W6 (capture-channel walls): a compiled fn captures a
    -- severed binding — the sever's poison and the compiled env drain
    -- disagree across frames.
    cap_rebind_root_two_readers = "captures the severed binding",
    -- F7 · W7 (FrameBorrowProbe, in-body): a store over a slot a
    -- local of the same frame still borrows — the keep verdict is
    -- per-inline-instance. The Stage 2a lift took the frame-local
    -- faces; these three return the kept row out of the frame, and
    -- the return-channel death transfer needs the ret summaries (2b).
    f1_swap_idiom_repro = "while a local of this frame still borrows",
    pd_cond_return_remap = "while a local of this frame still borrows",
    pd_return_remap = "while a local of this frame still borrows",
    -- F7 · W7' (root-stream tracker, refuse_compiled_call_result_store):
    -- the Stage 2a keep lift took every frame-local face of this wall;
    -- the plan binds each borrower by scope depth and the compiled
    -- body's store lowers with the keep. The wall's surviving faces
    -- (loops, shadowed borrowers) live in the W7 entries above.
    -- F7 · W7 (the FrameBorrowProbe displacement wall): the faces the
    -- Stage 2a keep lift does not take — a store inside a loop (the
    -- keep verdict is per-iteration), a borrower shadowed by an
    -- inner binding (the plan binds by scope depth and refuses), and
    -- an alias-fed return (the returned-name closure covers copies;
    -- the shape rides the unproven return-edge with the trio below).
    w7_loop_nested_borrow_store = "while a local of this frame still borrows the row it held",
    w7_shadowed_borrower_store = "while a local of this frame still borrows the row it held",
    w7_alias_return = "while a local of this frame still borrows",
    -- F7 · W7' (the root-stream tracker): the shadowed-borrower face
    -- the Stage 2a plan refuses for keeps — the wall's live W7' face.
    w7p_shadowed_borrower_store = "is stored over while a local of this frame",
    -- F7 · RC-2 backstop (lowerer resolve_keeps): a keep whose
    -- borrower lives in the caller's scopes — the cross-frame keep
    -- the compiled body cannot resolve.
    alias_base_upval_descendant_still_housed = "outside its frame",
    alias_base_upval_nested_return_alias = "outside its frame",
    alias_base_upval_rebound_local = "outside its frame",
    nil_through_closure_rebind = "outside its frame",
}

if compile_diff then
  -- the differential's own scratch: PID-scoped like the rig's, but a
  -- separate root — target/rig is another lane's territory and is
  -- never touched here
  local pf = io.popen("echo $PPID")
  local praw = pf and pf:read("*l") or ""
  if pf then pf:close() end
  local DPID = (praw:match("^%d+$")) or "0"
  local CDIFF = ROOT .. "/target/compile_diff"
  local FAILROOT = ROOT .. "/target/failures/compile_diff"
  os.execute("mkdir -p " .. shq(CDIFF))
  -- the receipt root is THIS run's story: wiped at the start, like
  -- run.lua's failure archive
  os.execute("rm -rf " .. shq(FAILROOT))
  os.execute("mkdir -p " .. shq(FAILROOT))

  -- the allowlist loads loudly or not at all: a key naming no
  -- discovered case could never apply (the alm@ precedent), an empty
  -- pattern would match anything, and a pattern that cannot compile
  -- dies at load (the validator's law, not a grade-time surprise)
  local allow_n = 0
  for name, pat in pairs(COMPILE_DIFF_ALLOWED) do
    allow_n = allow_n + 1
    local known = false
    for _, n in ipairs(names) do
      if n == name then known = true break end
    end
    if not known then
      die("compile-diff: COMPILE_DIFF_ALLOWED names no discovered case: " .. name)
    end
    if pat == "" then
      die("compile-diff: COMPILE_DIFF_ALLOWED[" .. name
        .. "]: empty pattern — it would match anything")
    end
    local ok, verr = validate_pattern(pat)
    if not ok then
      die("compile-diff: COMPILE_DIFF_ALLOWED[" .. name .. "]: invalid pattern /"
        .. pat .. "/ — " .. (verr or ""))
    end
  end

  -- the twin of exec with the capture root moved: same timeout, same
  -- decode law; the capture files land under CDIFF and are removed
  -- after the read
  local dseq = 0
  local function diff_exec(dir, cmd, tmo)
    dseq = dseq + 1
    local out = CDIFF .. "/cap." .. DPID .. "." .. dseq
    local errf = CDIFF .. "/err." .. DPID .. "." .. dseq
    local ok, kind, code = os.execute(string.format(
      "cd %s && timeout -k 1 %d %s >%s 2>%s", shq(dir), tmo or TMO, cmd, shq(out), shq(errf)))
    local rf, ef = io.open(out, "r"), io.open(errf, "r")
    local o = rf and rf:read("*a") or ""
    local e = ef and ef:read("*a") or ""
    if rf then rf:close() end
    if ef then ef:close() end
    os.remove(out)
    os.remove(errf)
    return { code = decode_exit(ok, kind, code), out = o, err = e }
  end

  -- the twins of alm_check/alm_run: same verdict law, same flag
  -- shapes, same Card-41 pre-build — the lib: pre-build rides the
  -- mode's own flags inside the mode's own workdir, so neither mode
  -- clobbers the other's .so
  local function lib_flags(libspec)
    local parts = {}
    for _, f in ipairs(libspec.flags or {}) do parts[#parts + 1] = shq(f) end
    return table.concat(parts, " ")
  end

  local function diff_check(src, flags, libspec)
    local cmd = alm_cmd(flags)
    if libspec then cmd = cmd .. " --exe" end
    local r = diff_exec(ROOT, cmd .. " " .. shq(src))
    if r.code == 0 then return { kind = "accept" } end
    if r.code == 124 then return { kind = "timeout", err = r.err, code = r.code } end
    if is_ice(r) then return { kind = "ice", err = r.err, code = r.code } end
    return { kind = "refuse", err = r.err }
  end

  local function diff_run(src, flags, dir, libspec)
    os.execute("mkdir -p " .. shq(dir))
    local liberr = nil
    if libspec then
      local out = libspec.file:gsub("%.lua$", ".so")
      local lb = diff_exec(dir, alm_cmd(flags) .. " " .. lib_flags(libspec)
        .. " -o " .. shq(out) .. " --lib " .. shq(CASES .. "/" .. libspec.file))
      if lb.code ~= 0 then
        if lb.code == 124 then return { kind = "timeout", err = lb.err, code = lb.code } end
        if is_ice(lb) then return { kind = "ice", err = lb.err, code = lb.code } end
        return { kind = "bfail", err = lb.err, code = lb.code }
      end
      liberr = lb.err
    end
    local rb = diff_exec(dir, alm_cmd(flags) .. " -o a --exe " .. shq(src))
    if rb.code ~= 0 then
      if rb.code == 124 then return { kind = "timeout", err = rb.err, code = rb.code } end
      if is_ice(rb) then return { kind = "ice", err = rb.err, code = rb.code } end
      return { kind = "bfail", err = rb.err, code = rb.code }
    end
    local rr = diff_exec(dir, shq("./a"))
    if rr.err:find("alm fatal:", 1, true)
      or rr.err:find("alm runtime error:", 1, true) then
      return { kind = "fatal", out = rr.out, err = rr.err, code = rr.code, liberr = liberr }
    end
    if rr.err:find("alm leak error", 1, true) then
      return { kind = "leak", out = rr.out, err = rr.err, code = rr.code, liberr = liberr }
    end
    if rr.code == 124 then return { kind = "timeout", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
    if rr.code >= 128 then return { kind = "crash", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
    if rr.code ~= 0 then return { kind = "efail", out = rr.out, err = rr.err, code = rr.code, liberr = liberr } end
    return { kind = "ran", out = rr.out, err = rr.err, liberr = liberr }
  end

  -- fatal messages carry ASLR pointers; the comparison pins the
  -- stable head, the freeze's own trim
  local function fatal_head(err)
    return (first_line(err):gsub("%s+0x%x+.*$", ""))
  end

  -- the allowlist matches the diagnostic the freeze would pin,
  -- across the FULL refusal stderr: a clean refusal may carry a
  -- secondary recovery diagnostic above the wall's own line (the
  -- checker's error-recovery types the failed call ?), and the law
  -- the receipt cites must be matchable wherever it sits. Each line
  -- is diag_core-normalized (the Error: prefix stripped) and the
  -- pattern is an unanchored find over the joined text.
  local function allow_refuses(name, err)
    local pat = COMPILE_DIFF_ALLOWED[name]
    if not pat then return false end
    local text = {}
    for line in (err .. "\n"):gmatch("(.-)\n") do
      if line ~= "" then text[#text + 1] = diag_core(line) end
    end
    return table.concat(text, "\n"):find(pat, 1, false) ~= nil
  end

  -- the law. Returns bucket, reason — a nil bucket is a pass.
  local function grade(name, achk, arun, cchk, crun)
    if achk.kind == "ice" then
      return "RED-ice", "auto lane ICEd (exit " .. (achk.code or "?")
        .. ") — the baseline is broken:\n" .. achk.err
    end
    if achk.kind == "timeout" then
      return "RED-timeout", "auto lane timed out — the baseline is broken:\n" .. (achk.err or "")
    end
    if achk.kind == "refuse" then
      -- the negative law: compiled must refuse cleanly too — the
      -- danger direction is the guard vanishing, never the message
      if cchk.kind == "refuse" then return nil end
      if cchk.kind == "accept" then
        return "RED-guard-gone", "auto refuses but the compiled twin ACCEPTS — the guard is gone"
      elseif cchk.kind == "ice" then
        return "RED-ice", "auto refuses; the compiled twin ICEd (exit "
          .. (cchk.code or "?") .. "):\n" .. cchk.err
      else
        return "RED-timeout", "auto refuses; the compiled twin timed out"
      end
    end
    -- auto accepted: its run decides the baseline kind
    if not arun then
      return "RED-auto", "auto accepted but produced no run — not a differential subject"
    end
    local akind = arun.kind
    if akind == "ran" then
      if cchk.kind == "refuse" then
        if allow_refuses(name, cchk.err) then return nil end
        return "RED-refuse", "compiled refuses where auto accepts (no allowlist entry): "
          .. diag_core(cchk.err)
      elseif cchk.kind == "ice" then
        return "RED-ice", "compiled ICEd where auto accepts (exit "
          .. (cchk.code or "?") .. "):\n" .. cchk.err
      elseif cchk.kind == "timeout" then
        return "RED-timeout", "compiled timed out where auto accepts"
      end
      local ckind = crun.kind
      if ckind == "ran" then
        if crun.out == arun.out then return nil end
        return "RED-stdout", "compiled stdout diverges where auto ran clean:\n-- auto --\n"
          .. arun.out .. "-- compiled --\n" .. crun.out
      elseif ckind == "fatal" then
        return "RED-fatal", "compiled dies a runtime fatal where auto ran clean:\n"
          .. first_line(crun.err)
      elseif ckind == "leak" then
        return "RED-leak", "compiled leaks where auto ran clean:\n" .. (crun.err or "")
      elseif ckind == "bfail" then
        return "RED-refuse", "compiled build refused where auto accepts: " .. diag_core(crun.err)
      elseif ckind == "timeout" then
        return "RED-timeout", "compiled run timed out where auto ran clean"
      else
        return "RED-stdout", "compiled run kind=" .. ckind .. " (exit " .. (crun.code or "?")
          .. ") where auto ran clean:\n" .. (crun.err ~= "" and crun.err or crun.out)
      end
    elseif akind == "fatal" then
      if cchk.kind == "refuse" then
        -- the S3 walls' lawful face: a compile-time refusal that
        -- PREVENTS the pinned death is the wall doing its job —
        -- lawful through the allowlist, red otherwise.
        if allow_refuses(name, cchk.err) then return nil end
        return "RED-fatal", "compiled refuses where auto runs a pinned fatal: "
          .. diag_core(cchk.err)
      elseif cchk.kind == "ice" then
        return "RED-ice", "compiled ICEs where auto runs a pinned fatal (exit "
          .. (cchk.code or "?") .. "):\n" .. cchk.err
      elseif cchk.kind == "timeout" then
        return "RED-timeout", "compiled times out where auto runs a pinned fatal"
      end
      if crun.kind == "fatal" then
        if fatal_head(crun.err) == fatal_head(arun.err) then return nil end
        return "RED-fatal", "compiled fatal message diverges:\n-- auto --\n" .. fatal_head(arun.err)
          .. "\n-- compiled --\n" .. fatal_head(crun.err)
      end
      return "RED-fatal", "compiled did not reproduce the pinned fatal (kind " .. crun.kind
        .. "):\n" .. (crun.err ~= "" and crun.err or crun.out)
    elseif akind == "leak" then
      if cchk.kind == "refuse" then
        -- the S3 walls' lawful face, as above: the refusal prevents
        -- the pinned leak.
        if allow_refuses(name, cchk.err) then return nil end
        return "RED-leak", "compiled refuses where auto runs a pinned leak: "
          .. diag_core(cchk.err)
      elseif cchk.kind == "ice" then
        return "RED-ice", "compiled ICEs where auto runs a pinned leak:\n" .. cchk.err
      elseif cchk.kind == "timeout" then
        return "RED-timeout", "compiled times out where auto runs a pinned leak"
      end
      if crun.kind == "leak" then return nil end
      return "RED-leak", "compiled did not reproduce the pinned leak (kind " .. crun.kind .. "):\n"
        .. (crun.err ~= "" and crun.err or crun.out)
    else
      return "RED-auto", "auto baseline is " .. akind .. " — not a differential subject"
    end
  end

  -- the receipt: reason.txt appended, both sides' streams whole —
  -- run.lua's archive law minus the IR (the differential is
  -- runtime-level; compiled IR differs from the locks by design)
  local function write_receipt(name, bucket, reason, acap, ccap)
    local dir = FAILROOT .. "/" .. name
    os.execute("mkdir -p " .. shq(dir))
    local f = io.open(dir .. "/reason.txt", "a")
    if f then
      f:write(string.format("== %s | %s | %s ==\n%s\n\n",
        os.date("%Y-%m-%d %H:%M:%S"), bucket, name, reason))
      f:close()
    end
    local streams = {
      { "auto.out.txt", acap.out }, { "auto.err.txt", acap.err },
      { "compiled.out.txt", ccap.out }, { "compiled.err.txt", ccap.err },
    }
    for _, s in ipairs(streams) do
      local g = io.open(dir .. "/" .. s[1], "w")
      if g then g:write(s[2] or "") g:close() end
    end
  end

  print(string.format(
    "alm compile-diff · %d cases · allowlist %d · twin = --compile=compiled on the default surface",
    #names, allow_n))

  local tallies, order = {}, {}
  local function tally(bucket)
    if not tallies[bucket] then tallies[bucket] = 0 order[#order + 1] = bucket end
    tallies[bucket] = tallies[bucket] + 1
  end
  local index_lines = {}
  local passes, allow_passes, neg_passes, reds, stales = 0, 0, 0, 0, 0

  for _, n in ipairs(names) do
    local want = load_want(n)
    local libspec = want and want.lib or nil
    local src = CASES .. "/" .. n .. ".lua"
    -- the per-case workroot: wiped at the start, kept only when the
    -- case goes red (the rig's own scratch law)
    local workroot = CDIFF .. "/" .. n .. "." .. DPID
    os.execute("rm -rf " .. shq(workroot))
    local awd, cwd = workroot .. "/auto", workroot .. "/compiled"

    local achk = diff_check(src, {}, libspec)
    local arun = nil
    if achk.kind == "accept" then arun = diff_run(src, {}, awd, libspec) end
    local cchk = diff_check(src, { "--compile=compiled" }, libspec)
    local crun = nil
    if cchk.kind == "accept" then crun = diff_run(src, { "--compile=compiled" }, cwd, libspec) end

    local bucket, reason = grade(n, achk, arun, cchk, crun)
    local acap = arun and { out = arun.out or "", err = arun.err or "" }
      or { out = "", err = achk.err or "" }
    local ccap = crun and { out = crun.out or "", err = crun.err or "" }
      or { out = "", err = cchk.err or "" }
    if bucket then
      tally(bucket)
      reds = reds + 1
      write_receipt(n, bucket, reason, acap, ccap)
      index_lines[#index_lines + 1] = string.format("RED  [%s] %s — %s",
        bucket, n, first_line(reason))
      print(string.format("  RED   %s — %s", n, first_line(reason)))
      -- a red case keeps its workdir for inspection, like the rig's
    else
      if COMPILE_DIFF_ALLOWED[n] and cchk.kind == "refuse" then
        -- a lawful pardon did its job
        tally("PASS-allowlisted")
        allow_passes = allow_passes + 1
        print(string.format("  PASS  %s (allowlisted refusal: %s)", n, diag_core(cchk.err)))
      elseif COMPILE_DIFF_ALLOWED[n] then
        tally("STALE")
        stales = stales + 1
        write_receipt(n, "STALE",
          "STALE — the allowlist entry is unneeded: the compiled twin passes outright",
          acap, ccap)
        index_lines[#index_lines + 1] = string.format(
          "STALE %s — allowlist entry unneeded: the twin passes outright", n)
        print(string.format("  STALE %s — allowlist entry unneeded", n))
      elseif cchk.kind == "refuse" then
        -- the negative law held: both lanes refuse — no pardon involved
        tally("PASS-negative")
        neg_passes = neg_passes + 1
        print(string.format("  PASS  %s (negative: both lanes refuse)", n))
      else
        tally("PASS")
        passes = passes + 1
        print(string.format("  PASS  %s", n))
      end
      os.execute("rm -rf " .. shq(workroot))
    end
  end

  table.sort(index_lines)
  do
    local idx = io.open(FAILROOT .. "/index.txt", "w")
    if idx then
      idx:write(string.format(
        "compile-diff · %d cases · pass %d (%d negative-law · %d allowlisted) · red %d · stale %d\n\n",
        #names, passes, neg_passes, allow_passes, reds, stales))
      for _, line in ipairs(index_lines) do idx:write(line .. "\n") end
      idx:close()
    end
  end

  local parts = {}
  for _, b in ipairs(order) do
    if b ~= "PASS" and b ~= "PASS-allowlisted" and b ~= "PASS-negative" and b ~= "STALE" then
      parts[#parts + 1] = b .. " " .. tallies[b]
    end
  end
  print(string.format(
    "compile-diff — %d pass (%d negative-law · %d allowlisted) · %d red · %d stale%s — receipts: %s",
    passes, neg_passes, allow_passes, reds, stales,
    #parts > 0 and (" — " .. table.concat(parts, " · ")) or "",
    FAILROOT .. "/index.txt"))
  os.exit(reds == 0 and 0 or 1)
end

if freeze_name then
  for _, n in ipairs(names) do
    local want_path = CASES .. "/" .. n .. ".want"
    local existing = io.open(want_path, "r")
    if existing and not os.getenv("RIG_FORCE") then
      existing:close()
      print("SKIP   " .. n .. " — .want exists (set RIG_FORCE=1 to overwrite)")
    else
      if existing then existing:close() end
      local text = freeze_text(CASES .. "/" .. n .. ".lua", want_path, load_want(n), no_shift)
      local f = assert(io.open(want_path, "w"))
      f:write(text)
      f:close()
      print("FROZE  " .. n)
      io.write(text)
    end
  end
  os.exit(0)
end

print(string.format("alm rig · %d cases · lua5.4 %s · luajit %s%s",
  #names,
  HAVE54 and "ready" or "MISSING",
  HAVEJIT and "ready" or "MISSING",
  check_only and " · check-only" or ""))

local fails, lanes_total, splits_named = 0, 0, 0
local unnamed_gated, unnamed_probe, probes = 0, 0, 0
for _, n in ipairs(names) do
  local want = load_want(n)
  local src = CASES .. "/" .. n .. ".lua"
  local shifton = not want or want.shift ~= "off"
  local arb = shifton and write_shifted(src, n) or src
  local luaarb = luaarb_for(arb, src, shifton, n)
  local pinned = want and want.split_id or nil
  local lanedef = want and (want.lanes or combos(want.matrix)) or combos("full")
  -- criterion 6: a per-lane pin must name a lane this case runs — a
  -- pin that names no lane can never apply, and a pardon that can
  -- never apply is a load error, not silence (the split-id precedent)
  if want then
    local labels = {}
    for _, c in ipairs(lanedef) do labels[c.label] = true end
    for base, tbl in pairs({ alm = want.alm_at, exe = want.exe_at,
                             split = want.split_at }) do
      for sel in pairs(tbl) do
        if not labels[sel] then
          local list = {}
          for _, c in ipairs(lanedef) do list[#list + 1] = c.label end
          die(n .. ".want: " .. base .. "@" .. sel
            .. " — no lane of this case carries that label (lanes: "
            .. table.concat(list, ", ") .. ")")
        end
      end
    end
  end
  local obs = observe(n, src, arb, luaarb, lanedef, check_only, pinned,
    want and want.split_at or nil, want and want.lib or nil, want)
  lanes_total = lanes_total + #obs.details

  local problems, notes = {}, {}
  local add = function(s) problems[#problems + 1] = s end
  local note = function(s) notes[#notes + 1] = s end
  local probe_ice = {}
  if want then
    judge(want, obs, check_only, add, note)
  else
    probes = probes + 1
    for _, dt in ipairs(obs.details) do
      if dt.v == "ice" then probe_ice[#probe_ice + 1] = dt end
    end
  end

  for _, dt in ipairs(obs.details) do
    if dt.v == "split:?" then
      if want then unnamed_gated = unnamed_gated + 1 else unnamed_probe = unnamed_probe + 1 end
    elseif dt.v:match("^split:") then
      splits_named = splits_named + 1
    end
  end

  print(string.format("  %-5s %-28s %d lanes · %s",
    want and (#problems > 0 and "FAIL" or "OK") or "PROBE",
    n, #obs.details, tally_line(obs.details)))

  if want and #problems > 0 then
    fails = fails + 1
    for pi, p in ipairs(problems) do
      if pi > 3 then print("        … " .. (#problems - 3) .. " more") break end
      print("        " .. (p:gsub("\n", "\n        ")))
    end
  elseif not want then
    if #probe_ice > 0 then
      fails = fails + 1 -- an aborting case cannot be green, even as a probe (Card 1a)
      local dt = probe_ice[1]
      local src_res = dt.check.kind == "ice" and dt.check or dt.run
      print("        ICE on " .. #probe_ice .. " of " .. #obs.details .. " lanes (exit "
        .. (src_res.code or "?") .. "):")
      print("        " .. (src_res.err:gsub("\n", "\n        ")))
    else
      print("        ↑ freeze with: lua test.lua --freeze " .. n)
    end
  end
  for _, note in ipairs(notes) do
    print("        · " .. note)
  end

  -- the scratch law: a red case keeps its workdir and its base-1
  -- materialization on disk for inspection (target/rig/<case>.<pid>/);
  -- a clean case leaves no clutter. A probe keeps its artifacts too —
  -- an unnamed split is a finding worth inspecting — unless it ran
  -- clean of ICEs.
  if (want and #problems == 0) or (not want and #probe_ice == 0) then
    if arb ~= src then os.remove(arb) end
    if luaarb ~= arb and luaarb ~= src then os.remove(luaarb) end
    os.execute("rm -rf " .. shq(SCRATCH .. "/" .. n .. "." .. PID))
  end
end

local verdict = fails == 0 and unnamed_gated == 0
print(string.format(
  "%s — %d cases · %d lanes · %d catalogued splits · %d unnamed (%d in probes) · %d probes",
  verdict and "ALL GREEN" or "RED",
  #names, lanes_total, splits_named, unnamed_gated + unnamed_probe, unnamed_probe, probes))
os.exit(verdict and 0 or 1)
