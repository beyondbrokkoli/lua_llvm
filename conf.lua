BIN = "target/release/alm"

OUT = "target/run_out.txt"
ERR = "target/run_err.txt"
BERR = "target/build_err.txt"

CASES_DIR = "cases"
LOCK_DIR = "lock"
DIFF_DIR = "diff"
FAIL_DIR = "target/failures"

os.execute("mkdir -p target")

function read_file(path)
    local f = io.open(path, "r")
    if not f then return "" end
    local content = f:read("*a")
    f:close()
    return content
end

function copy_file(src, dst)
    local i = io.open(src, "rb")
    if not i then return false end
    local data = i:read("*a")
    i:close()
    local o = io.open(dst, "wb")
    if not o then return false end
    o:write(data)
    o:close()
    return true
end

function clean_artifacts()
    os.remove("libalm_out.ll")
    os.remove("libalm_out.so")
    os.remove("alm_out.ll")
    os.remove("alm_out")
    os.remove(OUT)
    os.remove(ERR)
end

-- Git provenance for both entry points: HEAD's short hash and whether
-- the working tree is unclean by standard `git status --porcelain` —
-- untracked files count (F10: .origin stamps HEAD but mints the
-- working tree, so a dirty mint must say so). Outside a repo, or with
-- git missing, this is head = nil, dirty = false; callers degrade to
-- "?" stamps and no self-check claim.
function git_head_and_dirty()
    local p = io.popen("git rev-parse --short HEAD 2>/dev/null")
    local head = p:read("*l")
    p:close()
    p = io.popen("git status --porcelain 2>/dev/null")
    local line = p:read("*l")
    p:close()
    return head, line ~= nil
end

-- Execute a shell command and return (ok, timed_out, exit_code)
function exec_cmd(cmd)
    local ok, how, code = os.execute(cmd)
    if type(ok) == "number" then
        -- Lua 5.1 compatibility: os.execute returns raw waitpid status
        local status = (ok >= 256) and math.floor(ok / 256) or ok
        return status == 0, status == 124, status
    end
    local timed_out = (how == "exit" and code == 124)
    return ok == true, timed_out, code or -1
end

function split_lines(s)
    local t = {}
    if s == "" then return t end
    s = s:gsub("\r\n", "\n"):gsub("\r", "\n")
    if s:sub(-1) == "\n" then
        s = s:sub(1, -2)
    end
    for line in (s .. "\n"):gmatch("(.-)\n") do
        table.insert(t, line)
    end
    return t
end

-- Pin grammar and classification rules: run.lua's usage text is the
-- documentation of record (there is no README). Unknown EXPECT_*
-- prefixes AND unknown ALLCAPS-colon metadata keys are recorded in
-- pins.unknown so the runner can surface typos instead of silently
-- dropping pins (before the tripwire, `-- XFIAL:` loaded as prose).
-- EXPECT_LUA54 pins the Lua-compat surface (`--compat=lua5.4`) line
-- for line, the way EXPECT pins the default surface. The battery
-- never gates on it: tests/lua_judge.rs does, on the catalogued
-- divergences it seeds (H9 — a default-surface divergence from Lua is
-- a catalogued law, never a defect). It is a pin line like any other,
-- so the "(-- EXPECT…)" of the XFAIL rule below covers it. The EXPECT
-- family alone admits digits in its tail (the 54 names a runtime);
-- every other key stays caps and underscore.
-- XFAIL is a status pin, not an expectation: its reason names the law
-- the case is waiting for; run.lua routes the case's gate failures
-- into an expected-failure envelope while the pin stands. The reason
-- may run over several comment lines: the marker's text plus each
-- immediately following comment line that carries no pin keyword,
-- joined by one space — it ends at a blank line, a code line, or any
-- pin line (-- EXPECT…, -- FLAGS:, -- ARGS:, -- XFAIL:).
function parse_pins(content)
    local pins = {
        expect = {},
        expect_lua54 = {},
        build_fail = {},
        panic = {},
        unknown = {},
        dup_meta = {}
    }
    local absorb = false
    for _, line in ipairs(split_lines(content)) do
        local prefix, rest = line:match("^%s*%-%-%s*(EXPECT[_A-Z0-9]*):%s?(.*)$")
        local key
        if not prefix then
            key, rest = line:match("^%s*%-%-%s*([A-Z][A-Z_]*):%s*(.*)$")
        end
        if prefix or key then
            absorb = false
            if prefix then
                if prefix == "EXPECT" then
                    table.insert(pins.expect, rest)
                elseif prefix == "EXPECT_LUA54" then
                    table.insert(pins.expect_lua54, rest)
                elseif prefix == "EXPECT_BUILD_FAIL" then
                    table.insert(pins.build_fail, rest)
                elseif prefix == "EXPECT_PANIC" then
                    table.insert(pins.panic, rest)
                else
                    table.insert(pins.unknown, prefix)
                end
            elseif key == "ARGS" then
                if rest == "" then
                    table.insert(pins.unknown, "ARGS (no value)")
                else
                    if pins.args then table.insert(pins.dup_meta, "ARGS") end
                    pins.args = rest
                end
            elseif key == "FLAGS" then
                if rest == "" then
                    table.insert(pins.unknown, "FLAGS (no value)")
                else
                    if pins.flags then table.insert(pins.dup_meta, "FLAGS") end
                    pins.flags = rest
                end
            elseif key == "XFAIL" then
                if rest == "" then
                    table.insert(pins.unknown, "XFAIL (no reason)")
                else
                    if pins.xfail then table.insert(pins.dup_meta, "XFAIL") end
                    pins.xfail = rest
                    absorb = true
                end
            else
                table.insert(pins.unknown, key)
            end
        elseif absorb then
            local trimmed = line:match("^%s*(.-)%s*$")
            if trimmed == "" then
                absorb = false
            else
                local body = trimmed:match("^%-%-%s*(.-)%s*$")
                if body then
                    if body ~= "" then
                        pins.xfail = pins.xfail .. " " .. body
                    end
                else
                    absorb = false
                end
            end
        end
    end
    return pins
end

function scan_corpus()
    local corpus = {
        positive = {},
        negative = {},
        panic = {},
        bad = {},
        odd = {},
        pins = {}
    }
    local p = io.popen("ls '" .. CASES_DIR .. "' 2>/dev/null")
    for name in p:lines() do
        if name:sub(-4) == ".lua" then
            local pins = parse_pins(read_file(CASES_DIR .. "/" .. name))
            corpus.pins[name] = pins
            local is_neg, is_pan = #pins.build_fail > 0, #pins.panic > 0
            local why
            if is_neg and is_pan then
                why = "carries both EXPECT_BUILD_FAIL and EXPECT_PANIC pins"
            elseif is_neg and #pins.expect > 0 then
                why = "negative (EXPECT_BUILD_FAIL) but also carries EXPECT pins"
            elseif #pins.dup_meta > 0 then
                why = "duplicate metadata pin(s): " .. table.concat(pins.dup_meta, ", ")
            end
            if why then
                table.insert(corpus.bad, { name, why })
            elseif is_neg then
                table.insert(corpus.negative, name)
            elseif is_pan then
                table.insert(corpus.panic, name)
            else
                table.insert(corpus.positive, name)
            end
            if #pins.unknown > 0 then
                table.insert(corpus.odd, { name, table.concat(pins.unknown, ", ") })
            end
        end
    end
    p:close()
    return corpus
end

function run_case(src, args, with_backtrace, flags)
    clean_artifacts()
    local bt = with_backtrace and "RUST_BACKTRACE=1 " or ""
    local argstr = args and (" " .. args) or ""
    local flagstr = flags and (flags .. " ") or ""
    local cmd = string.format(
        "%stimeout 120 %s -o libalm_out.so %s'%s'%s > %s 2> %s",
        bt, BIN, flagstr, src, argstr, OUT, ERR)
    return exec_cmd(cmd)
end

function compile_succeeded()
    return read_file(OUT):find("Success! Shared library written", 1, true) ~= nil
end

function compile_succeeded_exe()
    return read_file(OUT):find("Success! executable written", 1, true) ~= nil
end

function run_case_exe(src, flags)
    clean_artifacts()
    local clean_flags = flags and flags:gsub("%-%-exe%s*", "") or ""
    local flagstr = (clean_flags ~= "") and (clean_flags .. " ") or ""
    local cmd = string.format(
        "timeout 120 %s -o alm_out %s--exe '%s' > %s 2> %s",
        BIN, flagstr, src, OUT, ERR)
    return exec_cmd(cmd)
end

function run_exe_with(argstr, with_backtrace)
    os.remove(OUT)
    os.remove(ERR)
    local bt = with_backtrace and "RUST_BACKTRACE=1 " or ""
    local cmd = string.format(
        "%stimeout 120 ./alm_out%s > %s 2> %s",
        bt, argstr or "", OUT, ERR)
    return exec_cmd(cmd)
end

function compiler_panicked()
    local s = read_file(ERR)
    return s:find("panicked at", 1, true) ~= nil
        or s:find("thread 'main' panicked", 1, true) ~= nil
end

-- The leak oracle: the runtime's atexit notice — a pure, trace-free
-- leak check fired by async/alm_tenant.c's exit_report on every
-- registered exec, with rt.rs's LOCAL_LEAK_HOOK as the fallback when
-- registration failed. The notice prints one plain stderr line naming
-- the leaked allocation count, and the battery twins whole stdout — so
-- the runner gates positive runs on it explicitly. The lib lane runs
-- inside the compiler process (module libalm_out.so), the exe lane in
-- its own process (module alm_out), and a require-spliced module is
-- amalgamated into the requirer's chunk (one module, one census).
-- Panic lanes never gate on this: a death mid-flight may legitimately
-- leave its tables, and alm_fatal's abort skips atexit outright.
function leak_notice()
    local lines = {}
    for _, line in ipairs(split_lines(read_file(ERR))) do
        if line:find("alm leak error:", 1, true) then
            table.insert(lines, line)
        end
    end
    if #lines == 0 then return nil end
    return table.concat(lines, "; ")
end

-- Strip the compiler's own success banner from stdout so only the script's
-- stdout lines remain (error reports go to stderr and never touch EXPECT pins).
function script_stdout()
    local lines = {}
    for _, line in ipairs(split_lines(read_file(OUT))) do
        if not line:find("Success! Shared library written", 1, true)
            and not line:find("Success! executable written", 1, true) then
            table.insert(lines, line)
        end
    end
    return table.concat(lines, "\n")
end

function first_error(path, timed_out)
    if timed_out then
        return "TIMEOUT (exceeded 120s limit)"
    end
    local s = read_file(path)
    local msg = s:match("panicked at.-\n%s*([^\n]+)")
    if not msg then
        for _, line in ipairs(split_lines(s)) do
            if line:find("Error", 1, true) then
                msg = line
                break
            end
        end
    end
    return msg
        or s:match("([^\r\n]+)")
        or "(no error output)"
end

-- The lock oracle normalizes machine-variable noise out of the
-- compared IR, in two laws applied to BOTH sides of every comparison
-- (the freshly captured IR here, the lock on disk at diff time in
-- run.lua, and both stores in reset.lua's relock receipt):
--   1. every `!DIFile`'s `directory: "..."` becomes `<CASES_DIR>`: the
--      compiler truthfully embeds the source's absolute directory
--      (backend.rs DebugMeta), which would make every lock
--      machine-absolute and every differently-named checkout read as
--      100% drift. Absolute-path locks from before the normalization
--      keep passing, and reset.lua writes portable ones. The filename
--      stays: it names the case and does not vary.
--   2. on `!N = !DI...` metadata definition lines only (never on
--      instruction lines — their `!dbg !N` ids and `column:` must
--      stay), the source positions `line: <digits>` and
--      `scopeLine: <digits>` become `<LINE>`: they shift whenever a
--      comment or pin header in the case is edited, without touching
--      semantics.
-- Everything else is byte-identical.
function normalize_ir(code)
    code = code:gsub('(!DIFile%([^\n]-directory: ")([^"]*)(")', "%1<CASES_DIR>%3")
    return (code:gsub("[^\n]+", function(line)
        if line:match("^%s*!%d+ = !DI") or line:match("^%s*!%d+ = distinct !DI") then
            line = line:gsub("(%f[%w]line:) %d+", "%1 <LINE>")
            line = line:gsub("(%f[%w]scopeLine:) %d+", "%1 <LINE>")
        end
        return line
    end))
end

function captured_ir()
    local code = read_file("libalm_out.ll")
    if code ~= "" then return normalize_ir(code) end
    return nil
end

-- ffi.load stays --exe-only (the M4 gate: a .so may ride the callee
-- seam, but never loads), so cases that load compile the standalone
-- lane: their IR lands in alm_out.ll, and the battery drives them
-- through the exe path. Callee-seam-only positives (cdef/new/sizeof,
-- no load) ride the lib lane like everything else.
function flags_exe(flags)
    return flags ~= nil and flags:find("--exe", 1, true) ~= nil
end

function captured_ir_exe()
    local code = read_file("alm_out.ll")
    if code ~= "" then return normalize_ir(code) end
    return nil
end

-- The failure archive: every gate failure lands here with the full,
-- untruncated evidence, so the console can stay at one line per
-- failure (the diff dump it replaces was never persisted at all).
-- Layout: target/failures/<stem>.<section>/ — reason.txt is appended
-- (a case may fire several gates in one lane), out.txt / err.txt copy
-- the run's own streams before the next case overwrites them, ir.ll
-- is the captured normalized IR when the case compiled, and extras
-- holds caller-provided blobs (lock-diff.txt, want.txt, ...). The
-- FAIL_DIR root is wiped at run start like diff/, so an archive
-- always describes THIS run. OUT/ERR are only meaningful while a
-- case is current — the runner archives reason-only outside case
-- context (classification, missing/stray locks).
function archive_failure(name, section, reason, extras)
    local stem = name:gsub("%.lua$", "")
    local dir = FAIL_DIR .. "/" .. stem .. "." .. section
    os.execute("mkdir -p '" .. dir .. "'")
    local f = io.open(dir .. "/reason.txt", "a")
    if f then
        f:write(string.format("== %s | %s | %s ==\n%s\n\n",
            os.date("%Y-%m-%d %H:%M:%S"), section, name, reason))
        f:close()
    end
    copy_file(OUT, dir .. "/out.txt")
    copy_file(ERR, dir .. "/err.txt")
    local ir = captured_ir() or captured_ir_exe()
    if ir then
        f = io.open(dir .. "/ir.ll", "w")
        if f then f:write(ir) f:close() end
    end
    if extras then
        for dst, content in pairs(extras) do
            f = io.open(dir .. "/" .. dst, "w")
            if f then f:write(content) f:close() end
        end
    end
    return dir
end
