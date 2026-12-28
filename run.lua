#!/usr/bin/env lua

local script_path = arg[0] or debug.getinfo(1, "S").source:match("^@(.+)$") or "."
local conf_dir = script_path:match("^(.+)[/\\]") or "."
dofile(conf_dir .. "/conf.lua")

local function usage()
    print([[
Usage: lua run.lua [SUBSTR ...] [FLAGS]
  (no args)  the full battery: fmt + build + clippy + test + corpus + exe twins + lock
  SUBSTR...  run only cases whose name contains any SUBSTR
Header       every run opens with `alm battery · <commit>[-dirty] ·
             <mode>`: the commit the battery ran at, -dirty when
             `git status --porcelain` is non-empty (untracked files
             count), and the mode — full, quick, no-lock, miri,
             relock, pin, filter:<SUBSTR> — `+`-joined when flags
             stack.
Leak gate    positive runs (lib lane and exe twins) also gate on the
             runtime's atexit leak notice (`alm leak error:`, the
             zero-leak contract); panic lanes skip it — a death
             mid-flight may leave its tables. The notice rides stderr,
             which the stdout twins never see.
XFAIL pin    -- XFAIL: <reason> marks a case whose gate failures are
             expected today: the pin states the behavior that should
             hold once the named law lands, and the envelope keeps
             the case archived without failing the run. When every
             gate comes back green, the summary nags — flip the pin
             and relock. The reason is the marker's text plus each
             immediately following comment line that carries no pin
             keyword, joined by one space; it ends at a blank line, a
             code line, or any pin line (-- EXPECT…, -- FLAGS:,
             -- ARGS:, -- XFAIL:). Runtime-aspirational only: an xfail
             positive must compile today (relock aborts otherwise); a
             guard that should reject a compile rides the negative
             lane, where xfail means "the guard does not fire yet". A
             program that must fail to assemble is a negative-lane
             case — `-- EXPECT_BUILD_FAIL:` carrying alm's wrapper
             line `alm driver error: Clang failed to assemble and
             link the` (never Clang's own wording, which tracks the
             installed toolchain) and no `-- XFAIL:`; it is green
             today and goes red with `the guard is gone` when the
             emitter is fixed. No case rides it now: its only
             candidates were B4 and B5a–c, both fixed by 33 and I-35.
Failures     every gate failure prints one specific line and archives
             the evidence (stdout, stderr, IR, lock diff, want/got)
             under target/failures/<case>.<lane>/ — the console never
             dumps diffs. The envelope record — reasons whole, entries
             sorted by case: target/failures/index.txt (rewritten
             each run).
Flags (any position):
  --cases DIR   external corpus, lockless by design — no notices
  --verbose     after the verdict, one line per xfail case — the
                actual gate errors and the joined pin reason — then
                one line per open lease, plus the lock origin's
                timestamp; nothing else gets louder
  --no-lock     skip the lock comparison (repo corpus)
  --relock      delegate to reset.lua (rewrite baselines), then exit;
                must stand alone. The receipt of what moved lands in
                target/relock/ (diffs + complete manifest); run.lua
                never wipes it
  --pin         the mint-new chain (I-39), must stand alone — landing
                a new case without re-minting the store:
                reset.lua --new (compile and write only the cases
                still missing a baseline; held locks are never
                re-minted and lock/.origin is left alone) →
                ALM_BLESS_NEW=1 on the three golden tests (writes
                only an absent golden; a held golden that differs is
                drift and the chain goes red naming the file) →
                ALM_CENSUS_BLESS=1 on the four census snapshots (a
                new case always moves census lines, so new-only
                cannot apply; the moved lines print, and that print
                is the receipt) → the full battery, whose green line
                closes the chain. A red step stops the chain: drift
                on a held golden or lock is a full relock's business,
                never a silent bless
  --no-fmt      skip the rustfmt gate (a default, quiet leg)
  --no-clippy   skip the clippy gate (a default, quiet leg)
  --no-test     skip the cargo test gate (a zero-arg leg)
  --no-exe      skip the standalone-twin section
  --quick       corpus only (= --no-fmt --no-clippy --no-exe --no-test)
  --miri        opt-in extra leg: the unit tests under Miri, two
                commands that each name their target (a bare --lib at
                the root is the compiler library only — the root
                package does not depend on the runtime):
                cargo +nightly miri test -p alm-rt --lib — the
                runtime's tests, Miri's isolation on: the UB oracle
                (poison reads are cfg'd out, the ownership laws run
                interpreted); then MIRIFLAGS=-Zmiri-disable-isolation
                cargo +nightly miri test -p alm --lib — the compiler's
                tests, isolation off because two of them stat and open
                on the host. Both outputs land in target/miri_out.txt
                (the second appends). Slow, needs the nightly
                toolchain with the component; not gated by a filter

Locks (lock/ is untracked — the .ll baselines are wordy):
  fresh clone  no baselines: bootstrap once with --relock
  every run    the drift observatory — fresh IR byte-compared against
               lock/; drift means a refactor changed program behaviour.
               The locks are meant to drift when something legitimately
               changes; the observatory makes the change visible
  --relock     the authoring overwrite: rewrite baselines from this
               build, on wanted drift (a deliberate change, fix or
               improvement) or to give new cases a first baseline. A
               green run right after is a self-check, not a receipt —
               the baselines came from the same build (the summary
               names the lock origin and how far back it sits)
  --pin        mint-new: give only the baseline-less cases their first
               baseline and bless only what a new case can move — the
               observatory stays the law for every held lock, golden
               and (via the printed receipt) census line

Quiet when green: three lines — the header, then a two-line summary.
The [xfail] envelope lines are suppressed: the record is
target/failures/index.txt, and --verbose prints one line per xfail
case. XPASS — a pin whose gates all came back green — always prints,
never parked behind --verbose. The summary's `leases` segment counts
the open leases — a `known_lease/*` pin whose defect is still there —
from the markers the lease helper leaves under target/leases/ while
the cargo-test leg runs; when that leg did not run (--no-test,
--quick, or a name filter) it reads `leases ? (unchecked)`, never a
number the run did not measure. The summary's `census N uncommitted
(tests/census/)` segment — computed from git, never typed, gone on a
clean tree — means a census snapshot moved in this tree and its diff
is owed a derivation in the LOG entry. Failures and action-needed notices
print one line each as they happen; exit nonzero on any unexpected
failure (xfail envelopes don't fail the run).

Census note  the triad counts judged cases: pos+neg+panic. The relock's
             "N locks" counts lockable cases: every positive — the
             enveloped xfail positives included — plus every panic
             case; the negatives are compile refusals and are never
             locked. So pos + xfail + panic = the lock store, and
             the two counts never disagree. The lock
             denominator states its skips: `+N abort-xfails` are locks
             the run died before comparing (held by the ll_locks test
             binary when the cargo test leg ran — `, unchecked` when it
             didn't); `+N missing` is a lockable case with no baseline.
]])
end

local ARGS = { ... }

local NO_LOCK, NO_FMT, NO_CLIPPY, NO_EXE, NO_TEST, RELOCK, MIRI, PIN = false, false, false, false, false, false, false, false
local VERBOSE = false
local CASES_OVERRIDE = nil
local filters = {}
do
    local i = 1
    while i <= #ARGS do
        local a = ARGS[i]
        if a == "--no-lock" then
            NO_LOCK = true
        elseif a == "--no-fmt" then
            NO_FMT = true
        elseif a == "--no-clippy" then
            NO_CLIPPY = true
        elseif a == "--no-test" then
            NO_TEST = true
        elseif a == "--no-exe" then
            NO_EXE = true
        elseif a == "--quick" then
            NO_FMT, NO_CLIPPY, NO_EXE, NO_TEST = true, true, true, true
        elseif a == "--miri" then
            MIRI = true
        elseif a == "--verbose" then
            VERBOSE = true
        elseif a == "--relock" then
            RELOCK = true
        elseif a == "--pin" then
            PIN = true
        elseif a == "--cases" then
            if i + 1 > #ARGS then
                io.stderr:write("\n--cases needs a directory argument\n")
                os.exit(1)
            end
            CASES_OVERRIDE = ARGS[i + 1]
            i = i + 1
        elseif a:sub(1, 2) == "--" then
            usage()
            io.stderr:write("\nunknown flag: " .. a .. "\n")
            os.exit(1)
        else
            table.insert(filters, a)
        end
        i = i + 1
    end
end

if RELOCK and PIN then
    io.stderr:write("\n--relock and --pin must each stand alone\n")
    os.exit(1)
end
if RELOCK or PIN then
    if CASES_OVERRIDE or NO_LOCK or NO_FMT or NO_CLIPPY or NO_EXE or NO_TEST
       or MIRI or VERBOSE or #filters > 0 then
        if RELOCK then
            io.stderr:write("\n--relock must stand alone (it rewrites every baseline; verify after with a zero-arg run)\n")
        else
            io.stderr:write("\n--pin must stand alone (it mints and blesses; the chain already ends with a zero-arg battery)\n")
        end
        os.exit(1)
    end
end

if CASES_OVERRIDE then
    local ok = exec_cmd("test -d '" .. CASES_OVERRIDE .. "'")
    if not ok then
        io.stderr:write("\n--cases: not a directory: " .. CASES_OVERRIDE .. "\n")
        os.exit(1)
    end
    CASES_DIR = CASES_OVERRIDE
end

-- The run header (B2): self-identifying when pasted between agents —
-- which commit the battery ran at, `-dirty` when the working tree is
-- unclean, and the mode. Deliberately ANSI-free: the line must survive
-- a paste. Mode labels: quick, no-lock, miri, filter:<SUBSTR>, relock
-- and pin — `+`-joined; `full` when nothing constrains the battery
-- (--relock delegates and --pin chains before any battery runs).
local head_hash, tree_dirty = git_head_and_dirty()
local GREEN, RED, YELLOW = "\27[32m", "\27[31m", "\27[33m"
local function c(code, s) return code .. s .. "\27[0m" end

local mode
if RELOCK then
    mode = "relock"
elseif PIN then
    mode = "pin"
else
    local tokens = {}
    if NO_FMT and NO_CLIPPY and NO_EXE and NO_TEST then
        table.insert(tokens, "quick")
    end
    if NO_LOCK then table.insert(tokens, "no-lock") end
    if MIRI then table.insert(tokens, "miri") end
    if #filters > 0 then
        table.insert(tokens, "filter:" .. table.concat(filters, ","))
    end
    if #tokens == 0 then table.insert(tokens, "full") end
    mode = table.concat(tokens, "+")
end
print(string.format("alm battery · %s · %s",
    (head_hash or "?") .. (tree_dirty and "-dirty" or ""), mode))

if RELOCK then
    local ok = exec_cmd("lua '" .. conf_dir .. "/reset.lua'")
    os.exit(ok and 0 or 1)
end

if PIN then
    -- The mint-new chain (I-39): each step's console output is its
    -- receipt, so nothing here is redirected — the census lines that
    -- moved print (the census bless's emit path), and the full
    -- battery's green line closes the chain. A red step stops the
    -- chain before anything later runs: drift on a held golden or a
    -- held lock is a full relock's business, never a silent bless.
    local steps = {
        { "lua '" .. conf_dir .. "/reset.lua' --new",
          "reset.lua --new (the mint-new receipt)" },
        { "ALM_BLESS_NEW=1 cargo test --release --quiet --no-fail-fast" ..
              " --test walk_goldens --test parse_goldens --test ir_goldens",
          "the golden bless, new-only (ALM_BLESS_NEW)" },
        { "ALM_CENSUS_BLESS=1 cargo test --release --quiet --no-fail-fast" ..
              " --test ir_skeleton --test omni_watch --test ownership_sweep --test lua_judge",
          "the census bless (ALM_CENSUS_BLESS)" },
        { "lua '" .. conf_dir .. "/run.lua'",
          "the full battery" },
    }
    for _, step in ipairs(steps) do
        if not exec_cmd(step[1]) then
            print(c(RED, "  ✗ the pin chain stopped at " .. step[2]
                .. " — fix, then re-run: lua run.lua --pin"))
            os.exit(1)
        end
    end
    os.exit(0)
end

local failed, notices = {}, {}
-- The case context: the lane loops set it while a case's gates run and
-- clear it after. report_fail consults it twice — an xfail case's gate
-- failures route into its envelope (expected, archived, never fatal),
-- and every run-born failure archives its evidence before the next case
-- overwrites OUT/ERR. Classification failures (corpus) and post-run
-- sweeps (missing/stray locks) run outside any case context.
local current_case = nil
local xfail_envelopes = {}  -- case name -> { {gate=, reason=}, ... }
local leases = nil  -- open leases, sorted, from the cargo-test leg's markers (nil: the leg did not run)
local function oneline(s, n)
    local first = s:gsub("[\r\n].*", "")
    if #first > (n or 200) then
        first = first:sub(1, n or 200) .. "…"
    end
    return first
end
local function report_fail(section, name, reason, extras)
    local dir = nil
    if current_case and current_case.xfail then
        local env = xfail_envelopes[name]
        if not env then env = {}; xfail_envelopes[name] = env end
        table.insert(env, { gate = section, reason = reason })
        -- The envelope is archived and indexed, never printed live: the
        -- quiet summary points at index.txt and --verbose owns the
        -- per-case console lines (F11).
        archive_failure(name, section .. ".xfail", reason, extras)
        return
    end
    if current_case or section == "corpus" then
        dir = archive_failure(name, section, reason, extras)
    end
    table.insert(failed, { section = section, name = name, reason = reason, dir = dir })
    local where = dir and (" — " .. dir) or ""
    print(string.format("  %s [%s] %s — %s%s", c(RED, "✗"), section, name,
        oneline(reason), where))
end
local function report_notice(text)
    table.insert(notices, text)
    print(string.format("  %s %s", c(YELLOW, "!"), text))
end

-- Cargo-leg heads: the legs keep their full output in target/ files
-- that persist across runs; the console shows the head and names the
-- file, so a 200-line libtest dump never drowns the corpus failures
-- behind it.
local function leg_dump(path, n)
    local lines = split_lines(read_file(path))
    local head = {}
    for i = 1, math.min(n or 15, #lines) do head[i] = lines[i] end
    local s = table.concat(head, "\n")
    if #lines > (n or 15) then
        s = s .. string.format("\n       … (%d more lines — full output: %s)",
            #lines - (n or 15), path)
    end
    return s
end

-- EXPECT pins: whole-stdout equality — lines in order, nothing extra.
-- Only enforced when the case carries at least one EXPECT pin; a pinless
-- positive case only checks for a clean compile and zero exit status.
-- ALL differing lines are collected: the console shows the first three
-- (one iterate-run per mismatch line is a volume tax), the archive's
-- want.txt/got.txt hold both sides whole.
local function expect_mismatch(out, pins)
    local got = split_lines(out)
    local bad = {}
    for i = 1, math.max(#pins, #got) do
        local w, g = pins[i], got[i]
        if w == nil then
            table.insert(bad, string.format("line %d: unexpected extra output '%s' (want %d lines, got %d)",
                i, g, #pins, #got))
        elseif g == nil then
            table.insert(bad, string.format("line %d: want '%s', got nothing (want %d lines, got %d)",
                i, w, #pins, #got))
        elseif w ~= g then
            table.insert(bad, string.format("line %d: want '%s', got '%s'", i, w, g))
        end
    end
    if #bad == 0 then return nil end
    local shown = {}
    for i = 1, math.min(3, #bad) do shown[i] = bad[i] end
    local s = table.concat(shown, " | ")
    if #bad > 3 then
        s = s .. string.format(" | … (%d more)", #bad - 3)
    end
    return s, table.concat(pins, "\n"), table.concat(got, "\n")
end

os.execute("rm -rf '" .. DIFF_DIR .. "'")
os.execute("mkdir -p '" .. DIFF_DIR .. "'")
os.execute("touch '" .. DIFF_DIR .. "/.gitkeep'")

local lock_identical, lock_drifted, lock_errored, lock_missing = 0, 0, 0, 0
local lock_missing_names = {}
local lock_compared = {}  -- case name -> true once its lock diff ran (or was attempted)

local function lock_name(name) return name:gsub("%.lua$", "") .. ".ll" end

local function diff_against_lock(name, is_exe)
    if CASES_OVERRIDE then return nil end
    if NO_LOCK then return nil end
    local lock = LOCK_DIR .. "/" .. lock_name(name)
    local lf_check = io.open(lock, "r")
    if not lf_check then
        lock_missing = lock_missing + 1
        table.insert(lock_missing_names, name)
        return nil
    end
    lf_check:close()
    lock_compared[name] = true
    local code = is_exe and captured_ir_exe() or captured_ir()
    if not code then
        lock_errored = lock_errored + 1
        report_fail("lock", name, "compile succeeded but the emitted .ll is empty/missing")
        return nil
    end
    -- Both sides normalized (conf.lua normalize_ir): old
    -- machine-absolute locks and post-normalization portable locks
    -- compare identically.
    local lockcode = normalize_ir(read_file(lock))
    local df = DIFF_DIR .. "/" .. lock_name(name)
    local f = io.open(df, "w")
    f:write(code)
    f:close()
    local lf = df .. ".fromlock"
    f = io.open(lf, "w")
    f:write(lockcode)
    f:close()
    local p = io.popen(string.format("diff -u '%s' '%s'", lf, df))
    local d = p:read("*a")
    p:close()
    if d == "" then
        lock_identical = lock_identical + 1
        return nil
    end
    -- The console never dumps the diff: one line names the size and
    -- the first hunk, the archive holds the whole unified diff plus
    -- both normalized sides. An xfail case's drift rides its envelope
    -- (the pin covers the case's whole gate set), so the observatory's
    -- counter stays honest about UNexpected drift.
    local first_hunk = d:match("(@@[^\n]*)")
    local short = string.format(
        "BYTE DRIFT vs %s: %d diff lines, first hunk %s — relock only at a milestone",
        LOCK_DIR, select(2, d:gsub("\n", "")) + 1, first_hunk or "(no hunk)")
    if not (current_case and current_case.xfail) then
        lock_drifted = lock_drifted + 1
    end
    report_fail("lock", name, short, {
        ["lock-diff.txt"] = d,
        ["lock-from.txt"] = lockcode,
        ["lock-to.txt"] = code,
    })
    return nil
end

-- Check formatting first (fast fail before spending time compiling)
if not NO_FMT then
    local ok = exec_cmd("cargo fmt --check > /dev/null 2> " .. BERR)
    if not ok then
        print(c(RED, "  ✗ cargo fmt --check failed (run `cargo fmt` and re-stage):"))
        print(leg_dump(BERR))
        os.exit(1)
    end
end

do
    local ok = exec_cmd("cargo build --release --workspace --quiet > /dev/null 2> " .. BERR)
    if not ok then
        print(c(RED, "  ✗ cargo build failed:"))
        print(leg_dump(BERR))
        os.exit(1)
    end
end

-- The failure archive: fresh for THIS run, like diff/. (target/relock/
-- is deliberately not touched here — reset.lua's relock receipt must
-- survive until the next relock.)
os.execute("rm -rf '" .. FAIL_DIR .. "'")
os.execute("mkdir -p '" .. FAIL_DIR .. "'")

if not NO_CLIPPY then
    local ok = exec_cmd("cargo clippy --release --quiet --all-targets -- -D warnings > /dev/null 2> " .. BERR)
    if not ok then
        print(c(RED, "  ✗ cargo clippy failed (-D warnings):"))
        print(leg_dump(BERR))
        os.exit(1)
    end
end

-- The unit/property pins in src/ (rt.rs strkey_tests, fast_lane_facts_pin,
-- break_gate_tests, corpus_sweeps) ride the same battery as the .lua
-- corpus: a zero-arg run that skips them lets the lock suite drift from
-- the pins (the P20 lesson — the nested-row reserve pin was silently
-- broken for a session). Failure output lands in target/test_out.txt
-- (libtest's failure list prints on stdout, BERR only holds cargo's).
if not NO_TEST and #filters == 0 then
    local TEST_OUT = "target/test_out.txt"
    -- The lease markers' lifecycle is this leg's (I-34): wiped before
    -- the tests write them afresh, counted after a green leg. A red
    -- leg exits below before any summary prints, so a stale marker
    -- can never survive into a count.
    os.execute("rm -rf 'target/leases'")
    local ok = exec_cmd("cargo test --release --quiet --no-fail-fast > " .. TEST_OUT .. " 2> " .. BERR)
    if not ok then
        print(c(RED, "  ✗ cargo test failed (full output: " .. TEST_OUT .. "):"))
        print(leg_dump(TEST_OUT))
        if read_file(BERR) ~= "" then print(leg_dump(BERR)) end
        os.exit(1)
    end
    -- Green leg: the open leases are exactly the markers the lease
    -- helper (tests/common/xfail.rs) left — derived from the helper,
    -- never grepped from source (H8 d).
    leases = {}
    local p = io.popen("ls 'target/leases' 2>/dev/null")
    for line in p:lines() do table.insert(leases, line) end
    p:close()
    table.sort(leases)
end

-- The Miri leg, recorded so it stops being a commit-receipt ritual:
-- the runtime's unit tests (alm-rt), interpreted with Miri's isolation
-- on — the UB oracle: poison reads are cfg'd out under cfg(not(miri)),
-- the ownership laws run interpreted. Two commands, each naming its
-- target: a bare --lib at the root is the compiler library only, and
-- the root package does not depend on alm-rt. The compiler's own unit
-- tests follow with isolation off: two of them touch the host
-- filesystem (cli::parse's -o directory check, a statx;
-- SourceFile::read on a missing file, an open that must answer
-- NotFound) — read-only both. What the flag gives up is Miri's
-- determinism and its host isolation, not UB detection. Opt-in because
-- it needs the nightly toolchain with the miri component and
-- interprets two test binaries; it tests libraries, not the corpus, so
-- filters do not gate it.
if MIRI then
    local MIRI_OUT = "target/miri_out.txt"
    local steps = {
        { "cargo +nightly miri test -p alm-rt --lib --quiet",
          "the runtime's unit tests, isolation on" },
        { "MIRIFLAGS=-Zmiri-disable-isolation cargo +nightly miri test -p alm --lib --quiet",
          "the compiler's unit tests, isolation off" },
    }
    for i, step in ipairs(steps) do
        -- The first command truncates, the second appends, so a red
        -- second keeps the oracle's result above it in the same file.
        local redirect = (i == 1 and " > " or " >> ") .. MIRI_OUT .. " 2> " .. BERR
        local ok = exec_cmd(step[1] .. redirect)
        if not ok then
            print(c(RED, "  ✗ miri failed (" .. step[2] .. " — full output: "
                .. MIRI_OUT .. "):"))
            -- A deeper head than the other legs' 15: with two commands
            -- in one file the second's failure sits below the first's
            -- summary, and Miri's own `= help:` suggestions sit below
            -- its source excerpt.
            print(leg_dump(MIRI_OUT, 25))
            if read_file(BERR) ~= "" then print(leg_dump(BERR, 25)) end
            os.exit(1)
        end
    end
end

local function selected(name)
    if #filters == 0 then return true end
    for _, s in ipairs(filters) do
        if name:find(s, 1, true) then return true end
    end
    return false
end

local corpus = scan_corpus()
local total = #corpus.positive + #corpus.negative + #corpus.panic
if #filters > 0 then
    local function keep(list)
        local t = {}
        for _, n in ipairs(list) do if selected(n) then table.insert(t, n) end end
        return t
    end
    corpus.positive = keep(corpus.positive)
    corpus.negative = keep(corpus.negative)
    corpus.panic = keep(corpus.panic)
end
for _, b in ipairs(corpus.bad) do report_fail("corpus", b[1], b[2]) end
for _, o in ipairs(corpus.odd) do
    report_fail("corpus", o[1], "unknown EXPECT_* pin prefix outside grammar: " .. o[2])
end
local matched = #corpus.positive + #corpus.negative + #corpus.panic
if #filters > 0 and matched == 0 then
    io.stderr:write("\nfilter matched no cases: " .. table.concat(filters, " ") .. "\n")
    os.exit(1)
end

local pos_passed = 0
for _, name in ipairs(corpus.positive) do
    local pins = corpus.pins[name]
    current_case = { name = name, pins = pins, xfail = pins.xfail }
    -- --exe-flagged positives (the loading lane: ffi.load is
    -- --exe-only, M4's gate) compile the standalone executable and
    -- run it; callee-seam positives ride the lib lane as everything
    -- else does.
    if flags_exe(pins.flags) then
        local comp_ok, comp_to = run_case_exe(CASES_DIR .. "/" .. name, pins.flags)
        if not comp_ok or not compile_succeeded_exe() then
            report_fail("positive", name, "compile failed: " .. first_error(ERR, comp_to))
        else
            diff_against_lock(name, true)
            local argstr = pins.args and (" " .. pins.args) or ""
            local run_ok, run_to = run_exe_with(argstr, false)
            if not run_ok then
                report_fail("positive", name, "run failed: " .. first_error(ERR, run_to))
            else
                local bad, want, got
                if #pins.expect > 0 then
                    bad, want, got = expect_mismatch(script_stdout(), pins.expect)
                end
                local leak = leak_notice()
                if bad then
                    report_fail("positive", name, "EXPECT mismatch — " .. bad,
                        { ["want.txt"] = want, ["got.txt"] = got })
                end
                if leak then
                    report_fail("leak", name, leak)
                end
                if not bad and not leak then
                    pos_passed = pos_passed + 1
                end
            end
        end
    else
        local ok, timed_out = run_case(CASES_DIR .. "/" .. name, pins.args, false, pins.flags)
        if not ok or not compile_succeeded() then
            local why = compile_succeeded() and "run failed" or "compile failed"
            report_fail("positive", name, why .. ": " .. first_error(ERR, timed_out))
        else
            diff_against_lock(name, false)
            local bad, want, got
            if #pins.expect > 0 then
                bad, want, got = expect_mismatch(script_stdout(), pins.expect)
            end
            local leak = leak_notice()
            if bad then
                report_fail("positive", name, "EXPECT mismatch — " .. bad,
                    { ["want.txt"] = want, ["got.txt"] = got })
            end
            if leak then
                report_fail("leak", name, leak)
            end
            if not bad and not leak then
                pos_passed = pos_passed + 1
            end
        end
    end
    current_case = nil
end

local neg_passed = 0
for _, name in ipairs(corpus.negative) do
    local pins = corpus.pins[name]
    current_case = { name = name, pins = pins, xfail = pins.xfail }
    local is_exe = flags_exe(pins.flags)
    local _, timed_out
    local succeeded
    if is_exe then
        _, timed_out = run_case_exe(CASES_DIR .. "/" .. name, pins.flags)
        succeeded = compile_succeeded_exe()
    else
        _, timed_out = run_case(CASES_DIR .. "/" .. name, pins.args, false, pins.flags)
        succeeded = compile_succeeded()
    end
    if timed_out then
        report_fail("negative", name, "compiler timed out (120s)")
    elseif succeeded then
        report_fail("negative", name, "expected compile failure, but it SUCCEEDED — the guard is gone")
    elseif compiler_panicked() then
        report_fail("negative", name, "compiler panicked (ICE) instead of emitting a diagnostic: " .. first_error(ERR))
    else
        local berr = read_file(ERR)
        local bad
        for _, msg in ipairs(pins.build_fail) do
            if not berr:find(msg, 1, true) then
                bad = "missing expected error: " .. msg
                break
            end
        end
        if bad then
            report_fail("negative", name, bad)
        else
            neg_passed = neg_passed + 1
        end
    end
    current_case = nil
end

local pan_passed = 0
for _, name in ipairs(corpus.panic) do
    local pins = corpus.pins[name]
    current_case = { name = name, pins = pins, xfail = pins.xfail }
    local is_exe = flags_exe(pins.flags)
    if is_exe then
        local comp_ok, comp_to = run_case_exe(CASES_DIR .. "/" .. name, pins.flags)
        if not comp_ok or not compile_succeeded_exe() then
            report_fail("panic", name, "expected compile to succeed: " .. first_error(ERR, comp_to))
        else
            diff_against_lock(name, true)
            local argstr = pins.args and (" " .. pins.args) or ""
            local run_ok, run_to = run_exe_with(argstr, true)
            if run_to then
                report_fail("panic", name, "runtime timed out (120s) instead of panicking")
            elseif run_ok then
                report_fail("panic", name, "expected a runtime death, but it ran clean")
            else
                local err = read_file(ERR)
                local bad
                for _, msg in ipairs(pins.panic) do
                    if not err:find(msg, 1, true) then
                        bad = "missing expected stderr: " .. msg
                        break
                    end
                end
                local want, got
                if not bad and #pins.expect > 0 then
                    bad, want, got = expect_mismatch(script_stdout(), pins.expect)
                end
                if bad then
                    report_fail("panic", name, bad, { ["want.txt"] = want, ["got.txt"] = got })
                else
                    pan_passed = pan_passed + 1
                end
            end
        end
    else
        local ok, timed_out = run_case(CASES_DIR .. "/" .. name, pins.args, true, pins.flags)
        if not compile_succeeded() then
            report_fail("panic", name, "expected compile to succeed: " .. first_error(ERR, timed_out))
        else
            diff_against_lock(name, false)
            if timed_out then
                report_fail("panic", name, "runtime timed out (120s) instead of panicking")
            elseif ok then
                report_fail("panic", name, "expected a runtime death, but it ran clean")
            else
                local err = read_file(ERR)
                local bad
                for _, msg in ipairs(pins.panic) do
                    if not err:find(msg, 1, true) then
                        bad = "missing expected stderr: " .. msg
                        break
                    end
                end
                local want, got
                if not bad and #pins.expect > 0 then
                    bad, want, got = expect_mismatch(script_stdout(), pins.expect)
                end
                if bad then
                    report_fail("panic", name, bad, { ["want.txt"] = want, ["got.txt"] = got })
                else
                    pan_passed = pan_passed + 1
                end
            end
        end
    end
    current_case = nil
end

if lock_missing > 0 then
    local lockables = #corpus.positive + #corpus.panic
    if #filters == 0 and lock_missing == lockables then
        report_fail("lock", "all", string.format(
            "no lock baseline on any lockable case (%d/%d) — run: lua run.lua --relock",
            lock_missing, lockables))
    else
        for _, name in ipairs(lock_missing_names) do
            if #filters == 0 then
                report_fail("lock", name, "missing lock baseline (run `lua run.lua --relock` or pass `--no-lock`)")
            else
                report_notice(name .. " — no lock baseline (new case? relock at the next milestone)")
            end
        end
    end
end

-- Standalone executable twins: every buildable case (positive and panic) must
-- also compile and behave identically when linked as a standalone executable
-- (--exe). Cases that already specify --exe in FLAGS were tested in the main
-- loop above and are counted without redundant recompilation.
local exe_passed = 0
if not NO_EXE then
    local function exe_twin(name, must_die)
        local pins = corpus.pins[name]
        if flags_exe(pins.flags) then
            -- Already ran via the standalone --exe lane in the primary loop
            exe_passed = exe_passed + 1
            return
        end
        local comp_ok, comp_to = run_case_exe(CASES_DIR .. "/" .. name, pins.flags)
        if not comp_ok or not compile_succeeded_exe() then
            report_fail("exe", name, "standalone compile failed: " .. first_error(ERR, comp_to))
            return
        end
        local argstr = pins.args and (" " .. pins.args) or ""
        local ok, run_to = run_exe_with(argstr, must_die)
        if run_to then
            report_fail("exe", name, "executable timed out (120s)")
            return
        end
        if must_die then
            if ok then
                report_fail("exe", name, "expected the scripted death inside the executable, it ran clean")
            else
                local err = read_file(ERR)
                local bad
                for _, msg in ipairs(pins.panic) do
                    if not err:find(msg, 1, true) then
                        bad = "missing expected stderr: " .. msg
                        break
                    end
                end
                local want, got
                if not bad and #pins.expect > 0 then
                    bad, want, got = expect_mismatch(script_stdout(), pins.expect)
                end
                if bad then
                    report_fail("exe", name, bad, { ["want.txt"] = want, ["got.txt"] = got })
                else
                    exe_passed = exe_passed + 1
                end
            end
        else
            if not ok then
                report_fail("exe", name, "executable exited nonzero: " .. first_error(ERR, run_to))
            else
                local bad, want, got
                if #pins.expect > 0 then
                    bad, want, got = expect_mismatch(script_stdout(), pins.expect)
                end
                local leak = leak_notice()
                if bad then
                    report_fail("exe", name, "EXPECT mismatch (exe) — " .. bad,
                        { ["want.txt"] = want, ["got.txt"] = got })
                end
                if leak then
                    report_fail("leak", name, leak)
                end
                if not bad and not leak then
                    exe_passed = exe_passed + 1
                end
            end
        end
    end
    for _, name in ipairs(corpus.positive) do
        current_case = { name = name, pins = corpus.pins[name], xfail = corpus.pins[name].xfail }
        exe_twin(name, false)
        current_case = nil
    end
    for _, name in ipairs(corpus.panic) do
        current_case = { name = name, pins = corpus.pins[name], xfail = corpus.pins[name].xfail }
        exe_twin(name, true)
        current_case = nil
    end
end

if #filters == 0 and not CASES_OVERRIDE and not NO_LOCK then
    local expected = {}
    for _, name in ipairs(corpus.positive) do expected[lock_name(name)] = true end
    for _, name in ipairs(corpus.panic) do expected[lock_name(name)] = true end
    local p = io.popen("ls '" .. LOCK_DIR .. "' 2>/dev/null")
    for line in p:lines() do
        if not expected[line] then
            report_fail("lock", line, "stray lock file in " .. LOCK_DIR .. "/ (case deleted? run `lua run.lua --relock`)")
        end
    end
    p:close()
end

-- F9's receipt, computed rather than hardcoded: the lockable cases that
-- never reached their lock diff this run. On a green run those are
-- exactly the aborting xfails — any other skip means a case failed a
-- gate, and the run is red before any summary prints.
local abort_xfail = 0
if not CASES_OVERRIDE and not NO_LOCK then
    local missing_seen = {}
    for _, name in ipairs(lock_missing_names) do missing_seen[name] = true end
    for _, list in ipairs({ corpus.positive, corpus.panic }) do
        for _, name in ipairs(list) do
            if not lock_compared[name] and not missing_seen[name]
                and corpus.pins[name].xfail then
                abort_xfail = abort_xfail + 1
            end
        end
    end
end

clean_artifacts()

-- XPASS: an xfail pin whose whole gate envelope came back empty — the
-- law the pin was waiting for has landed. Evaluated after every lane
-- ran, so a lib-pass + exe-fail split cannot false-positive. Gentle:
-- the nag names the flip, the run stays green, the exit code is
-- untouched.
local xpass = {}
for _, list in ipairs({ corpus.positive, corpus.negative, corpus.panic }) do
    for _, name in ipairs(list) do
        local pins = corpus.pins[name]
        if pins.xfail and not xfail_envelopes[name] then
            table.insert(xpass, { name = name, reason = pins.xfail })
        end
    end
end
local xfail_n = 0
for _ in pairs(xfail_envelopes) do xfail_n = xfail_n + 1 end

-- --verbose's envelope detail: one line per xfail case, sorted like
-- index.txt — the actual gate errors first (a pin must never mask what
-- actually failed: an EXPECT mismatch that regressed into a crash reads
-- differently here), then the joined pin reason. Printed after the
-- verdict, whatever the verdict was.
local function print_verbose_xfail()
    if not VERBOSE then return end
    local names = {}
    for name in pairs(xfail_envelopes) do table.insert(names, name) end
    table.sort(names)
    if #names == 0 and (leases == nil or #leases == 0) then return end
    print("")
    for _, name in ipairs(names) do
        local gates, errs = {}, {}
        for _, e in ipairs(xfail_envelopes[name]) do
            table.insert(gates, e.gate)
            table.insert(errs, oneline(e.reason, 120))
        end
        print(string.format("  · xfail %s (%s) — %s — pin: %s", name,
            table.concat(gates, ", "), table.concat(errs, " | "),
            oneline(corpus.pins[name].xfail, 200)))
    end
    -- After the xfail lines, one line per open lease, sorted (I-34):
    -- the names the cargo-test leg's markers carry.
    for _, lease in ipairs(leases or {}) do
        print(string.format("  · lease %s", lease))
    end
end

-- The run's failure census, written before the verdicts: full,
-- untruncated reasons plus the envelope contents, the xfail entries
-- sorted by case name (no pairs() hash-order drift). The quiet summary
-- points here instead of printing the envelopes; --verbose adds the
-- console lines, this file holds the whole story.
if #failed > 0 or xfail_n > 0 or #xpass > 0 then
    local idx = io.open(FAIL_DIR .. "/index.txt", "w")
    if idx then
        for _, f in ipairs(failed) do
            idx:write(string.format("FAIL  [%s] %s\n  %s\n%s\n\n", f.section, f.name,
                f.reason, f.dir and ("  evidence: " .. f.dir) or ""))
        end
        local xnames = {}
        for name in pairs(xfail_envelopes) do table.insert(xnames, name) end
        table.sort(xnames)
        for _, name in ipairs(xnames) do
            idx:write(string.format("XFAIL %s\n  pin: %s\n", name,
                corpus.pins[name].xfail))
            for _, e in ipairs(xfail_envelopes[name]) do
                idx:write(string.format("  gate %s: %s\n", e.gate, e.reason))
            end
            idx:write("\n")
        end
        for _, x in ipairs(xpass) do
            idx:write(string.format("XPASS %s\n  pin: %s — flip and relock\n\n", x.name, x.reason))
        end
        idx:close()
    end
end

if #xpass > 0 then
    print(c(YELLOW, string.format("  ! XPASS — %d xfail pin%s retired-ready — flip the pin and relock:",
        #xpass, #xpass == 1 and "" or "s")))
    for _, x in ipairs(xpass) do
        print(string.format("      %s — pin was: %s", x.name, oneline(x.reason)))
    end
end

if #failed > 0 then
    print(c(RED, string.format("FAILURES : %d", #failed)))
    for _, f in ipairs(failed) do
        if f.dir then
            print(string.format("   [%s] %s — %s", f.section, f.name, f.dir))
        else
            print(string.format("   [%s] %s", f.section, f.name))
        end
    end
    print_verbose_xfail()
    os.exit(1)
end
if #filters > 0 then
    local extra = {}
    if xfail_n > 0 then
        table.insert(extra, string.format("xfail %d (target/failures/index.txt)", xfail_n))
    end
    if #xpass > 0 then table.insert(extra, string.format("%d xpass flip-ready", #xpass)) end
    -- The cargo-test leg never runs under a filter, so the lease
    -- segment is never a measured number here (I-34).
    table.insert(extra, "leases ? (unchecked)")
    print(c(YELLOW, string.format("  GREEN (filtered %d/%d by '%s') — a full zero-arg run is still owed%s",
        matched, total, table.concat(filters, "' '"),
        (#extra > 0) and (" · " .. table.concat(extra, " · ")) or "")))
    print_verbose_xfail()
    os.exit(0)
end
local parts = { string.format("%d+%d+%d", pos_passed, neg_passed, pan_passed) }
if CASES_OVERRIDE then
    parts[1] = parts[1] .. " external (" .. CASES_DIR .. ")"
end
if not NO_EXE then
    table.insert(parts, string.format("%d exe twins", exe_passed))
end
-- The summary's second line: lock provenance, the hygiene legs, the
-- xfail pointer. Line one stays the census.
local tail = {}
if not CASES_OVERRIDE and not NO_LOCK then
    local compared = lock_identical + lock_drifted + lock_errored
    local lockpart = string.format("lock %d/%d", lock_identical, compared)
    -- The denominator states its skips (F9): the abort-xfails counted
    -- above, plus any baseline-less case, kept separate. Who holds the
    -- skipped locks is claimed only when the cargo test leg actually
    -- ran — ll_locks covers the whole store; a --quick or --no-test run
    -- that could not check that says `, unchecked`.
    local skips = {}
    if abort_xfail > 0 then
        table.insert(skips, string.format("+%d abort-xfails", abort_xfail))
        table.insert(skips, (not NO_TEST) and "held by ll_locks" or "unchecked")
    end
    if lock_missing > 0 then
        table.insert(skips, string.format("+%d missing", lock_missing))
    end
    if #skips > 0 then
        lockpart = lockpart .. " (" .. table.concat(skips, ", ") .. ")"
    end
    table.insert(parts, lockpart)
    -- Origin provenance: reset.lua stamps lock/.origin with the short
    -- hash — `-dirty` when the tree it minted from was unclean — and
    -- the time. A clean tree at that same commit is a self-check, not
    -- a drift receipt; otherwise the summary says how far back the
    -- mint sits, and --verbose adds the stamp's timestamp.
    local origin = read_file(LOCK_DIR .. "/.origin")
    local stamped, odate = origin:match("^(%S+) locked (.-)%s*$")
    if stamped then
        local odirty = stamped:sub(-6) == "-dirty"
        local ohash = odirty and stamped:sub(1, -7) or stamped
        if ohash == head_hash and not odirty and not tree_dirty then
            table.insert(tail, string.format("origin %s (self-check%s)", ohash,
                VERBOSE and (" · locked " .. odate) or ""))
        else
            local p = io.popen(
                string.format("git rev-list --count '%s'..HEAD 2>/dev/null", ohash))
            local n = p:read("*l")
            p:close()
            n = n and tonumber(n) or nil
            local where = n and string.format("%d commits back", n) or ""
            if VERBOSE and odate ~= "" then
                where = where .. (where ~= "" and " · " or "") .. "locked " .. odate
            end
            table.insert(tail, string.format("origin %s%s%s", ohash,
                odirty and "-dirty" or "",
                where ~= "" and (" (" .. where .. ")") or ""))
        end
    end
end
local hygiene = {}
if not NO_TEST and #filters == 0 then table.insert(hygiene, "test") end
if MIRI then table.insert(hygiene, "miri") end
if not NO_FMT then table.insert(hygiene, "fmt") end
if not NO_CLIPPY then table.insert(hygiene, "clippy") end
if #hygiene > 0 then table.insert(tail, table.concat(hygiene, "+") .. " clean") end
if xfail_n > 0 then
    table.insert(tail, string.format("xfail %d (target/failures/index.txt)", xfail_n))
end
-- I-34: the open leases, counted from the lease helper's markers — a
-- number only when the cargo-test leg ran and measured it.
if leases then
    table.insert(tail, string.format("leases %d (target/leases/)", #leases))
else
    table.insert(tail, "leases ? (unchecked)")
end
-- I-38b: the census receipts. A snapshot under tests/census/ that git
-- sees as new or modified means a census moved in this tree and its
-- diff is owed a derivation in the LOG entry — computed, never typed;
-- gone on a clean tree. --relock exits before any summary, and an
-- external corpus is not this tree's census.
if not CASES_OVERRIDE then
    local p = io.popen(
        "git status --porcelain --untracked-files=all tests/census 2>/dev/null")
    local uncommitted = 0
    if p then
        for _ in p:lines() do uncommitted = uncommitted + 1 end
        p:close()
    end
    if uncommitted > 0 then
        table.insert(tail, string.format("census %d uncommitted (tests/census/)", uncommitted))
    end
end
if #xpass > 0 then table.insert(parts, string.format("%d xpass flip-ready", #xpass)) end
print(c(GREEN, "  ALL GREEN — " .. table.concat(parts, " · ")))
if #tail > 0 then
    print("              · " .. table.concat(tail, " · "))
end
print_verbose_xfail()
