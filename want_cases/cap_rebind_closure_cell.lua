-- Card 10 follow-up (the alm_bridge leak class, 12-09): the closure-side
-- rebind through the cell. Step rebinds the captured u to a fresh ctor;
-- Peek reads it. At HEAD (6ee354d) this leaked exactly 1 allocation at
-- exit (semantics correct: 2). The mechanism: the rebind's grant lane
-- fired (the old record freed, release-before-handle-store) but the
-- NEW record's freer was the binding's own death free — which the
-- capture-sever poison suppressed (the returned module table reads the
-- closures, severing u). The cell is a borrower (the rebind demoted
-- it), so the env's reclaim stops at the cell and the content leaks.
-- The fix: the walk names poison-suppressed captured bindings in
-- poisoned_cell_frees, and the lowerer's env-drain reads the cell's
-- slot back and frees the content when the last env holding the cell
-- dies — the drain is the env's death lane, after every inlined use.
local function Make()
    local u = { [0] = 1 }
    local function Step() u = { [0] = 2 } end
    local function Peek() return u[0] end
    return { Step = Step, Peek = Peek }
end
local s = Make()
s.Step()
print(s.Peek())
