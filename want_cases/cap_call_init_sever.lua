-- Card 10 follow-up (the alm_bridge leak class, 12-09): the
-- call-initialized captured binding under the sever — the module
-- require class in a rig-runnable spelling (the bridge's require_chain
-- needs --module-root, which the rig's lanes cannot drive). m's cell is
-- a borrower because the INITIALIZER is a call, not its own
-- construction (Card 6's classification: a call capture is created
-- contains_tables-clear); the closure copy severs m (the poison), and
-- the record {1} loses its only freer. At HEAD (6ee354d) this leaked
-- exactly 1 allocation at exit. The fix is the same lane as the rebind
-- spellings: the walk names the poison-suppressed captured binding,
-- and the env-drain frees the cell's content at the env's death. The
-- gate is deliberately NOT the rebind demotion set — a borrower cell's
-- borrower-ness has two sources (the non-own initializer and the
-- rebind), and the poison is what decides that the walk's own death
-- free will not fire.
local function mk() return {1} end
local m = mk()
local g = function() print(m[0]) end
local h = g
g()
