-- EXPECT: 1
-- EXPECT: 2
-- The direct-name call resolves at its call site's
-- binding point: the checker's root fn-face home now
-- carries the top-level faces on the checker's own
-- statement-order timeline, so the first print answers
-- 1 before g() ever ran. The master snapshot's
-- defcollection drag still writes the walk's root faces
-- early, but resolution no longer reads the dragged
-- state — the root home answers first.
local f = function() return 1 end
local g = function() f = function() return 2 end end
print(f())
g()
print(f())
