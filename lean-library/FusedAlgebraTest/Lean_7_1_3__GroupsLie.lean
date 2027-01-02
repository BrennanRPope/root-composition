/-
  Tests of Lean_7_1_3__GroupsLie: the top of the two-number rule, which is the operation on dial p.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_3__GroupsLie

open GroupsLie

-- 2 and 5 with p = 3: 2 + 5 + 3·10 = 37.
#guard N 3 2 5 = 37
-- With p = −2: 3 + 4 − 2·12.
#guard N (-2) 3 4 = -17
