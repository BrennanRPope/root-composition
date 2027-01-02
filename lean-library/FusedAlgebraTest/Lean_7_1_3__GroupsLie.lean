/-
  Tests of Lean_7_1_3__GroupsLie: the numbers x + yθ with θ² = pθ − q, and their norm.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_3__GroupsLie

open GroupsLie

-- (3 + 2θ)(4 + 5θ) = 12 + 23θ + 10θ². On θ² = 2θ − 3 that is −18 + 43θ, and on θ² = −1 it is 2 + 23θ.
#guard tmul 2 3 (3, 2) (4, 5) = (-18, 43)
#guard tmul 0 1 (3, 2) (4, 5) = (2, 23)
#guard tmul 2 3 (1, 0) (4, 5) = (4, 5)
-- 9 + 2·6 + 3·4.
#guard tnorm 2 3 (3, 2) = 33
