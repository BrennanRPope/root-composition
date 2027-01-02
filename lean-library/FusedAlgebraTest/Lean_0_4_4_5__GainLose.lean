/-
  Tests of Lean_0_4_4_5__GainLose: the operation on a level that gained a part, and on complex values kept as pairs.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_4_5__GainLose

open GainLose

-- u² = u + 2, dial 3: (1 + 2u)(3 + 4u) = 19 + 18u, three times that is 57 + 54u, and the two values make 4 + 6u.
#guard ucirc (1 : Int) 2 3 (1, 2) (3, 4) = (61, 60)
-- (1 + 2i)(3 + 4i) = −5 + 10i, twice that on dial 2, and 4 + 6i for the two values.
#guard ccirc (2 : Int) (1, 2) (3, 4) = (-6, 26)

-- (3 + 2u)(4 + 5u) = 12 + 23u + 10u², with u² = 2u − 3.
#guard umul (2 : Int) (-3) (3, 2) (4, 5) = (-18, 43)
