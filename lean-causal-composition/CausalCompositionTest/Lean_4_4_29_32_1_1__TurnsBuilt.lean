/-
  Tests of Lean_4_4_29_32_1_1__TurnsBuilt: the operation on dial 1 and on any dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1_1__TurnsBuilt

open TurnsBuilt

-- 3 and 4 on dial 1: 3 + 4 + 12 = 19.
#guard TurnsBuilt.circ (3 : Int) 4 = 19
-- 3 and 4 on dial 2: 3 + 4 + 2·12 = 31.
#guard TurnsBuilt.circK (2 : Int) 3 4 = 31
-- A clock's own copy, on dial 1: 2 − 3 − 6.
#guard TurnsBuilt.Clock.circ 2 (-3) = -7
