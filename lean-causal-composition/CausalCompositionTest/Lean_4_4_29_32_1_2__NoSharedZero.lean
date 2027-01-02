/-
  Tests of Lean_4_4_29_32_1_2__NoSharedZero: the operation on dial 1 and on any dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1_2__NoSharedZero

open NoSharedZero

-- 2 and 5 on dial 3: 2 + 5 + 3·10 = 37.
#guard NoSharedZero.circK 3 2 5 = 37
-- 4 and 5 on dial 1: 4 + 5 + 20 = 29.
#guard NoSharedZero.circ 4 5 = 29
