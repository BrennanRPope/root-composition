/-
  Tests of Lean_7_2_11__FourierBridge: the operation on dial 1 in whole numbers that wrap round.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_11__FourierBridge

open FourierBridge

-- 3 and 4 make 19, which is 5 past two rounds of 7 and 6 past one round of 13.
#guard opMod 7 3 4 = 5
#guard opMod 13 3 4 = 6
-- The wall is one short of a round: 6 + 3 + 18 = 27 = 3·7 + 6.
#guard opMod 7 6 3 = 6
