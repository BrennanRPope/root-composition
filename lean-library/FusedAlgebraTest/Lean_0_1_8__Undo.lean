/-
  Tests of Lean_0_1_8__Undo: the undo on each dial, and the difference it gives.
  The undo of a on dial k is −a/(1 + k·a), worked out by hand below. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

open CircleOp Moves

-- The undo of 3 on dials 0, 2 and −1: −3, −3/7 and 3/2.
#guard (InvertibleOnDial.ofSlopeNeZero (0 : Fraction) 3 (by decide)).inverse = -3
#guard (InvertibleOnDial.ofSlopeNeZero (2 : Fraction) 3 (by decide)).inverse = -3 / 7
#guard (InvertibleOnDial.ofSlopeNeZero (-1 : Fraction) 3 (by decide)).inverse = 3 / 2

-- The undo of 0 is 0.
#guard (InvertibleOnDial.zero (2 : Fraction)).inverse = 0

-- On dial 2, 3 ∘ 4 = 31. Take 4 out of 31 and 3 is left. Which one is taken out matters: 31 out of 4 leaves −3/7.
#guard differenceOnDial (2 : Fraction) 31 (InvertibleOnDial.ofSlopeNeZero 2 4 (by decide)) = 3
#guard differenceOnDial (2 : Fraction) 4 (InvertibleOnDial.ofSlopeNeZero 2 31 (by decide)) = -3 / 7

-- The wall on dial 1 is −1. Compose it with any whole number from −10 to 10 and it is still −1, so none of them undoes it.
#guard (List.range 21).all fun n => circK 1 (-1) ((n : Int) - 10) = -1
