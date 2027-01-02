/-
  Tests of Lean_4_4_22__WrittenDial: a straight map and its undo. Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_22__WrittenDial
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open WrittenDial Moves

-- x ↦ 2x + 3 is undone by x ↦ x/2 − 3/2, done before it or after it.
private def doubleAddThree : CircleOp.InvertibleUnder comp ((1 : Fraction), (0 : Fraction)) (2, 3) := invertible (2, 3) (1 / 2) (by decide)
#guard doubleAddThree.inverse = (1 / 2, -3 / 2)
#guard comp (2, 3) doubleAddThree.inverse = ((1 : Fraction), (0 : Fraction)) ∧ comp doubleAddThree.inverse (2, 3) = ((1 : Fraction), (0 : Fraction))
-- Done after x ↦ 5x + 1 it takes the 2x + 3 of 2·(5x + 1) + 3 = 10x + 5 off again.
#guard comp doubleAddThree.inverse (10, 5) = ((5 : Fraction), (1 : Fraction))
