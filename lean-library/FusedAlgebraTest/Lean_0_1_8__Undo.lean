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

-- On dial 0 the difference is subtraction. On dial −1, taking a chance of 1/2 out of 3/4 leaves 1/2.
#guard differenceOnDial (0 : Fraction) 31 (InvertibleOnDial.ofSlopeNeZero 0 4 (by decide)) = 27
#guard differenceOnDial (-1 : Fraction) (3 / 4) (InvertibleOnDial.ofSlopeNeZero (-1) (1 / 2) (by decide)) = 1 / 2

-- The wall on dial 1 is −1. Compose it with any whole number from −10 to 10 and it is still −1, so none of them undoes it.
#guard (List.range 21).all fun n => circK 1 (-1) ((n : Int) - 10) = -1

-- Undoing the undo of 3 gives 3 back.
#guard (InvertibleOnDial.ofSlopeNeZero (2 : Fraction) 3 (by decide)).symm.inverse = 3

-- The undos of 3 and 4 on dial 2, composed, undo 3 ∘ 4 = 31: −31/63.
#guard ((InvertibleOnDial.ofSlopeNeZero (2 : Fraction) 3 (by decide)).comp
  (InvertibleOnDial.ofSlopeNeZero 2 4 (by decide))).inverse = -31 / 63

-- From a reciprocal slope. On dial 2 the slope of −1 is −1, its own reciprocal, so whole numbers are enough: −1 undoes −1.
#guard (InvertibleOnDial.ofSlopeInverse (2 : Int) (-1) (-1) (by decide)).inverse = -1
-- On dial 1 the slope of 1 is 2, with reciprocal 1/2: the undo is −1/2.
#guard (InvertibleOnDial.ofSlopeInverse (1 : Fraction) 1 (1 / 2) (by decide)).inverse = -1 / 2

/-! ## An undo on every dial

On a clock every dial and every undo can be tried. -/

private instance (n : Nat) [NeZero n] (a : Fin n) : Decidable (UndoableOnEveryDial a) := by
  unfold UndoableOnEveryDial; infer_instance

-- On a clock of 4 hours, 0 and 2 have one: the slopes 1 + 2k are odd, so they are 1 or 3, and neither shares a factor with 4.
-- 1 has none on dial 3 and 3 has none on dial 1, where the slope is 4, which is 0.
#guard UndoableOnEveryDial (0 : Fin 4)
#guard UndoableOnEveryDial (2 : Fin 4)
#guard ¬ UndoableOnEveryDial (1 : Fin 4)
#guard ¬ UndoableOnEveryDial (3 : Fin 4)
-- One dial isn't enough to look at: on a clock of 7 hours, 1 has an undo on every dial but 6, where the slope is 7, which is 0.
-- On dial 1 it is 3, since 1 + 3 + 3 = 7, and on dial 2 it is 2 itself, since 1 + 2 + 4 = 7.
#guard ¬ UndoableOnEveryDial (1 : Fin 7)
-- The undo may change with the dial: on a clock of 8 hours, 6 undoes 2 on the even dials, and 2 does on the odd ones.
#guard UndoableOnEveryDial (2 : Fin 8)
-- Nor is dial −1 enough: on a clock of 3 hours, 2 has an undo there (dial 2) and on dial 0, but none on dial 1, where the slope
-- is 3, which is 0.
#guard ¬ UndoableOnEveryDial (2 : Fin 3)

/-! ## The closed form

−a/(1 + k·a) is a formula, and it answers at the wall too: 0, since dividing by 0 gives 0 here. That is no undo, as −1 ∘ 0 = −1 shows. -/

#guard [0, 2, -1].map (fun k => inverseOnDial (k : Fraction) 3) = [-3, -3 / 7, 3 / 2]
#guard inverseOnDial (2 : Fraction) 0 = 0
#guard inverseOnDial (1 : Fraction) (-1) = 0 ∧ circK (1 : Fraction) (-1) (inverseOnDial 1 (-1)) = -1
