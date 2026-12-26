/-
  Tests of Lean_0_1_1__CircleRing: multiplying, 1, counting, powers and reciprocals, each built from adding, the operation
  and its wall. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_1__CircleRing
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

open CircFound Moves

/-! ## Whole numbers, with the operation on dial 1 -/

@[instance_reducible] private def onDialOne : CircRing Int := ofCommRing Int

#guard onDialOne.zero = 0
#guard onDialOne.add 3 4 = 7
#guard onDialOne.neg 3 = -3
#guard onDialOne.circ 3 4 = 19
#guard onDialOne.wall = -1
-- What is built from them is the ordinary product, 1 and powers: 19 − 3 − 4 = 12, −(−1) = 1 and 2·2·2·2·2 = 32.
#guard @CircRing.mul Int onDialOne 3 4 = 12
#guard @CircRing.one Int onDialOne = 1
#guard @CircRing.npow Int onDialOne 2 5 = 32

/-! ## Fractions, with the operation on dial 2

  The wall is −1/2 here, so 1/2 plays the part of 1, and the product of a and b comes out as 2·a·b. A definition that
  took 1 or the ordinary product for granted would give other values.
-/

@[instance_reducible] private def onDialTwo : CircField Fraction where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  circ := CircleOp.circK 2
  wall := -1 / 2
  back a := if a = -1 / 2 then a else -a / (1 + 2 * a)
  add_assoc := Lean.Grind.Semiring.add_assoc
  add_comm := Lean.Grind.Semiring.add_comm
  add_zero := Lean.Grind.Semiring.add_zero
  neg_add := Lean.Grind.Ring.neg_add_cancel
  circ_comm := CircleOp.circK_comm 2
  circ_assoc := CircleOp.circK_assoc 2
  circ_wall a := CircleOp.circK_wall 2 a (by decide)
  circ_add a b c := by unfold CircleOp.circK; constructive_ring
  zero_ne_wall := by decide
  circ_back a h := by
    have slope : 1 + 2 * a ≠ 0 := fun e => h (CircleOp.eq_of_slope_eq (j := 1 / 2) (by decide) (e.trans (by decide)))
    rw [ite_eq_right h, ← CircleOp.inverse_ofSlopeNeZero_eq_div 2 a slope]
    exact (CircleOp.InvertibleOnDial.ofSlopeNeZero 2 a slope).comp_inverse
  back_wall := by decide
  is_wall a := inferInstanceAs (Decidable (a = -1 / 2))

-- 3 ∘ 4 = 31 on dial 2, and 31 − 3 − 4 = 24. Multiplying by 1/2 changes nothing, and multiplying by 0 gives 0.
#guard @CircRing.mul Fraction onDialTwo.toCircRing 3 4 = 24
#guard @CircRing.one Fraction onDialTwo.toCircRing = 1 / 2
#guard @CircRing.mul Fraction onDialTwo.toCircRing 3 (1 / 2) = 3
#guard @CircRing.mul Fraction onDialTwo.toCircRing 3 0 = 0

-- Counting adds up 1/2s: none, one, three, and three taken away.
#guard @CircRing.natCast Fraction onDialTwo.toCircRing 0 = 0
#guard @CircRing.natCast Fraction onDialTwo.toCircRing 1 = 1 / 2
#guard @CircRing.natCast Fraction onDialTwo.toCircRing 3 = 3 / 2
#guard @CircRing.intCast Fraction onDialTwo.toCircRing 3 = 3 / 2
#guard @CircRing.intCast Fraction onDialTwo.toCircRing 0 = 0
#guard @CircRing.intCast Fraction onDialTwo.toCircRing (-3) = -3 / 2
#guard @CircRing.intCast Fraction onDialTwo.toCircRing (-1) = -1 / 2

-- Powers of 3: two of them make 2·3·3 = 18, and three make 2·18·3 = 108. No factors give 1/2, and one gives itself.
#guard @CircRing.npow Fraction onDialTwo.toCircRing 3 3 = 108
#guard @CircRing.npow Fraction onDialTwo.toCircRing 3 1 = 3
#guard @CircRing.npow Fraction onDialTwo.toCircRing 3 0 = 1 / 2

-- The reciprocal of 3 is 1/12, since 2·3·(1/12) = 1/2. The reciprocal of 1/2 is itself, and that of 0 is 0 by convention.
#guard @CircField.inv Fraction onDialTwo 3 = 1 / 12
#guard @CircField.inv Fraction onDialTwo (1 / 2) = 1 / 2
#guard @CircField.inv Fraction onDialTwo 0 = 0

-- Powers below 0 are reciprocals of the ones above: 18 gives 1/72, since 2·18·(1/72) = 1/2.
#guard @CircField.zpow Fraction onDialTwo 3 2 = 18
#guard @CircField.zpow Fraction onDialTwo 3 0 = 1 / 2
#guard @CircField.zpow Fraction onDialTwo 3 (-1) = 1 / 12
#guard @CircField.zpow Fraction onDialTwo 3 (-2) = 1 / 72
