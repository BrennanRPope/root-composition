/-
  FusedAlgebra.Foundations.Lean_9_2_5__WrapAroundField: a small field where roots the fractions lack exist (tree 9.2.5)
  ====================================================================================================================

  Companion: docs/CHOICE-FREE.md. Core Lean 4 only.

  Several theorems start from a number with a stated property: a square equal to minus one, the golden point
  t² = 1 − t, the point t³ + t² + t = 1. No fraction has these properties, so a theorem that asks for one among the
  fractions is true and says nothing. Those theorems are stated over any field (or commutative ring), and each has a
  witness beside it: an object that meets every hypothesis, with the theorem applied to it. This file is the field the
  witnesses live in.

  The field: the whole numbers that wrap round 41 (the integers modulo 41, ℤ/41ℤ, the finite field with 41 elements).
  The ring is the one on page 9.2.5's WholeNumberFacts; what is added is one over a number, a⁻¹ = a³⁹ (a⁴⁰ = 1 for
  a ≠ 0, little Fermat), checked on all 41 numbers. 41 is the first prime where all four roots exist:
  9² = −1, 6² = 1 − 6, 13³ + 13² + 13 = 1 and 16² + 2·16 = 1.

  A witness here shows that a theorem is not empty. It is not the everyday number of the same name: the golden ratio
  and √2 − 1 on the number line are the constructive reals of page 9.2.5.4, which are a commutative ring here and not
  yet a field. Nothing here is new as mathematics.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace WrapAroundField

open WholeNumberFacts.FinRing (powWrap powWrap_zero powWrap_succ)

/-- The whole numbers that wrap round 41: the field with 41 elements. A type of its own, not an abbreviation of
    `Fin 41`, because core Lean's division on `Fin` is whole-number division (7 / 2 = 3), not the field's. -/
def Wrap41 : Type := Fin 41

instance : DecidableEq Wrap41 := inferInstanceAs (DecidableEq (Fin 41))

/-- One over a, as the 39th power of a, with one over zero set to zero. -/
def inverse (a : Fin 41) : Fin 41 := powWrap a 39

theorem mul_inverse_cancel : ∀ a : Fin 41, a ≠ 0 → a * inverse a = 1 := by decide

theorem inverse_zero : inverse 0 = 0 := by decide

theorem inverse_inverse : ∀ a : Fin 41, inverse (inverse a) = a := by decide

/-- A whole-number power, turned over for a negative one. -/
def wholePower (a : Fin 41) : Int → Fin 41
  | Int.ofNat n => powWrap a n
  | Int.negSucc n => inverse (powWrap a (n + 1))

theorem wholePower_neg (a : Fin 41) (n : Int) : wholePower a (-n) = inverse (wholePower a n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      show powWrap a 0 = inverse (powWrap a 0)
      rw [powWrap_zero]; decide
    | succ n => rfl
  | negSucc n => exact (inverse_inverse _).symm

/-- The ring of whole numbers that wrap round 41, from page 9.2.5's `WholeNumberFacts`. -/
instance commRing : Lean.Grind.CommRing Wrap41 := WholeNumberFacts.FinRing.commRing 41

/-- **The whole numbers that wrap round 41 form a field.** -/
instance field : Lean.Grind.Field Wrap41 where
  toCommRing := commRing
  inv := inverse
  div a b := (show Fin 41 from a) * inverse b
  zpow := ⟨wholePower⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := inverse_zero
  mul_inv_cancel := mul_inverse_cancel _
  zpow_zero a := powWrap_zero (n := 41) a
  zpow_succ a n := powWrap_succ (n := 41) a n
  zpow_neg a n := wholePower_neg a n

end WrapAroundField
