import FusedAlgebra.Foundations.Lean_9_2_5_4_23__GammaSameFraction
import FusedAlgebra.Foundations.Lean_9_2_5_4_11__GregoryAngle

/-! # sinh(z)/z rises (page 9.2.5.4.46, rung 5 of docs/LEE-YANG-BOUNDS.md)

**Picture.** sinh z / z is the average height of cosh over [0, z]. cosh rises as you walk out, so the average
of what you have walked over rises too. In series form, sinh z / z = 1 + z²/3! + z⁴/5! + …: every coefficient
is at or above 0, so every term grows with z, and so does the sum.

**Moves.** One candidate move does the work, `yield_power_sum_monotone_in_argument_for_nonnegative_coefficients`
(a power sum with coefficients at or above 0 rises with its argument on z ≥ 0). The rest is bookkeeping that the
library already has: the odd part of exp's series is z times a power sum with coefficients at or above 0
(`expTerm_mul`, `expTerm_neg`), partial sums sit inside the exp brackets (`expSum_holds_in_exp`), and two brackets
compare once some point of one sits under some point of the other at every step (`le_of_points`).

No real numbers: sinh is a bracket of fractions, built from the exp brackets, and the comparison is between
brackets. One global proof for all 0 ≤ x ≤ y; no case split.
-/

namespace Moves.Limits.SinhOverArgument

open Moves.Limits Moves.Limits.Bracket Moves.Limits.SeriesProduct Moves.Limits.Gamma Moves.Limits.GammaStep
open Moves.Limits.GammaSameFraction CircleOp.E Moves

/-- **yield power sum monotone in argument for nonnegative coefficients** (candidate move).

    Layman's: a sum a₀ + a₁z + a₂z² + … whose coefficients are all at or above 0 can only grow as z grows
    (for z at or above 0): each term is a coefficient times a power, and every power grows.
    Formal: for `a k ≥ 0` and `0 ≤ x ≤ y`, `Σ_{k<N} a k · xᵏ ≤ Σ_{k<N} a k · yᵏ` for every N.
    Standard terms: absolutely monotone function (Bernstein); power series with nonnegative coefficients.
    Example: the series of sinh z / z, which is how page 9.2.5.4.46 shows it rises. -/
theorem yield_power_sum_monotone_in_argument_for_nonnegative_coefficients (a : Nat → Rat)
    (ha : ∀ k, 0 ≤ a k) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (N : Nat) :
    rsum (fun k => a k * x ^ k) N ≤ rsum (fun k => a k * y ^ k) N :=
  rsum_le _ _ N fun k _ => yield_product_monotone_in_one_input .weak .second (pow_between hx hxy k).2 (ha k)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The odd coefficients of exp: (1 − (−1)ʲ)/j!, which is 2/j! for odd j and 0 for even j. -/
def oddCoeff (j : Nat) : α := (1 - (-1) ^ j) * expTerm (1 : α) j

theorem oddCoeff_nonneg (j : Nat) : (0 : α) ≤ oddCoeff j := by
  have h1 : (0 : α) ≤ 1 - (-1 : α) ^ j := by
    obtain ⟨q, h | h⟩ := nat_even_or_odd j <;> subst h
    · rw [neg_one_pow_even]; constructive_linarith
    · rw [neg_one_pow_odd]; constructive_linarith
  exact yield_product_keeps_sign_above_zero .weak h1 (expTerm_nonneg (by constructive_linarith) j)

end Generic

/-- One term of exp's series at z minus the same term at −z is the odd coefficient times zᵏ. -/
theorem expTerm_sub_neg (z : Rat) (k : Nat) : expTerm z k - expTerm (-z) k = oddCoeff k * z ^ k := by
  rw [expTerm_neg, show expTerm z k = expTerm (1 * z) k by rw [OrderedFieldFacts.one_mul], expTerm_mul, oddCoeff]
  constructive_ring

/-- The odd part of exp's partial sums is z times a power sum whose coefficients are at or above 0. -/
theorem expSum_sub_neg (z : Rat) (N : Nat) :
    expSum z (N + 1) - expSum (-z) (N + 1) = z * rsum (fun k => oddCoeff (k + 1) * z ^ k) N := by
  rw [expSum_eq_rsum, expSum_eq_rsum, ← rsum_sub, rsum_shift, ← rsum_mul]
  have h0 : expTerm z 0 - expTerm (-z) 0 = 0 := by simp only [expTerm]; constructive_ring
  rw [h0]
  rw [rsum_congr N (g := fun k => z * (oddCoeff (k + 1) * z ^ k)) (fun k _ => by
    rw [expTerm_sub_neg, view_as_power_with_one_factor_split_off]; constructive_ring)]
  constructive_ring

/-- Division-free form at the partial sums: y · (odd part at x) ≤ x · (odd part at y), for 0 ≤ x ≤ y. -/
theorem odd_part_cross_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (N : Nat) :
    y * (expSum x (N + 1) - expSum (-x) (N + 1)) ≤ x * (expSum y (N + 1) - expSum (-y) (N + 1)) := by
  rw [expSum_sub_neg, expSum_sub_neg]
  have hm := yield_power_sum_monotone_in_argument_for_nonnegative_coefficients (fun k => oddCoeff (k + 1))
    (fun k => oddCoeff_nonneg (k + 1)) hx hxy N
  have hxy0 : 0 ≤ x * y := yield_product_keeps_sign_above_zero .weak hx (OrderedFieldFacts.le_trans hx hxy)
  have := yield_product_monotone_in_one_input .weak .second hm hxy0
  simp only [ProductInput.withFactor] at this
  generalize rsum (fun k => oddCoeff (k + 1) * x ^ k) N = P at this ⊢
  generalize rsum (fun k => oddCoeff (k + 1) * y ^ k) N = Q at this ⊢
  rw [show y * (x * P) = x * y * P by constructive_ring, show x * (y * Q) = x * y * Q by constructive_ring]
  exact this

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **sinh z** as a bracket of fractions: half of exp z minus exp (−z). -/
def sinh (z : α) : Bracket α := scale (1 / 2) (sub (exp z) (exp (-z)))

/-- At every step, sinh z has a point (1/2)(partial odd sum) for any cut far enough along. -/
theorem sinh_holds (z : α) (n : Nat) : ∃ N0, ∀ N, N0 ≤ N →
    (sinh z).Holds n ((1 / 2) * (expSum z (N + 1) - expSum (-z) (N + 1))) := by
  obtain ⟨A, hA⟩ := expSum_holds_in_exp z n
  obtain ⟨B, hB⟩ := expSum_holds_in_exp (-z) n
  exact ⟨A + B, fun N hN => scale_holds _ (sub_holds (hA _ (by constructive_linarith)) (hB _ (by constructive_linarith)))⟩

end Generic

/-- **sinh(z)/z rises, division-free**: for 0 ≤ x ≤ y, y · sinh x ≤ x · sinh y. -/
theorem sinh_cross_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : scale y (sinh x) ≤ scale x (sinh y) := by
  apply le_of_points
  intro n
  obtain ⟨A, hA⟩ := sinh_holds x n
  obtain ⟨B, hB⟩ := sinh_holds y n
  refine ⟨_, _, scale_holds y (hA (A + B) (by constructive_linarith)), scale_holds x (hB (A + B) (by constructive_linarith)), ?_⟩
  have := odd_part_cross_le hx hxy (A + B)
  generalize expSum x (A + B + 1) - expSum (-x) (A + B + 1) = P at this ⊢
  generalize expSum y (A + B + 1) - expSum (-y) (A + B + 1) = Q at this ⊢
  constructive_linarith

/-- **sinh(z)/z rises** (rung 5): for 0 < x ≤ y, sinh x / x ≤ sinh y / y. -/
theorem sinh_over_argument_monotone {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) :
    scale x⁻¹ (sinh x) ≤ scale y⁻¹ (sinh y) := by
  apply le_of_points
  intro n
  obtain ⟨A, hA⟩ := sinh_holds x n
  obtain ⟨B, hB⟩ := sinh_holds y n
  refine ⟨_, _, scale_holds x⁻¹ (hA (A + B) (by constructive_linarith)), scale_holds y⁻¹ (hB (A + B) (by constructive_linarith)), ?_⟩
  have hc := odd_part_cross_le (OrderedFieldFacts.le_of_lt hx) hxy (A + B)
  generalize expSum x (A + B + 1) - expSum (-x) (A + B + 1) = P at hc ⊢
  generalize expSum y (A + B + 1) - expSum (-y) (A + B + 1) = Q at hc ⊢
  have hy : 0 < y := OrderedFieldFacts.lt_of_lt_of_le hx hxy
  have hxi : x * x⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hx)
  have hyi : y * y⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hy)
  have hw : 0 ≤ (1 / 2) * (x⁻¹ * y⁻¹) :=
    yield_product_keeps_sign_above_zero .weak (by constructive_linarith)
      (yield_product_keeps_sign_above_zero .weak (inv_nonneg_of_pos hx) (inv_nonneg_of_pos hy))
  have hm := yield_product_monotone_in_one_input .weak .second hc hw
  simp only [ProductInput.withFactor] at hm
  have e1 : (1 / 2) * (x⁻¹ * y⁻¹) * (y * P) = x⁻¹ * ((1 / 2) * P) := by
    rw [show (1 / 2) * (x⁻¹ * y⁻¹) * (y * P) = x⁻¹ * ((1 / 2) * P) * (y * y⁻¹) by constructive_ring, hyi]; constructive_ring
  have e2 : (1 / 2) * (x⁻¹ * y⁻¹) * (x * Q) = y⁻¹ * ((1 / 2) * Q) := by
    rw [show (1 / 2) * (x⁻¹ * y⁻¹) * (x * Q) = y⁻¹ * ((1 / 2) * Q) * (x * x⁻¹) by constructive_ring, hxi]; constructive_ring
  rw [e1, e2] at hm; exact hm

end Moves.Limits.SinhOverArgument
