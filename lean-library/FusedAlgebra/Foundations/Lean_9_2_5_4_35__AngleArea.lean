/-
# The angle as an area: the area under 1/(1 + s²) is Gregory's sum (9.2.5.4.35)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_35__angle-area/

  The route to Γ(1/2)² = π, step 1 of 5: the volume under the bell
  e^(−(x² + y²)) over a quarter of the floor, measured by a grid (Γ(1/2)²/4) and by wedges along the rays y = s·x
  (half the angle, π/4). This step makes the angle an area.

  The picture: the height 1/(1 + s²) is squeezed between the polynomials 1 − s² + s⁴ − … with an even number of
  terms (below) and an odd number (above), because 1/(1 + s²) minus the first n terms is (−s²)ⁿ/(1 + s²). The area
  under each polynomial from 0 to x is exact, Gregory's partial sum x − x³/3 + x⁵/5 − …, so the area under
  1/(1 + s²) sits between Gregory's even and odd sums for every n: it is Gregory's sum, arctan x, for 0 ≤ x ≤ 1.
  One argument for the whole range, x = 1 included.

  Known math: ∫₀ˣ ds/(1 + s²) = arctan x = x − x³/3 + x⁵/5 − … (Gregory 1671, Madhava earlier). Mathlib:
  `integral_one_div_one_add_sq`, `Real.hasSum_arctan`. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_15__IntegralRules
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi

namespace Moves.Limits.AngleArea

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.ArctanAngle
open PiCircle Moves Moves.Limits.PiNumber

/-! ## The height 1/(1 + s²) -/

section Generic
open Lean.Grind

/-- **The angle rate** 1/(1 + s²): how fast the angle of 1 + is turns as s moves. In any field (Dec 18, 2026,
    docs/CHOICE-FREE.md). -/
def angleRate {α : Type} [Field α] (s : α) : α := (1 + s * s)⁻¹

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem two_mul_le_one_add_sq (x : α) : 2 * x ≤ 1 + x * x := by
  have := Moves.Missing.sq_nonneg (x - 1); constructive_linarith

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-- For 0 ≤ x, x/(1 + x²) ≤ 1/2. -/
theorem mul_angleRate_le_half {x : α} (_hx : 0 ≤ x) : x * angleRate x ≤ 1 / 2 := by
  obtain ⟨hp, _, hi⟩ := inv_one_add_sq x
  have h2 := two_mul_le_one_add_sq x
  have := yield_product_monotone_in_one_input .weak .first h2 (yield_weak_bound_from_strict_bound hp)
  simp only [ProductInput.withFactor, Strictness.bound] at this
  unfold angleRate; constructive_linarith

/-- **Slope bound of the angle rate**: on [a, b] with 0 ≤ a, 1/(1 + s²) changes by at most the distance. -/
theorem angleRate_slope {a b : α} (ha : 0 ≤ a) : SlopeBound angleRate a b 1 := by
  intro x y hx hxy _
  have hx0 : 0 ≤ x := by constructive_linarith
  have hy0 : 0 ≤ y := by constructive_linarith
  obtain ⟨hu, hu1, hPu⟩ := inv_one_add_sq x
  obtain ⟨hv, hv1, hQv⟩ := inv_one_add_sq y
  have hxu := mul_angleRate_le_half hx0
  have hyv := mul_angleRate_le_half hy0
  unfold angleRate at hxu hyv ⊢
  -- u − v = (y − x)(y + x)·u·v
  have e : (1 + x * x)⁻¹ - (1 + y * y)⁻¹ = (y - x) * ((x * (1 + x * x)⁻¹) * (1 + y * y)⁻¹ +
      (y * (1 + y * y)⁻¹) * (1 + x * x)⁻¹) := by
    have h1 : (1 + y * y) * (1 + y * y)⁻¹ * (1 + x * x)⁻¹ = 1 * (1 + x * x)⁻¹ := by rw [hQv]
    have h2 : (1 + x * x) * (1 + x * x)⁻¹ * (1 + y * y)⁻¹ = 1 * (1 + y * y)⁻¹ := by rw [hPu]
    constructive_linarith
  have k1 := yield_product_monotone_in_one_input .weak .first hxu (yield_weak_bound_from_strict_bound hv)
  have k2 := yield_product_monotone_in_one_input .weak .first hyv (yield_weak_bound_from_strict_bound hu)
  simp only [ProductInput.withFactor, Strictness.bound] at k1 k2
  have hs0 : 0 ≤ (x * (1 + x * x)⁻¹) * (1 + y * y)⁻¹ + (y * (1 + y * y)⁻¹) * (1 + x * x)⁻¹ := by
    have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hx0
      (yield_weak_bound_from_strict_bound hu)) (yield_weak_bound_from_strict_bound hv)
    have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hy0
      (yield_weak_bound_from_strict_bound hv)) (yield_weak_bound_from_strict_bound hu)
    constructive_linarith
  have hs1 : (x * (1 + x * x)⁻¹) * (1 + y * y)⁻¹ + (y * (1 + y * y)⁻¹) * (1 + x * x)⁻¹ ≤ 1 := by constructive_linarith
  have hh : 0 ≤ y - x := by constructive_linarith
  have m0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hh hs0
  have m1 := yield_product_monotone_in_one_input .weak .second hs1 hh
  simp only [ProductInput.withFactor, Strictness.bound] at m1
  constructor <;> constructive_linarith

end Generic

/-! ## Gregory's polynomials 1 − s² + s⁴ − … -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-- Powers spread no faster than their exponent on [0, 1]: 0 ≤ yᵏ − xᵏ ≤ k (y − x). -/
theorem pow_spread {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∀ k : Nat, 0 ≤ y ^ k - x ^ k ∧ y ^ k - x ^ k ≤ (k : α) * (y - x)
  | 0 => by
    rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero, Lean.Grind.Semiring.natCast_zero]
    constructor <;> constructive_linarith
  | k + 1 => by
    obtain ⟨lo, hi⟩ := pow_spread hx hxy hy k
    have hxk : 0 ≤ x ^ k := yield_product_keeps_sign_above_zero_power .weak hx
    have hxk1 : x ^ k ≤ 1 := by
      have := FractionPowers.pow_le_pow_of_le hx (show x ≤ 1 by constructive_linarith) k
      rw [show (1 : α) ^ k = 1 from Lean.Grind.Semiring.one_pow k] at this; exact this
    have hy0 : 0 ≤ y := by constructive_linarith
    have hh : 0 ≤ y - x := by constructive_linarith
    have e : y ^ (k + 1) - x ^ (k + 1) = y * (y ^ k - x ^ k) + x ^ k * (y - x) := by
      rw [view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]; constructive_linarith
    have m1 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hy0 lo
    have m2 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hxk hh
    have m3 := yield_product_monotone_in_one_input .weak .second hi hy0
    have m4 := yield_product_monotone_in_one_input .weak .first hy (yield_product_keeps_sign_above_zero .weak
      (OrderedFieldFacts.natCast_nonneg (a := k)) hh)
    have m5 := yield_product_monotone_in_one_input .weak .first hxk1 hh
    simp only [ProductInput.withFactor, Strictness.bound] at m3 m4 m5
    rw [e, Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]; constructor <;> constructive_linarith

-- `neg_one_pow_cases`: same statement as `Moves.Limits.ArctanAngle.neg_one_pow_cases`, kept there (one proof per fact, Dec 17, 2026).

/-- A signed term ±d with |d| ≤ D stays within ±D. -/
theorem signed_within {d D : α} (n : Nat) (h1 : -D ≤ d) (h2 : d ≤ D) :
    -D ≤ ((-1 : α)) ^ n * d ∧ ((-1 : α)) ^ n * d ≤ D := by
  rcases Moves.Limits.ArctanAngle.neg_one_pow_cases (α := α) n with h | h <;> rw [h] <;> constructor <;> constructive_linarith

/-- **Slope bound of Gregory's polynomial** on [0, x], x ≤ 1: the first n terms change by at most n² times the
    distance. -/
theorem geoAlt_slope {x : α} (hx1 : x ≤ 1) (n : Nat) :
    SlopeBound (fun s => geoAlt s n) 0 x ((n : α) * (n : α)) := by
  intro a b ha hab hb
  induction n with
  | zero =>
    show (0 : α) - 0 ≤ ((0 : Nat) : α) * ((0 : Nat) : α) * (b - a) ∧ (0 : α) - 0 ≤ ((0 : Nat) : α) * ((0 : Nat) : α) * (b - a)
    rw [Lean.Grind.Semiring.natCast_zero]; constructor <;> constructive_linarith
  | succ n ih =>
    obtain ⟨lo, hi⟩ := pow_spread ha hab (show b ≤ 1 by constructive_linarith) (2 * n)
    have hh : 0 ≤ b - a := by constructive_linarith
    have hk : ((2 * n : Nat) : α) * (b - a) ≤ (2 * (n : α) + 1) * (b - a) :=
      yield_product_monotone_in_one_input .weak .first (show ((2 * n : Nat) : α) ≤ 2 * (n : α) + 1 by
        rw [Lean.Grind.Semiring.natCast_mul, show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm]; constructive_linarith) hh
    obtain ⟨s1, s2⟩ := signed_within (D := (2 * (n : α) + 1) * (b - a)) n (by constructive_linarith) (show b ^ (2 * n) - a ^ (2 * n) ≤
      (2 * (n : α) + 1) * (b - a) by constructive_linarith)
    simp only [geoAlt]
    rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
    have e : (((n : α) + 1) * ((n : α) + 1)) * (b - a) =
        ((n : α) * (n : α)) * (b - a) + (2 * (n : α) + 1) * (b - a) := by constructive_linarith
    have e2 : ((-1 : α)) ^ n * b ^ (2 * n) - ((-1 : α)) ^ n * a ^ (2 * n) =
        ((-1 : α)) ^ n * (b ^ (2 * n) - a ^ (2 * n)) := by constructive_linarith
    rw [e]; constructor <;> constructive_linarith

end Generic

section GenericGreg
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-- **Gregory's sum climbs like Gregory's polynomial**: over [x, y] in [0, 1], the first n terms of Gregory's sum
    rise by the polynomial's height at x times y − x, give or take n²(y − x)². -/
theorem greg_climbs_like_geoAlt {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : Nat) :
    greg y n - greg x n - geoAlt x n * (y - x) ≤ ((n : α) * (n : α)) * (y - x) * (y - x) ∧
      -(((n : α) * (n : α)) * (y - x) * (y - x)) ≤ greg y n - greg x n - geoAlt x n * (y - x) := by
  induction n with
  | zero =>
    simp only [greg, geoAlt]
    rw [Lean.Grind.Semiring.natCast_zero]; constructor <;> constructive_linarith
  | succ n ih =>
    obtain ⟨g1, g2⟩ := gt_step_between hx hxy n
    obtain ⟨_, hi⟩ := pow_spread hx hxy hy (2 * n)
    have hh : 0 ≤ y - x := by constructive_linarith
    have hhh : 0 ≤ (y - x) * (y - x) := yield_product_keeps_sign_above_zero .weak hh hh
    -- the new term's error d = gt y n − gt x n − x²ⁿ (y − x) is in [0, (y²ⁿ − x²ⁿ)(y − x)] ⊂ [0, (2n + 1)(y − x)²]
    have hd2 : y ^ (2 * n) * (y - x) - x ^ (2 * n) * (y - x) ≤ (2 * (n : α) + 1) * ((y - x) * (y - x)) := by
      have := yield_product_monotone_in_one_input .weak .first (show y ^ (2 * n) - x ^ (2 * n) ≤
        (2 * (n : α) + 1) * (y - x) by
          have := yield_product_monotone_in_one_input .weak .first (show ((2 * n : Nat) : α) ≤ 2 * (n : α) + 1 by
            rw [Lean.Grind.Semiring.natCast_mul, show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm]; constructive_linarith) hh
          simp only [ProductInput.withFactor, Strictness.bound] at this; constructive_linarith) hh
      simp only [ProductInput.withFactor, Strictness.bound] at this; constructive_linarith
    obtain ⟨s1, s2⟩ := signed_within (D := (2 * (n : α) + 1) * ((y - x) * (y - x))) n
      (d := gt y n - gt x n - x ^ (2 * n) * (y - x)) (by constructive_linarith) (by constructive_linarith)
    simp only [greg, geoAlt]
    have e : (((n : α) + 1) * ((n : α) + 1)) * (y - x) * (y - x) =
        ((n : α) * (n : α)) * (y - x) * (y - x) + (2 * (n : α) + 1) * ((y - x) * (y - x)) := by constructive_linarith
    have e2 : greg y n + (-1) ^ n * gt y n - (greg x n + (-1) ^ n * gt x n) -
        (geoAlt x n + (-1) ^ n * x ^ (2 * n)) * (y - x) = (greg y n - greg x n - geoAlt x n * (y - x)) +
          ((-1 : α)) ^ n * (gt y n - gt x n - x ^ (2 * n) * (y - x)) := by constructive_linarith
    rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one, e2, e]
    constructor <;> constructive_linarith

/-- **The area under Gregory's polynomial** from 0 to x (x ≤ 1) is Gregory's partial sum. -/
theorem area_under_geoAlt {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) :
    areaUnder (fun s => geoAlt s n) 0 x ((n : α) * (n : α)) h0
      (yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (a := n)) (OrderedFieldFacts.natCast_nonneg (a := n)))
      (geoAlt_slope h1 n) ≈ ofRat (greg x n) := by
  have h := yield_area_equal_by_antiderivative_of_fraction_curve h0
    (yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (a := n)) (OrderedFieldFacts.natCast_nonneg (a := n)))
    (geoAlt_slope h1 n) (fun s => greg s n)
    (yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (a := n)) (OrderedFieldFacts.natCast_nonneg (a := n)))
    (fun a b ha hab hb => greg_climbs_like_geoAlt ha hab (by constructive_linarith) n)
  rw [greg_zero] at h
  rwa [show greg x n - 0 = greg x n by constructive_linarith] at h

end GenericGreg

/-! ## The squeeze -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-- 1/(1 + s²) minus the first n terms of 1 − s² + s⁴ − … is (−1)ⁿ s²ⁿ/(1 + s²). -/
theorem angleRate_sub_geoAlt (s : α) (n : Nat) :
    angleRate s - geoAlt s n = ((-1 : α)) ^ n * s ^ (2 * n) * angleRate s := by
  obtain ⟨_, _, hi⟩ := inv_one_add_sq s
  have hm := geoAlt_mul s n
  unfold angleRate
  -- multiply out by (1 + s²)⁻¹
  have e : geoAlt s n = (1 + s * s)⁻¹ * ((1 + s * s) * geoAlt s n) := by
    have h1 : (1 + s * s) * (1 + s * s)⁻¹ * geoAlt s n = 1 * geoAlt s n := by rw [hi]
    constructive_linarith
  rw [e, hm]; constructive_linarith

theorem geoAlt_even_le {s : α} (m : Nat) : geoAlt s (2 * m) ≤ angleRate s := by
  have e := angleRate_sub_geoAlt s (2 * m)
  rw [neg_one_pow_even] at e
  obtain ⟨hp, _, _⟩ := inv_one_add_sq s
  have hpow : 0 ≤ s ^ (2 * (2 * m)) := by
    rw [show 2 * (2 * m) = 2 * m + 2 * m by constructive_linarith, Lean.Grind.Semiring.pow_add]
    exact Moves.Missing.sq_nonneg (s ^ (2 * m))
  have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hpow (yield_weak_bound_from_strict_bound hp)
  unfold angleRate at e this ⊢; constructive_linarith

theorem angleRate_le_geoAlt_odd {s : α} (m : Nat) : angleRate s ≤ geoAlt s (2 * m + 1) := by
  have e := angleRate_sub_geoAlt s (2 * m + 1)
  rw [neg_one_pow_odd] at e
  obtain ⟨hp, _, _⟩ := inv_one_add_sq s
  have hpow : 0 ≤ s ^ (2 * (2 * m + 1)) := by
    rw [show 2 * (2 * m + 1) = (2 * m + 1) + (2 * m + 1) by constructive_linarith, Lean.Grind.Semiring.pow_add]
    exact Moves.Missing.sq_nonneg (s ^ (2 * m + 1))
  have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hpow (yield_weak_bound_from_strict_bound hp)
  unfold angleRate at e this ⊢; constructive_linarith

end Generic

section GenericNumber
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-! ## Gregory's sum as one number -/

/-- **Gregory's sum as a number** (arctan x, for 0 ≤ x ≤ 1): even sums below, odd sums above. -/
def gregory (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Bracket α where
  lo n := greg x (2 * n)
  hi n := greg x (2 * n + 1)
  lo_le_hi n := greg_odd_above x h0 n
  lo_up n := by
    have := greg_even_up x h0 h1 n
    rw [show 2 * (n + 1) = 2 * n + 2 from rfl]; exact this
  hi_down n := by
    have := greg_odd_down x h0 h1 n
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 from rfl]; exact this
  narrows ε hε := by
    let N := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove ε⁻¹
    have hN : ε⁻¹ ≤ (N : α) := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _
    have hεN : 1 ≤ ε * (N : α) := by
      have := yield_product_monotone_in_one_input .weak .second hN (yield_weak_bound_from_strict_bound hε)
      simp only [ProductInput.withFactor, Strictness.bound] at this
      have hm : ε * ε⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by constructive_linarith)
      constructive_linarith
    refine ⟨N, ?_⟩
    have hg := gt_mul_le_one h0 h1 (2 * N)
    have he := greg_even_succ x N
    have hc : ((2 * (2 * N) + 1 : Nat) : α) = 4 * (N : α) + 1 := by
      rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul, Lean.Grind.Semiring.natCast_mul, show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm, Lean.Grind.Semiring.natCast_one]
      constructive_linarith
    rw [hc] at hg
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := N)
    have hgt := gt_nonneg x h0 (2 * N)
    apply OrderedFieldFacts.le_of_lt_imp_false
    intro h
    have hlt : ε < gt x (2 * N) := by constructive_linarith
    have := yield_product_monotone_in_one_input .strict .first hlt (show (0 : α) < 4 * (N : α) + 1 by constructive_linarith)
    have h3 : 0 ≤ ε * (3 * (N : α) + 1) := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hε) (by constructive_linarith)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    constructive_linarith

/-- **The angle as an area**: for 0 ≤ x ≤ 1, the area under 1/(1 + s²) from 0 to x is Gregory's sum at x,
    arctan x. The height is squeezed between Gregory's polynomials with an even and an odd number of terms, whose
    areas are Gregory's even and odd partial sums. Mathlib: `integral_one_div_one_add_sq`. -/
theorem area_under_angle_rate_equal_gregory_sum {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    areaUnder angleRate 0 x 1 h0 (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (angleRate_slope (OrderedFieldFacts.le_refl)) ≈ gregory x h0 h1 := by
  have hnn : ∀ n : Nat, (0 : α) ≤ (n : α) * (n : α) := fun n =>
    yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (a := n)) (OrderedFieldFacts.natCast_nonneg (a := n))
  constructor
  · intro n
    have hm := yield_area_monotone_in_curve_of_fraction_curves h0 (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (hnn (2 * n + 1))
      (angleRate_slope (OrderedFieldFacts.le_refl)) (geoAlt_slope h1 (2 * n + 1)) (fun s _ _ => angleRate_le_geoAlt_odd n)
    have ha := (area_under_geoAlt h0 h1 (2 * n + 1)).1
    exact (le_trans hm ha) n
  · intro n
    have hm := yield_area_monotone_in_curve_of_fraction_curves h0 (hnn (2 * n)) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
      (geoAlt_slope h1 (2 * n)) (angleRate_slope (OrderedFieldFacts.le_refl)) (fun s _ _ => geoAlt_even_le n)
    have ha := (area_under_geoAlt h0 h1 (2 * n)).2
    exact (le_trans ha hm) n

end GenericNumber

end Moves.Limits.AngleArea
