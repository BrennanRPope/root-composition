import FusedAlgebra.Foundations.Lean_9_2_5_4_30__PowerOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_20__ChainRule
import FusedAlgebra.Foundations.Lean_9_2_5_4_6__Log

/-!
# log as the area under 1/x (page 9.2.5.4.31)

Brennan, Dec 14, 2026: "Build area log". The second step toward t^s for every number s (page 9.2.5.4.30): log t
read as the area under 1/x from 1 to t, shown equal to the series log of page 9.2.5.4.6, so there is still one log.

* **Area log equals series log.** For fractions 0 < a ≤ b, the area under 1/x from a to b (left sums, page
  9.2.5.4.14) equals log b − log a as numbers (`yield_area_under_reciprocal_equal_log_rise`). The proof is global, one
  argument for every a and b: the series' partial sums, read along z = (x − 1)/(x + 1) by the chain rule (page
  9.2.5.4.20), rise at the rate (1 − z^(2K))/x, which squeezes onto 1/x as K grows.
* **Scaling.** The area under 1/x from c·a to c·b equals the area from a to b
  (`yield_equal_area_under_reciprocal_by_scaling_both_ends`): the left sums agree box for box.
* **log(x·y) = log x + log y** for fractions x, y > 0 (`yield_log_of_product_equal_sum_of_logs`), from scaling
  and log 1 = 0.

Brennan, Dec 14, 2026, on this route: "The more geometric proofs, the better." The next steps take the geometric
route wherever there is a choice.

Open, the next step: e^(log t) = t, so t^1 = t. Then Γ's integral for any s.

Fields rule (Brennan, Dec 13, 2026): none of these fits as a field. Each is a fact about two numbers or two areas, not
a fact one object carries.

Known math: ln t = ∫₁ᵗ dx/x is the textbook definition, with ln(xy) = ln x + ln y from the substitution x ↦ cx.
Mathlib: `integral_inv_of_pos`, `integral_one_div_of_pos`, `intervalIntegral.integral_comp_mul_left`,
`Real.log_mul`. Ours: on brackets of fractions, in core Lean, no `sorry`.

Choice (Dec 18, 2026, docs/CHOICE-FREE.md): the pieces that need only fractions (the rate sums, the closed form,
z's rate, the larger square, left sums against a rise, 1/x's slope, the area under 1/x and its scaling, and the
bracket bookkeeping) are stated over any ordered field and proved without `Classical.choice`; the steps through the
series log (page 9.2.5.4.6) and the second-order rises (page 9.2.5.4.18) stay at `Rat` until those pages move, with
their `grind` and `omega` steps replaced by choice-free ones.
-/

-- To move to OrderedFieldFacts
/-! ## A larger positive number has a smaller inverse (to move to OrderedFieldFacts)

  The ordered-field form of `Moves.Limits.ToInfinity.inv_le_inv_of_le` (page 9.2.5.4.17, still at `Rat`), read off
  `OrderedFieldFacts.one_div_le_one_div`; once page 9.2.5.4.17 moves, that one can become this. -/

namespace OrderedFieldFacts

set_option linter.unusedSectionVars false

section InvFacts
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem inv_le_inv_of_le {p q : α} (hp : 0 < p) (h : p ≤ q) : q⁻¹ ≤ p⁻¹ := by
  have := one_div_le_one_div hp h
  rwa [div_def, div_def, one_mul, one_mul] at this

end InvFacts

end OrderedFieldFacts

namespace Moves.Limits.AreaLog

set_option linter.unusedSectionVars false

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule
open Moves.Limits.LogAll Moves.Limits.ToInfinity CircleOp.E Moves

/-! ## Powers on [−X, X] -/

-- `one_pow_rat`: same statement as `Moves.Limits.GammaTFormToInfinity.one_pow_rat`, kept there (one proof per fact, Dec 17, 2026).

/-- tⁿ stays within Xⁿ of 0 on [−X, X]. -/
theorem pow_within {X : Rat} : ∀ n : Nat, BoundedBy (fun t => t ^ n) (-X) X (X ^ n)
  | 0 => fun t _ _ => by
    show -(X ^ 0) ≤ t ^ 0 ∧ t ^ 0 ≤ X ^ 0
    rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; constructor <;> constructive_linarith
  | n + 1 => fun t ht htX => by
    have h := pow_within n t ht htX
    have m := mul_within h (show -X ≤ t ∧ t ≤ X from ⟨ht, htX⟩)
    show -(X ^ (n + 1)) ≤ t ^ (n + 1) ∧ t ^ (n + 1) ≤ X ^ (n + 1)
    rw [view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]; exact m

/-- t^(n+1) rises like (n + 1) · tⁿ on [−X, X], to second order (page 9.2.5.4.18 has [0, X]). -/
theorem close_pow_sym {X : Rat} (hX : 0 ≤ X) :
    ∀ n : Nat, CloseAntiderivative (fun t => t ^ (n + 1)) (fun t => ((n : Rat) + 1) * t ^ n) (-X) X
  | 0 => by
    obtain ⟨M, hM, h⟩ := close_id (-X) X
    refine close_congr (f := fun _ => 1) ⟨M, hM, fun x y hx hxy hy => ?_⟩ (fun t _ _ => ?_)
    · have := h x y hx hxy hy
      simp only [view_as_power_with_one_factor_split_off, OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul]
        at this ⊢
      exact this
    · show (1 : Rat) = (((0 : Nat) : Rat) + 1) * t ^ 0
      rw [OrderedFieldFacts.pow_zero, Lean.Grind.Semiring.natCast_zero]; constructive_ring
  | n + 1 => by
    have hc := close_pow_sym hX n
    have hn : (0 : Rat) ≤ (n : Rat) + 1 := by
      have := OrderedFieldFacts.natCast_nonneg (a := n) (α := Rat); constructive_linarith
    have hBf : BoundedBy (fun t => ((n : Rat) + 1) * t ^ n) (-X) X (((n : Rat) + 1) * X ^ n) := fun t ht htX =>
      mul_within (show -((n : Rat) + 1) ≤ (n : Rat) + 1 ∧ (n : Rat) + 1 ≤ (n : Rat) + 1 by
        constructor <;> constructive_linarith)
        (pow_within n t ht htX)
    have p := yield_close_antiderivative_of_product hc (close_id (-X) X) (pow_within (n + 1)) hBf
      (BG := X) (fun t ht htX => ⟨ht, htX⟩) (slope_id (-X) X) (OrderedFieldFacts.pow_nonneg hX)
      (yield_product_keeps_sign_above_zero .weak hn (OrderedFieldFacts.pow_nonneg hX)) hX (by decide +kernel)
    have e : (fun t : Rat => t ^ (n + 1) * t) = (fun t => t ^ (n + 1 + 1)) :=
      funext fun t => (view_as_power_with_one_factor_split_off t (n + 1)).symm
    rw [e] at p
    refine close_congr p (fun t _ _ => ?_)
    simp only [view_as_power_with_one_factor_split_off]
    rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]; constructive_ring

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- (z²)ʲ = z^(2j). -/
theorem sq_pow (z : α) : ∀ j : Nat, (z * z) ^ j = z ^ (2 * j)
  | 0 => by rw [Nat.mul_zero, OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]
  | j + 1 => by
    rw [view_as_power_with_one_factor_split_off, sq_pow z j, show 2 * (j + 1) = 2 * j + 1 + 1 by constructive_linarith,
      view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]; constructive_ring

/-! ## The rate of log's partial sums -/

/-- **The rate of the first K terms of log's series, in z**: 2 + 2z² + 2z⁴ + … (K terms). Each term
    2 z^(2j+1)/(2j + 1) rises at 2 z^(2j). -/
def atRateSum (z : α) : Nat → α
  | 0 => 0
  | K + 1 => atRateSum z K + 2 * (z * z) ^ K

end Generic

/-- The first K terms of log's series rise like `atRateSum`, to second order, for z in [−X, X]. -/
theorem close_atSum {X : Rat} (hX : 0 ≤ X) :
    ∀ K : Nat, CloseAntiderivative (fun z => atSum z K) (fun z => atRateSum z K) (-X) X
  | 0 => ⟨0, OrderedFieldFacts.le_refl, fun x y _ hxy _ => by
      simp only [atSum, atRateSum]; constructor <;> constructive_linarith⟩
  | K + 1 => by
    have hk := OrderedFieldFacts.natCast_nonneg (a := K) (α := Rat)
    have hp0 : (0 : Rat) < 2 * (K : Rat) + 1 := by constructive_linarith
    have hinv := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp0)
    have hm : (2 * (K : Rat) + 1) * (2 * (K : Rat) + 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hp0)
    have hs := close_scale (2 * (2 * (K : Rat) + 1)⁻¹) (by constructive_linarith) (close_pow_sym hX (2 * K))
    have ha := close_add (close_atSum hX K) hs
    have eF : (fun t => atSum t K + 2 * (2 * (K : Rat) + 1)⁻¹ * t ^ (2 * K + 1)) = (fun z => atSum z (K + 1)) := by
      funext z; simp only [atSum, atTerm]; rw [view_as_power_with_one_factor_split_off, ← sq_pow]; constructive_ring
    rw [eF] at ha
    refine close_congr ha (fun t _ _ => ?_)
    show atRateSum t K + 2 * (2 * (K : Rat) + 1)⁻¹ * ((((2 * K : Nat) : Rat) + 1) * t ^ (2 * K)) =
      atRateSum t (K + 1)
    simp only [atRateSum]; rw [sq_pow]
    have c : ((2 * K : Nat) : Rat) = 2 * (K : Rat) := by
      rw [OrderedFieldFacts.natCast_mul, ← Lean.Grind.Semiring.ofNat_eq_natCast 2]
    rw [c]
    have e : 2 * (2 * (K : Rat) + 1)⁻¹ * ((2 * (K : Rat) + 1) * t ^ (2 * K)) =
        2 * t ^ (2 * K) * ((2 * (K : Rat) + 1) * (2 * (K : Rat) + 1)⁻¹) := by constructive_ring
    rw [e, hm]; constructive_ring

/-- Each rate term 2 (z²)ʲ is in [0, 2] for z in [−1, 1], so K terms stay within 2K. -/
theorem atRateSum_within : ∀ K : Nat, BoundedBy (fun z => atRateSum z K) (-1) 1 (2 * (K : Rat))
  | 0 => fun t _ _ => by
    simp only [atRateSum]; rw [Lean.Grind.Semiring.natCast_zero]; constructor <;> constructive_linarith
  | K + 1 => fun t ht ht1 => by
    have ih : -(2 * (K : Rat)) ≤ atRateSum t K ∧ atRateSum t K ≤ 2 * (K : Rat) := atRateSum_within K t ht ht1
    have hp : -(1 ^ (2 * K)) ≤ t ^ (2 * K) ∧ t ^ (2 * K) ≤ (1 : Rat) ^ (2 * K) := pow_within (X := 1) (2 * K) t ht ht1
    have h0 : 0 ≤ (t * t) ^ K := OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg t)
    rw [Moves.Limits.GammaTFormToInfinity.one_pow_rat, ← sq_pow] at hp
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hp1, hp2⟩ := hp
    show -(2 * ((K + 1 : Nat) : Rat)) ≤ atRateSum t (K + 1) ∧ atRateSum t (K + 1) ≤ 2 * ((K + 1 : Nat) : Rat)
    simp only [atRateSum]; rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    constructor <;> constructive_linarith

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The closed form: (2 + 2z² + … + 2z^(2K−2)) · (1 − z²) = 2 (1 − z^(2K)). -/
theorem atRateSum_mul (z : α) : ∀ K : Nat, atRateSum z K * (1 - z * z) = 2 * (1 - (z * z) ^ K)
  | 0 => by simp only [atRateSum, OrderedFieldFacts.pow_zero]; constructive_ring
  | K + 1 => by
    have ih := atRateSum_mul z K
    simp only [atRateSum]; rw [view_as_power_with_one_factor_split_off]; constructive_linarith

/-! ## z = (x − 1)/(x + 1) as a curve in x -/

/-- A product of two fractions in [0, 1] is in [0, 1]. -/
theorem mul_unit {p q : α} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ p * q ∧ p * q ≤ 1 := by
  have m : p * q ≤ 1 * q := OrderedFieldFacts.mul_le_mul_of_nonneg_right hp1 hq0
  exact ⟨OrderedFieldFacts.mul_nonneg hp0 hq0, by constructive_linarith⟩

theorem inv_succ_facts {x : α} (hx : 0 ≤ x) : 0 < (x + 1)⁻¹ ∧ (x + 1)⁻¹ ≤ 1 ∧ (x + 1) * (x + 1)⁻¹ = 1 := by
  have h1 : (0 : α) < x + 1 := by constructive_linarith
  have hp := OrderedFieldFacts.inv_pos_of_pos h1
  have hm : (x + 1) * (x + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt h1)
  have := OrderedFieldFacts.mul_nonneg hx (OrderedFieldFacts.le_of_lt hp)
  exact ⟨hp, by constructive_linarith, hm⟩

/-- The rate at which z = (x − 1)/(x + 1) rises: 2/(x + 1)². -/
def zRate (x : α) : α := 2 * ((x + 1)⁻¹ * (x + 1)⁻¹)

end Generic

/-- z's rise from x to y is 2 (y − x)/((x + 1)(y + 1)). -/
theorem zOf_rise {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    zOf y - zOf x = 2 * ((x + 1)⁻¹ * (y + 1)⁻¹) * (y - x) := by
  obtain ⟨_, _, hu⟩ := inv_succ_facts hx
  obtain ⟨_, _, hv⟩ := inv_succ_facts hy
  have h1 : (x + 1)⁻¹ * ((y + 1) * (y + 1)⁻¹) = (x + 1)⁻¹ := by rw [hv, OrderedFieldFacts.mul_one]
  have h2 : (y + 1)⁻¹ * ((x + 1) * (x + 1)⁻¹) = (y + 1)⁻¹ := by rw [hu, OrderedFieldFacts.mul_one]
  unfold zOf; constructive_linarith

theorem rises_zOf {a b : Rat} (ha : 0 ≤ a) : RisesOn zOf a b := fun x y hx hxy _ => by
  have r := zOf_rise (show 0 ≤ x by constructive_linarith) (show 0 ≤ y by constructive_linarith)
  obtain ⟨hu, _, _⟩ := inv_succ_facts (show 0 ≤ x by constructive_linarith)
  obtain ⟨hv, _, _⟩ := inv_succ_facts (show 0 ≤ y by constructive_linarith)
  have : 0 ≤ 2 * ((x + 1)⁻¹ * (y + 1)⁻¹) * (y - x) :=
    OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.ofNat_nonneg 2)
      (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hu) (OrderedFieldFacts.le_of_lt hv)))
      (show (0 : Rat) ≤ y - x by constructive_linarith)
  clear hu hv
  constructive_linarith

theorem slope_zOf {a b : Rat} (ha : 0 ≤ a) : SlopeBound zOf a b 2 := fun x y hx hxy _ => by
  have r := zOf_rise (show 0 ≤ x by constructive_linarith) (show 0 ≤ y by constructive_linarith)
  obtain ⟨hu, hu1, _⟩ := inv_succ_facts (show 0 ≤ x by constructive_linarith)
  obtain ⟨hv, hv1, _⟩ := inv_succ_facts (show 0 ≤ y by constructive_linarith)
  have w := mul_unit (yield_weak_bound_from_strict_bound hu) hu1 (yield_weak_bound_from_strict_bound hv) hv1
  have hd : (0 : Rat) ≤ y - x := by constructive_linarith
  have m : (x + 1)⁻¹ * (y + 1)⁻¹ * (y - x) ≤ 1 * (y - x) := OrderedFieldFacts.mul_le_mul_of_nonneg_right w.2 hd
  have m0 := OrderedFieldFacts.mul_nonneg w.1 hd
  constructor <;> constructive_linarith

theorem mapsInto_zOf {a b : Rat} (ha : 0 ≤ a) : MapsInto zOf a b (-1) 1 := fun t ht _ => by
  obtain ⟨hu, hu1, hm⟩ := inv_succ_facts (show 0 ≤ t by constructive_linarith)
  have e : zOf t = 1 - 2 * (t + 1)⁻¹ := by unfold zOf; constructive_linarith
  constructor <;> constructive_linarith

/-- z = (x − 1)/(x + 1) rises like 2/(x + 1)², to second order, on [a, b] with a ≥ 0. -/
theorem close_zOf {a b : Rat} (ha : 0 ≤ a) : CloseAntiderivative zOf zRate a b := by
  refine ⟨2, OrderedFieldFacts.ofNat_nonneg 2, fun x y hx hxy hy => ?_⟩
  have hx0 : 0 ≤ x := by constructive_linarith
  have hy0 : 0 ≤ y := by constructive_linarith
  obtain ⟨hu0, hu1, hu⟩ := inv_succ_facts hx0
  obtain ⟨hv0, hv1, hv⟩ := inv_succ_facts hy0
  have r := zOf_rise hx0 hy0
  have h1 : (x + 1)⁻¹ * ((y + 1) * (y + 1)⁻¹) = (x + 1)⁻¹ := by rw [hv, OrderedFieldFacts.mul_one]
  have h2 : (y + 1)⁻¹ * ((x + 1) * (x + 1)⁻¹) = (y + 1)⁻¹ := by rw [hu, OrderedFieldFacts.mul_one]
  have hvu : (y + 1)⁻¹ - (x + 1)⁻¹ = -((x + 1)⁻¹ * (y + 1)⁻¹ * (y - x)) := by constructive_linarith
  have e : zOf y - zOf x - zRate x * (y - x) =
      -(2 * ((x + 1)⁻¹ * ((x + 1)⁻¹ * (y + 1)⁻¹)) * ((y - x) * (y - x))) := by
    unfold zRate
    have : zOf y - zOf x - 2 * ((x + 1)⁻¹ * (x + 1)⁻¹) * (y - x) =
        2 * (x + 1)⁻¹ * (y - x) * ((y + 1)⁻¹ - (x + 1)⁻¹) := by rw [r]; constructive_ring
    rw [this, hvu]; constructive_ring
  have w1 := mul_unit (yield_weak_bound_from_strict_bound hu0) hu1 (yield_weak_bound_from_strict_bound hv0) hv1
  have w := mul_unit (yield_weak_bound_from_strict_bound hu0) hu1 w1.1 w1.2
  have hdd := Moves.Missing.sq_nonneg (y - x)
  have m : (x + 1)⁻¹ * ((x + 1)⁻¹ * (y + 1)⁻¹) * ((y - x) * (y - x)) ≤ 1 * ((y - x) * (y - x)) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right w.2 hdd
  have m0 := OrderedFieldFacts.mul_nonneg w.1 hdd
  rw [e]; clear e hvu h1 h2 r hu hv
  constructor <;> constructive_linarith

/-- **The first K terms of log's series, read along z = (x − 1)/(x + 1)**, rise like
    (2 + 2z² + …) · 2/(x + 1)², to second order, on [a, b] with a ≥ 0: the chain rule (page 9.2.5.4.20). -/
theorem close_atSum_zOf {a b : Rat} (ha : 0 ≤ a) (K : Nat) :
    CloseAntiderivative (fun x => atSum (zOf x) K) (fun x => atRateSum (zOf x) K * zRate x) a b :=
  yield_close_antiderivative_along_rising_curve (close_atSum (X := 1) (by decide) K) (close_zOf ha) (rises_zOf ha)
    (mapsInto_zOf ha) (slope_zOf ha) (atRateSum_within K) (by decide)
    (by have := OrderedFieldFacts.natCast_nonneg (a := K) (α := Rat); constructive_linarith)

/-- The rate in closed form: (2 + 2z² + …) · 2/(x + 1)² = (1 − z^(2K))/x. As K grows it closes in on 1/x. -/
theorem atRate_zOf_closed {x : Rat} (hx : 0 < x) (K : Nat) :
    atRateSum (zOf x) K * zRate x = x⁻¹ * (1 - (zOf x * zOf x) ^ K) := by
  obtain ⟨_, _, hu⟩ := inv_succ_facts (OrderedFieldFacts.le_of_lt hx)
  have hw : x * x⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel x (OrderedFieldFacts.ne_of_gt hx)
  have h1 := atRateSum_mul (zOf x) K
  have hu2 : (x + 1) * (x + 1)⁻¹ * ((x + 1) * (x + 1)⁻¹) = 1 := by rw [hu, OrderedFieldFacts.mul_one]
  have h2 : 1 - zOf x * zOf x = 4 * x * ((x + 1)⁻¹ * (x + 1)⁻¹) := by unfold zOf; constructive_linarith
  rw [h2] at h1
  unfold zRate
  have h3 : atRateSum (zOf x) K * (2 * ((x + 1)⁻¹ * (x + 1)⁻¹)) =
      atRateSum (zOf x) K * (4 * x * ((x + 1)⁻¹ * (x + 1)⁻¹)) * x⁻¹ * (1 / 2) := by
    rw [show atRateSum (zOf x) K * (4 * x * ((x + 1)⁻¹ * (x + 1)⁻¹)) * x⁻¹ * (1 / 2) =
      atRateSum (zOf x) K * (2 * ((x + 1)⁻¹ * (x + 1)⁻¹)) * (x * x⁻¹) by constructive_linarith, hw,
      OrderedFieldFacts.mul_one]
  rw [h3, h1]; constructive_linarith

/-! ## The gap between 1/x and the rate -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The larger of A² and B². For A ≤ z ≤ B, z² is at most this. -/
def sqTop (A B : α) : α := if A * A ≤ B * B then B * B else A * A

theorem sq_le_sqTop {A B z : α} (hA : A ≤ z) (hB : z ≤ B) : z * z ≤ sqTop A B := by
  have hAB : A * A ≤ sqTop A B ∧ B * B ≤ sqTop A B := by
    unfold sqTop; split
    · rename_i h; exact ⟨h, OrderedFieldFacts.le_refl⟩
    · rename_i h; exact ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le h)⟩
  obtain ⟨hAA, hBB⟩ := hAB
  by_cases hz : 0 ≤ z
  · have m1 : z * z ≤ z * B := OrderedFieldFacts.mul_le_mul_of_nonneg_left hB hz
    have m2 : z * B ≤ B * B := OrderedFieldFacts.mul_le_mul_of_nonneg_right hB (by constructive_linarith)
    constructive_linarith
  · have hz0 : z < 0 := OrderedFieldFacts.lt_of_not_le hz
    have hz' : 0 ≤ -z := by constructive_linarith
    have m1 : -z * -z ≤ -z * -A := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) hz'
    have m2 : -z * -A ≤ -A * -A :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right (by constructive_linarith) (by constructive_linarith)
    constructive_linarith

end Generic

/-- On [a, b] with a > 0, 1/x minus the rate of the first K terms is between 0 and (1/a) · sqTop^K. -/
theorem inv_sub_rate_between {a b x : Rat} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (K : Nat) :
    0 ≤ x⁻¹ - atRateSum (zOf x) K * zRate x ∧
      x⁻¹ - atRateSum (zOf x) K * zRate x ≤ a⁻¹ * sqTop (zOf a) (zOf b) ^ K := by
  have hx : 0 < x := by constructive_linarith
  rw [atRate_zOf_closed hx K]
  have e : x⁻¹ - x⁻¹ * (1 - (zOf x * zOf x) ^ K) = x⁻¹ * (zOf x * zOf x) ^ K := by constructive_ring
  rw [e]
  have r1 := rises_zOf (yield_weak_bound_from_strict_bound ha) a x OrderedFieldFacts.le_refl hax hxb
  have r2 := rises_zOf (yield_weak_bound_from_strict_bound ha) x b hax hxb OrderedFieldFacts.le_refl
  have hp := pow_between (Moves.Missing.sq_nonneg (zOf x)) (sq_le_sqTop r1 r2) K
  have hi := inv_le_inv_of_le ha hax
  have hi0 := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hx)
  have m1 : x⁻¹ * (zOf x * zOf x) ^ K ≤ a⁻¹ * (zOf x * zOf x) ^ K :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right hi hp.1
  have m2 : a⁻¹ * (zOf x * zOf x) ^ K ≤ a⁻¹ * sqTop (zOf a) (zOf b) ^ K :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left hp.2 (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos ha))
  exact ⟨OrderedFieldFacts.mul_nonneg hi0 hp.1, OrderedFieldFacts.le_trans m1 m2⟩

/-! ## Left sums against a rise -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- If F rises like f to second order, the left sum of f over 2ᵐ boxes is within M (b − a) w of F's whole rise. -/
theorem leftSum_near_rise {F f : α → α} {a b : α} (hab : a ≤ b) {M : α}
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x))
    (m : Nat) :
    F b - F a - leftSum f a b m ≤ M * (b - a) * boxWidth a b m ∧
      -(M * (b - a) * boxWidth a b m) ≤ F b - F a - leftSum f a b m := by
  have hw := boxWidth_nonneg hab m
  have hc := boxWidth_mul_count a b m
  have hrise : F b - F a = rsum (fun k => F (boxPoint a b m (k + 1)) - F (boxPoint a b m k)) (boxCount m) := by
    rw [rsum_telescope (fun k => F (boxPoint a b m k))]
    show F b - F a = F (boxPoint a b m (boxCount m)) - F (boxPoint a b m 0)
    rw [BoxAreas.boxPoint_count, BoxAreas.boxPoint_zero]
  have hgap : F b - F a - leftSum f a b m = rsum (fun k => F (boxPoint a b m k + boxWidth a b m) -
      F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m) (boxCount m) := by
    rw [hrise]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; rw [BoxAreas.boxPoint_succ]; constructive_ring
  have hterm : ∀ k, k < boxCount m →
      F (boxPoint a b m k + boxWidth a b m) - F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m ≤
        M * boxWidth a b m * boxWidth a b m ∧
      -(M * boxWidth a b m * boxWidth a b m) ≤
        F (boxPoint a b m k + boxWidth a b m) - F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab m hk
    have := hF (boxPoint a b m k) (boxPoint a b m k + boxWidth a b m) h1 (by constructive_linarith) h2
    simp only [show ∀ u v : α, u + v - u = v from fun u v => by constructive_ring] at this
    exact this
  have u := rsum_le _ (fun _ => M * boxWidth a b m * boxWidth a b m) _ (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(M * boxWidth a b m * boxWidth a b m)) _ _ (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount m : α) * (M * boxWidth a b m * boxWidth a b m) = M * (b - a) * boxWidth a b m := by
    rw [← hc]; constructive_ring
  rw [hgap]; constructor <;> constructive_linarith

/-- 1/x has slope at most 1/a² on [a, b], for a > 0. -/
theorem slope_inv {a b : α} (ha : 0 < a) : SlopeBound (fun x => x⁻¹) a b (a⁻¹ * a⁻¹) := fun x y hx hxy _ => by
  have hx0 : 0 < x := by constructive_linarith
  have hy0 : 0 < y := by constructive_linarith
  have hxw : x * x⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel x (OrderedFieldFacts.ne_of_gt hx0)
  have hyw : y * y⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel y (OrderedFieldFacts.ne_of_gt hy0)
  have ix := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hx0)
  have iy := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hy0)
  have ia := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos ha)
  have e : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by
    rw [show x⁻¹ * y⁻¹ * (y - x) = x⁻¹ * (y * y⁻¹) - (x * x⁻¹) * y⁻¹ by constructive_ring, hxw, hyw]
    constructive_ring
  have b1 := OrderedFieldFacts.inv_le_inv_of_le ha hx
  have b2 := OrderedFieldFacts.inv_le_inv_of_le ha (show a ≤ y by constructive_linarith)
  have m1 : x⁻¹ * y⁻¹ ≤ a⁻¹ * y⁻¹ := OrderedFieldFacts.mul_le_mul_of_nonneg_right b1 iy
  have m2 : a⁻¹ * y⁻¹ ≤ a⁻¹ * a⁻¹ := OrderedFieldFacts.mul_le_mul_of_nonneg_left b2 ia
  have hd : (0 : α) ≤ y - x := by constructive_linarith
  have m3 : x⁻¹ * y⁻¹ * (y - x) ≤ a⁻¹ * a⁻¹ * (y - x) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans m1 m2) hd
  have m0 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg ix iy) hd
  show y⁻¹ - x⁻¹ ≤ _ ∧ x⁻¹ - y⁻¹ ≤ _
  constructor <;> constructive_linarith

end Generic

/-! ## The series' partial sums sit in log's brackets -/

/-- Every partial sum past step n of log y's series is inside log y's step-n bracket. -/
theorem log_holds_atSum {y : Rat} (hy : 0 < y) {n K : Nat} (h : n ≤ K) : (log y hy).Holds n (atSum (zOf y) K) := by
  have h1 := (log y hy).lo_mono h
  have h2 := (log y hy).hi_anti h
  have ht := tail_nonneg (one_sub_sq_zOf hy) K
  rw [log_lo, log_lo] at h1
  rw [log_hi, log_hi] at h2
  show (log y hy).lo n ≤ _ ∧ _ ≤ (log y hy).hi n
  rw [log_lo, log_hi]
  constructor <;> constructive_linarith

/-- If C ≤ K (1 − s) ε with 0 ≤ s ≤ 1, then C · s^K ≤ ε. -/
theorem pow_small_of_count {s C ε : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hε : 0 < ε) (K : Nat)
    (hCK : C ≤ (K : Rat) * ((1 - s) * ε)) : C * s ^ K ≤ ε := by
  have hb := pow_mul_le_one h0 h1 K
  have hp : 0 ≤ s ^ K := OrderedFieldFacts.pow_nonneg h0
  have e : s ^ K * (1 + (K : Rat) * (1 - s)) = s ^ K + s ^ K * ((K : Rat) * (1 - s)) := by constructive_ring
  have hb2 : s ^ K * ((K : Rat) * (1 - s)) ≤ 1 := by constructive_linarith
  have m1 : C * s ^ K ≤ (K : Rat) * ((1 - s) * ε) * s ^ K := OrderedFieldFacts.mul_le_mul_of_nonneg_right hCK hp
  have m2 : s ^ K * ((K : Rat) * (1 - s)) * ε ≤ 1 * ε :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right hb2 (OrderedFieldFacts.le_of_lt hε)
  have e2 : (K : Rat) * ((1 - s) * ε) * s ^ K = s ^ K * ((K : Rat) * (1 - s)) * ε := by constructive_ring
  constructive_linarith

/-- For 0 ≤ s < 1, C · s^K gets below any ε > 0, from any starting step on. -/
theorem pow_eventually_small {s C ε : Rat} (h0 : 0 ≤ s) (h1 : s < 1) (hε : 0 < ε) (n : Nat) :
    ∃ K, n ≤ K ∧ C * s ^ K ≤ ε := by
  have hD : 0 < 1 - s := by constructive_linarith
  have hden : 0 < (1 - s) * ε := yield_product_keeps_sign_above_zero .strict hD hε
  obtain ⟨N, hN⟩ : ∃ N : Nat, C * ((1 - s) * ε)⁻¹ ≤ (N : Rat) := ⟨_, le_ceil_toNat _⟩
  refine ⟨n + N, by constructive_linarith, pow_small_of_count h0 (OrderedFieldFacts.le_of_lt h1) hε (n + N) ?_⟩
  have hm : ((1 - s) * ε)⁻¹ * ((1 - s) * ε) = 1 :=
    yield_equal_one_from_product_with_inverse .first _ (OrderedFieldFacts.ne_of_gt hden)
  have hCN : C * ((1 - s) * ε)⁻¹ * ((1 - s) * ε) ≤ (N : Rat) * ((1 - s) * ε) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right hN (OrderedFieldFacts.le_of_lt hden)
  have hK : (N : Rat) ≤ ((n + N : Nat) : Rat) := by
    rw [OrderedFieldFacts.natCast_add]; have := OrderedFieldFacts.natCast_nonneg (a := n) (α := Rat)
    constructive_linarith
  have hKm : (N : Rat) * ((1 - s) * ε) ≤ ((n + N : Nat) : Rat) * ((1 - s) * ε) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right hK (OrderedFieldFacts.le_of_lt hden)
  have e : C * ((1 - s) * ε)⁻¹ * ((1 - s) * ε) = C := by
    rw [OrderedFieldFacts.mul_assoc, hm, OrderedFieldFacts.mul_one]
  rw [e] at hCN
  exact OrderedFieldFacts.le_trans hCN hKm

/-! ## The area under 1/x is log's rise -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- 1/x on [a, b] is an area with slope bound 1/a². -/
theorem inv_slope_nonneg {a : α} (ha : 0 < a) : 0 ≤ a⁻¹ * a⁻¹ :=
  have i := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha)
  yield_product_keeps_sign_above_zero .weak i i

/-- **The area under 1/x from a to b.** Plain words: the area under the curve y = 1/x between a and b, for
    0 < a ≤ b. Formal: `areaUnder (fun x => x⁻¹) a b` with slope bound 1/a² (page 9.2.5.4.14). -/
def areaUnderReciprocal (a b : α) (ha : 0 < a) (hab : a ≤ b) : Bracket α :=
  areaUnder (fun x => x⁻¹) a b (a⁻¹ * a⁻¹) hab (inv_slope_nonneg ha) (slope_inv ha)

end Generic

theorem sqTop_facts {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ sqTop (zOf a) (zOf b) ∧ sqTop (zOf a) (zOf b) < 1 := by
  have h1 := one_sub_sq_zOf ha
  have h2 := one_sub_sq_zOf hb
  have s1 := Moves.Missing.sq_nonneg (zOf a)
  have s2 := Moves.Missing.sq_nonneg (zOf b)
  unfold sqTop; split <;> constructor <;> constructive_linarith

/-- **yield area under reciprocal equal log rise** (candidate move, query level).

    Layman's: the area under the curve 1/x from a to b is log b − log a. So log is an area: log t is the area under
    1/x from 1 to t, and for t < 1 it is minus the area from t to 1. One statement for every 0 < a ≤ b, no cases.

    Formal: for 0 < a ≤ b, ∫_a^b dx/x ≈ log b − log a, with log the series 2(z + z³/3 + …), z = (y − 1)/(y + 1)
    (page 9.2.5.4.6). Proof: the first K terms of the series, read along z(x), rise at (1 − z^(2K))/x (the chain
    rule); that rate is under 1/x by at most (1/a) · s^K with s < 1; the left sums of the rate are within a square of
    the box width of the series' rise (the fundamental theorem of calculus); squeeze. Familiar name: the integral
    definition of the natural logarithm, ln b − ln a = ∫_a^b dx/x. Mathlib: `integral_inv_of_pos`,
    `integral_one_div_of_pos`. -/
theorem yield_area_under_reciprocal_equal_log_rise {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    areaUnderReciprocal a b ha hab ≈ sub (log b (by constructive_linarith)) (log a ha) := by
  have hb : 0 < b := by constructive_linarith
  have ha0 : 0 ≤ a := yield_weak_bound_from_strict_bound ha
  have hia := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha)
  obtain ⟨hs0, hs1⟩ := sqTop_facts ha hb
  have hC : 0 ≤ (b - a) * a⁻¹ := yield_product_keeps_sign_above_zero .weak (by constructive_linarith) hia
  have hhalf : ∀ M, ∀ j, M * (b - a) * boxWidth a b (j + 1) * 2 ≤ M * (b - a) * boxWidth a b j := by
    intro M j; simp only [boxWidth]; constructive_linarith
  -- for each step n and slack ε: a term count K and a box step m ≥ n, the left sum of 1/x within ε of the series' rise
  have key : ∀ n (ε : Rat), 0 < ε → ∃ K m, n ≤ K ∧ n ≤ m ∧
      leftSum (fun x => x⁻¹) a b m - (atSum (zOf b) K - atSum (zOf a) K) ≤ ε ∧
      atSum (zOf b) K - atSum (zOf a) K - leftSum (fun x => x⁻¹) a b m ≤ ε := by
    intro n ε hε
    obtain ⟨K, hnK, hK⟩ := pow_eventually_small hs0 hs1 (C := (b - a) * a⁻¹)
      (show (0 : Rat) < ε / 2 by constructive_linarith) n
    obtain ⟨M, hM, hF⟩ := close_atSum_zOf (a := a) (b := b) ha0 K
    obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => M * (b - a) * boxWidth a b j) (hhalf M) (ε / 2)
      (by constructive_linarith)
    have hm0' : M * (b - a) * boxWidth a b m0 ≤ ε / 2 := hm0
    have hwm := boxWidth_anti hab (show m0 ≤ n + m0 by constructive_linarith)
    have hMba := yield_product_keeps_sign_above_zero .weak hM (show (0 : Rat) ≤ b - a by constructive_linarith)
    have hmono : M * (b - a) * boxWidth a b (n + m0) ≤ M * (b - a) * boxWidth a b m0 :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_left hwm hMba
    have near := leftSum_near_rise (F := fun x => atSum (zOf x) K) (f := fun x => atRateSum (zOf x) K * zRate x)
      hab hF (n + m0)
    obtain ⟨n1, n2⟩ : atSum (zOf b) K - atSum (zOf a) K -
          leftSum (fun x => atRateSum (zOf x) K * zRate x) a b (n + m0) ≤ M * (b - a) * boxWidth a b (n + m0) ∧
        -(M * (b - a) * boxWidth a b (n + m0)) ≤
          atSum (zOf b) K - atSum (zOf a) K - leftSum (fun x => atRateSum (zOf x) K * zRate x) a b (n + m0) := near
    have g1 := leftSum_close (f := fun x => atRateSum (zOf x) K * zRate x) (g := fun x => x⁻¹)
      (e := a⁻¹ * sqTop (zOf a) (zOf b) ^ K) hab (fun t ht1 ht2 => (inv_sub_rate_between ha ht1 ht2 K).2) (n + m0)
    have g2 := leftSum_close (f := fun x => x⁻¹) (g := fun x => atRateSum (zOf x) K * zRate x)
      (e := 0) hab (fun t ht1 ht2 => by
        have := (inv_sub_rate_between ha ht1 ht2 K).1
        show atRateSum (zOf t) K * zRate t - t⁻¹ ≤ 0
        constructive_linarith) (n + m0)
    refine ⟨K, n + m0, hnK, by constructive_linarith, ?_, ?_⟩ <;> constructive_linarith
  constructor
  · apply le_of_points_with_slack
    intro n ε hε
    obtain ⟨K, m, hnK, hnm, h1, _⟩ := key n ε hε
    exact ⟨_, _, leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) hnm,
      sub_holds (log_holds_atSum hb hnK) (log_holds_atSum ha hnK), by constructive_linarith⟩
  · apply le_of_points_with_slack
    intro n ε hε
    obtain ⟨K, m, hnK, hnm, _, h2⟩ := key n ε hε
    exact ⟨_, _, sub_holds (log_holds_atSum hb hnK) (log_holds_atSum ha hnK),
      leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) hnm, by constructive_linarith⟩

/-! ## Stretching the area: log of a product -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem boxWidth_scale (a b c : α) : ∀ n, boxWidth (c * a) (c * b) n = c * boxWidth a b n
  | 0 => by simp only [boxWidth]; constructive_ring
  | n + 1 => by
    simp only [boxWidth]; rw [boxWidth_scale a b c n]; (first | constructive_ring | constructive_linarith)

/-- Stretching [a, b] by c > 0 leaves the left sums of 1/x as they are: each box gets c times wider and its
    height 1/c times lower. -/
theorem leftSum_reciprocal_scale {a b c : α} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (n : Nat) :
    leftSum (fun x => x⁻¹) (c * a) (c * b) n = leftSum (fun x => x⁻¹) a b n := by
  unfold leftSum
  apply rsum_congr; intro k hk
  have e : boxPoint (c * a) (c * b) n k = c * boxPoint a b n k := by
    simp only [boxPoint]; rw [boxWidth_scale]; constructive_ring
  rw [e, boxWidth_scale]
  have hc1 : c * c⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel c (OrderedFieldFacts.ne_of_gt hc)
  show c * boxWidth a b n * (c * boxPoint a b n k)⁻¹ = boxWidth a b n * (boxPoint a b n k)⁻¹
  rw [OrderedFieldFacts.inv_mul_rev,
    show c * boxWidth a b n * ((boxPoint a b n k)⁻¹ * c⁻¹) = boxWidth a b n * (boxPoint a b n k)⁻¹ * (c * c⁻¹) by
      constructive_ring, hc1, OrderedFieldFacts.mul_one]

/-- **yield equal area under reciprocal by scaling both ends** (candidate move, query level).
    Layman's: multiply both ends a and b by any c > 0 and the area under 1/x stays the same.
    Formal: for 0 < a ≤ b and c > 0, ∫_{ca}^{cb} dx/x ≈ ∫_a^b dx/x; the left sums are equal box for box.
    Familiar name: scale invariance of dx/x (the substitution x = c u). Mathlib: `integral_comp_mul_left`.
    Was: yield equal area under reciprocal by scaling (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_area_under_reciprocal_by_scaling_both_ends {a b c : α} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    areaUnderReciprocal (c * a) (c * b) (yield_product_keeps_sign_above_zero .strict hc ha)
      (yield_product_monotone_in_one_input .weak .second hab (yield_weak_bound_from_strict_bound hc)) ≈
      areaUnderReciprocal a b ha hab := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  refine ⟨leftSum (fun x => x⁻¹) a b n, ?_, leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) (Nat.le_refl n)⟩
  rw [← leftSum_reciprocal_scale ha hab hc n]
  exact leftSum_holds _ (inv_slope_nonneg (yield_product_keeps_sign_above_zero .strict hc ha))
    (slope_inv (yield_product_keeps_sign_above_zero .strict hc ha)) (Nat.le_refl n)

end Generic

/-- log's rise from ca to cb is its rise from a to b. -/
theorem log_rise_scale {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    sub (log (c * b) (yield_product_keeps_sign_above_zero .strict hc (by constructive_linarith)))
      (log (c * a) (yield_product_keeps_sign_above_zero .strict hc ha)) ≈
        sub (log b (by constructive_linarith)) (log a ha) :=
  equal_trans (equal_symm (yield_area_under_reciprocal_equal_log_rise _ _))
    (equal_trans (yield_equal_area_under_reciprocal_by_scaling_both_ends ha hab hc)
      (yield_area_under_reciprocal_equal_log_rise ha hab))

/-! ## From brackets to points -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Two equal numbers: any point of one is within both step-n widths of any point of the other. -/
theorem points_close_of_equal {x y : Bracket α} (h : x ≈ y) {n : Nat} {p q : α} (hp : x.Holds n p)
    (hq : y.Holds n q) :
    p - q ≤ (x.hi n - x.lo n) + (y.hi n - y.lo n) ∧ q - p ≤ (x.hi n - x.lo n) + (y.hi n - y.lo n) := by
  have h1 : x.lo n ≤ y.hi n := h.1 n
  have h2 : y.lo n ≤ x.hi n := h.2 n
  obtain ⟨a1, a2⟩ := hp
  obtain ⟨b1, b2⟩ := hq
  constructor <;> constructive_linarith

theorem sub_width (x y : Bracket α) (n : Nat) :
    (sub x y).hi n - (sub x y).lo n = (x.hi n - x.lo n) + (y.hi n - y.lo n) := by
  show x.hi n + -y.lo n - (x.lo n + -y.hi n) = _; constructive_ring

theorem width_eventually (x : Bracket α) {ε : α} (hε : 0 < ε) : ∃ N, ∀ m, N ≤ m → x.hi m - x.lo m ≤ ε := by
  obtain ⟨N, hN⟩ := x.narrows ε hε
  exact ⟨N, fun m hm => OrderedFieldFacts.le_trans (x.gap_anti hm) hN⟩

end Generic

/-- **yield log of product equal sum of logs** (candidate move, query level).

    Layman's: log turns times into plus: log(xy) = log x + log y. The area under 1/x from x·q to x·y is the area
    from q to y scaled by x, so it doesn't change; take q = y/(1 + y), below both 1 and y, and the two scaled
    areas leave log(xy) − log x = log y. One statement for all x, y > 0, no cases.

    Formal: for fractions x, y > 0, log(x y) ≈ log x + log y. Familiar name: the product rule of the logarithm.
    Mathlib: `Real.log_mul`. -/
theorem yield_log_of_product_equal_sum_of_logs {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    log (x * y) (yield_product_keeps_sign_above_zero .strict hx hy) ≈ add (log x hx) (log y hy) := by
  -- the closing sum, done by hand: the linear prover is slow on its dozen cuts
  have addle : ∀ {a b c d : Rat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} h1 h2 =>
    OrderedFieldFacts.le_trans (OrderedFieldFacts.add_le_add_right h1 c)
      (by rw [OrderedFieldFacts.add_comm b c, OrderedFieldFacts.add_comm b d]; exact OrderedFieldFacts.add_le_add_right h2 b)
  have nine : ∀ t e : Rat, 0 < e → 12 * t = e → t + t + t + t + t + t + t + t + t ≤ e := by
    intro t e he ht; constructive_linarith
  have fin : ∀ {a b d : Rat}, a - b ≤ d → a ≤ b + d := fun {a b d} h => by
    have := OrderedFieldFacts.add_le_add_right h b
    rwa [show a - b + b = a by constructive_ring, OrderedFieldFacts.add_comm d b] at this
  have hy1 : 0 < 1 + y := by constructive_linarith
  have hi := yield_inverse_keeps_sign_above_zero .strict hy1
  have hm : (1 + y) * (1 + y)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hy1)
  have hq : 0 < y * (1 + y)⁻¹ := yield_product_keeps_sign_above_zero .strict hy hi
  have hqy : y * (1 + y)⁻¹ ≤ y := by
    have hm' : y * ((1 + y) * (1 + y)⁻¹) = y := by rw [hm, OrderedFieldFacts.mul_one]
    have e : y - y * (1 + y)⁻¹ = y * y * (1 + y)⁻¹ := by constructive_linarith
    have : 0 ≤ y * y * (1 + y)⁻¹ :=
      OrderedFieldFacts.mul_nonneg (Moves.Missing.sq_nonneg y) (yield_weak_bound_from_strict_bound hi)
    constructive_linarith
  have hq1 : y * (1 + y)⁻¹ ≤ 1 := by
    have := yield_weak_bound_from_strict_bound hi
    have e : 1 - y * (1 + y)⁻¹ = (1 + y)⁻¹ := by constructive_linarith
    constructive_linarith
  have E1 := log_rise_scale hq hqy hx
  have E2 := log_rise_scale hq hq1 hx
  simp only [OrderedFieldFacts.mul_one] at E2
  have F0 : log (1 : Rat) (by decide) ≈ ofRat (0 : Rat) := BracketConstructiveReals.BracketConstructiveReal.exact (log_one_equal_zero (α := Rat))
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hδ : (0 : Rat) < ε / 12 := by constructive_linarith
  obtain ⟨N1, w1⟩ := width_eventually (log (x * y) (yield_product_keeps_sign_above_zero .strict hx hy)) hδ
  obtain ⟨N2, w2⟩ := width_eventually (log (x * (y * (1 + y)⁻¹)) (yield_product_keeps_sign_above_zero .strict hx hq)) hδ
  obtain ⟨N3, w3⟩ := width_eventually (log y hy) hδ
  obtain ⟨N4, w4⟩ := width_eventually (log (y * (1 + y)⁻¹) hq) hδ
  obtain ⟨N5, w5⟩ := width_eventually (log x hx) hδ
  obtain ⟨N6, w6⟩ := width_eventually (log (1 : Rat) (by decide)) hδ
  obtain ⟨N, hN⟩ : ∃ N, N = n + N1 + N2 + N3 + N4 + N5 + N6 := ⟨_, rfl⟩
  have v1 := w1 N (by constructive_linarith); have v2 := w2 N (by constructive_linarith)
  have v3 := w3 N (by constructive_linarith)
  have v4 := w4 N (by constructive_linarith); have v5 := w5 N (by constructive_linarith)
  have v6 := w6 N (by constructive_linarith)
  have c1 := points_close_of_equal E1 (sub_holds (holds_lo _ N) (holds_lo _ N)) (sub_holds (holds_lo _ N) (holds_lo _ N))
  have c2 := points_close_of_equal E2 (sub_holds (holds_lo _ N) (holds_lo _ N)) (sub_holds (holds_lo _ N) (holds_lo _ N))
  have c3 := points_close_of_equal F0 (holds_lo _ N) (ofRat_holds 0 N)
  rw [sub_width, sub_width] at c1 c2
  have z0 : (ofRat (0 : Rat)).hi N - (ofRat (0 : Rat)).lo N = 0 := by show (0 : Rat) - 0 = 0; constructive_ring
  rw [z0] at c3
  obtain ⟨c1a, c1b⟩ := c1
  obtain ⟨c2a, c2b⟩ := c2
  obtain ⟨c3a, c3b⟩ := c3
  have hnN : n ≤ N := by constructive_linarith
  have h12 : 12 * (ε / 12) = ε := by constructive_linarith
  have V := addle (addle (addle (addle (addle (addle (addle (addle v1 v2) v3) v4) v5) v2) v6) v4) v6
  refine ⟨_, _, holds_lo_later _ hnN, add_holds (holds_lo_later _ hnN) (holds_lo_later _ hnN), ?_, ?_⟩
  · apply fin
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (by constructive_ring))
      (OrderedFieldFacts.le_trans (addle (addle c1a c2b) c3b)
        (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (by constructive_ring))
          (OrderedFieldFacts.le_trans V (nine (ε / 12) ε hε h12))))
  · apply fin
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (by constructive_ring))
      (OrderedFieldFacts.le_trans (addle (addle c1b c2a) c3a)
        (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (by constructive_ring))
          (OrderedFieldFacts.le_trans V (nine (ε / 12) ε hε h12))))

end Moves.Limits.AreaLog
