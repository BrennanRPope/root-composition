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
-/

namespace Moves.Limits.AreaLog

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule
open Moves.Limits.LogAll Moves.Limits.ToInfinity CircleOp.E Moves

/-! ## Powers on [−X, X] -/

-- `one_pow_rat`: same statement as `Moves.Limits.GammaTFormToInfinity.one_pow_rat`, kept there (one proof per fact, Dec 17, 2026).

/-- tⁿ stays within Xⁿ of 0 on [−X, X]. -/
theorem pow_within {X : Rat} : ∀ n : Nat, BoundedBy (fun t => t ^ n) (-X) X (X ^ n)
  | 0 => fun t _ _ => by show -(X ^ 0) ≤ t ^ 0 ∧ t ^ 0 ≤ X ^ 0; simp only [Rat.pow_zero]; constructor <;> grind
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
      simp only [view_as_power_with_one_factor_split_off, Rat.pow_zero, Rat.one_mul] at this ⊢; exact this
    · simp only [Rat.pow_zero]; push_cast; grind
  | n + 1 => by
    have hc := close_pow_sym hX n
    have hn : (0 : Rat) ≤ (n : Rat) + 1 := by have := Rat.natCast_nonneg (a := n); grind
    have hBf : BoundedBy (fun t => ((n : Rat) + 1) * t ^ n) (-X) X (((n : Rat) + 1) * X ^ n) := fun t ht htX =>
      mul_within (show -((n : Rat) + 1) ≤ (n : Rat) + 1 ∧ (n : Rat) + 1 ≤ (n : Rat) + 1 by constructor <;> grind)
        (pow_within n t ht htX)
    have p := yield_close_antiderivative_of_product hc (close_id (-X) X) (pow_within (n + 1)) hBf
      (BG := X) (fun t ht htX => ⟨ht, htX⟩) (slope_id (-X) X) (X_pow_nonneg hX _)
      (yield_product_keeps_sign_above_zero .weak hn (X_pow_nonneg hX _)) hX (by decide +kernel)
    have e : (fun t : Rat => t ^ (n + 1) * t) = (fun t => t ^ (n + 1 + 1)) :=
      funext fun t => (view_as_power_with_one_factor_split_off t (n + 1)).symm
    rw [e] at p
    refine close_congr p (fun t _ _ => ?_)
    simp only [view_as_power_with_one_factor_split_off]; push_cast; grind

/-- (z²)ʲ = z^(2j). -/
theorem sq_pow (z : Rat) : ∀ j : Nat, (z * z) ^ j = z ^ (2 * j)
  | 0 => by simp
  | j + 1 => by
    rw [view_as_power_with_one_factor_split_off, sq_pow z j, show 2 * (j + 1) = 2 * j + 1 + 1 by constructive_linarith,
      view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]; grind

/-! ## The rate of log's partial sums -/

/-- **The rate of the first K terms of log's series, in z**: 2 + 2z² + 2z⁴ + … (K terms). Each term
    2 z^(2j+1)/(2j + 1) rises at 2 z^(2j). -/
def atRateSum (z : Rat) : Nat → Rat
  | 0 => 0
  | K + 1 => atRateSum z K + 2 * (z * z) ^ K

/-- The first K terms of log's series rise like `atRateSum`, to second order, for z in [−X, X]. -/
theorem close_atSum {X : Rat} (hX : 0 ≤ X) :
    ∀ K : Nat, CloseAntiderivative (fun z => atSum z K) (fun z => atRateSum z K) (-X) X
  | 0 => ⟨0, Rat.le_refl, fun x y _ hxy _ => by simp only [atSum, atRateSum]; constructor <;> grind⟩
  | K + 1 => by
    have hk := Rat.natCast_nonneg (a := K)
    have hp0 : (0 : Rat) < 2 * (K : Rat) + 1 := by grind
    have hinv := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp0)
    have hm : (2 * (K : Rat) + 1) * (2 * (K : Rat) + 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hs := close_scale (2 * (2 * (K : Rat) + 1)⁻¹) (by grind) (close_pow_sym hX (2 * K))
    have ha := close_add (close_atSum hX K) hs
    have eF : (fun t => atSum t K + 2 * (2 * (K : Rat) + 1)⁻¹ * t ^ (2 * K + 1)) = (fun z => atSum z (K + 1)) := by
      funext z; simp only [atSum, atTerm]; rw [view_as_power_with_one_factor_split_off, ← sq_pow]; grind
    rw [eF] at ha
    refine close_congr ha (fun t _ _ => ?_)
    simp only [atRateSum]; rw [sq_pow]; push_cast; grind

/-- Each rate term 2 (z²)ʲ is in [0, 2] for z in [−1, 1], so K terms stay within 2K. -/
theorem atRateSum_within : ∀ K : Nat, BoundedBy (fun z => atRateSum z K) (-1) 1 (2 * (K : Rat))
  | 0 => fun t _ _ => by simp only [atRateSum]; push_cast; constructor <;> grind
  | K + 1 => fun t ht ht1 => by
    have ih : -(2 * (K : Rat)) ≤ atRateSum t K ∧ atRateSum t K ≤ 2 * (K : Rat) := atRateSum_within K t ht ht1
    have hp : -(1 ^ (2 * K)) ≤ t ^ (2 * K) ∧ t ^ (2 * K) ≤ (1 : Rat) ^ (2 * K) := pow_within (X := 1) (2 * K) t ht ht1
    have h0 := Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg t) K
    rw [Moves.Limits.GammaTFormToInfinity.one_pow_rat, ← sq_pow] at hp
    show -(2 * ((K + 1 : Nat) : Rat)) ≤ atRateSum t (K + 1) ∧ atRateSum t (K + 1) ≤ 2 * ((K + 1 : Nat) : Rat)
    simp only [atRateSum]; push_cast; constructor <;> grind

/-- The closed form: (2 + 2z² + … + 2z^(2K−2)) · (1 − z²) = 2 (1 − z^(2K)). -/
theorem atRateSum_mul (z : Rat) : ∀ K : Nat, atRateSum z K * (1 - z * z) = 2 * (1 - (z * z) ^ K)
  | 0 => by simp only [atRateSum, Rat.pow_zero]; grind
  | K + 1 => by
    have ih := atRateSum_mul z K
    simp only [atRateSum]; rw [view_as_power_with_one_factor_split_off]; grind

/-! ## z = (x − 1)/(x + 1) as a curve in x -/

/-- A product of two fractions in [0, 1] is in [0, 1]. -/
theorem mul_unit {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ p * q ∧ p * q ≤ 1 := by
  have m := yield_product_monotone_in_one_input .weak .first hp1 hq0
  simp only [ProductInput.withFactor] at m
  exact ⟨yield_product_keeps_sign_above_zero .weak hp0 hq0, by grind⟩

theorem inv_succ_facts {x : Rat} (hx : 0 ≤ x) : 0 < (x + 1)⁻¹ ∧ (x + 1)⁻¹ ≤ 1 ∧ (x + 1) * (x + 1)⁻¹ = 1 := by
  have hp := yield_inverse_keeps_sign_above_zero .strict (show (0 : Rat) < x + 1 by grind)
  have hm : (x + 1) * (x + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have := yield_product_keeps_sign_above_zero .weak hx (yield_weak_bound_from_strict_bound hp)
  exact ⟨hp, by grind, hm⟩

/-- The rate at which z = (x − 1)/(x + 1) rises: 2/(x + 1)². -/
def zRate (x : Rat) : Rat := 2 * ((x + 1)⁻¹ * (x + 1)⁻¹)

/-- z's rise from x to y is 2 (y − x)/((x + 1)(y + 1)). -/
theorem zOf_rise {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    zOf y - zOf x = 2 * ((x + 1)⁻¹ * (y + 1)⁻¹) * (y - x) := by
  obtain ⟨_, _, hu⟩ := inv_succ_facts hx
  obtain ⟨_, _, hv⟩ := inv_succ_facts hy
  unfold zOf; grind

theorem rises_zOf {a b : Rat} (ha : 0 ≤ a) : RisesOn zOf a b := fun x y hx hxy _ => by
  have r := zOf_rise (show 0 ≤ x by grind) (show 0 ≤ y by grind)
  obtain ⟨hu, _, _⟩ := inv_succ_facts (show 0 ≤ x by grind)
  obtain ⟨hv, _, _⟩ := inv_succ_facts (show 0 ≤ y by grind)
  have := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (by decide : (0 : Rat) ≤ 2)
    (yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hu) (yield_weak_bound_from_strict_bound hv)))
    (show (0 : Rat) ≤ y - x by grind)
  grind

theorem slope_zOf {a b : Rat} (ha : 0 ≤ a) : SlopeBound zOf a b 2 := fun x y hx hxy _ => by
  have r := zOf_rise (show 0 ≤ x by grind) (show 0 ≤ y by grind)
  obtain ⟨hu, hu1, _⟩ := inv_succ_facts (show 0 ≤ x by grind)
  obtain ⟨hv, hv1, _⟩ := inv_succ_facts (show 0 ≤ y by grind)
  have w := mul_unit (yield_weak_bound_from_strict_bound hu) hu1 (yield_weak_bound_from_strict_bound hv) hv1
  have hd : (0 : Rat) ≤ y - x := by grind
  have m := yield_product_monotone_in_one_input .weak .first w.2 hd
  have m0 := yield_product_keeps_sign_above_zero .weak w.1 hd
  simp only [ProductInput.withFactor] at m
  constructor <;> grind

theorem mapsInto_zOf {a b : Rat} (ha : 0 ≤ a) : MapsInto zOf a b (-1) 1 := fun t ht _ => by
  obtain ⟨hu, hu1, hm⟩ := inv_succ_facts (show 0 ≤ t by grind)
  have e : zOf t = 1 - 2 * (t + 1)⁻¹ := by unfold zOf; grind
  constructor <;> grind

/-- z = (x − 1)/(x + 1) rises like 2/(x + 1)², to second order, on [a, b] with a ≥ 0. -/
theorem close_zOf {a b : Rat} (ha : 0 ≤ a) : CloseAntiderivative zOf zRate a b := by
  refine ⟨2, by decide, fun x y hx hxy hy => ?_⟩
  have hx0 : 0 ≤ x := by grind
  have hy0 : 0 ≤ y := by grind
  obtain ⟨hu0, hu1, hu⟩ := inv_succ_facts hx0
  obtain ⟨hv0, hv1, hv⟩ := inv_succ_facts hy0
  have r := zOf_rise hx0 hy0
  have hvu : (y + 1)⁻¹ - (x + 1)⁻¹ = -((x + 1)⁻¹ * (y + 1)⁻¹ * (y - x)) := by grind
  have e : zOf y - zOf x - zRate x * (y - x) =
      -(2 * ((x + 1)⁻¹ * ((x + 1)⁻¹ * (y + 1)⁻¹)) * ((y - x) * (y - x))) := by
    unfold zRate
    have : zOf y - zOf x - 2 * ((x + 1)⁻¹ * (x + 1)⁻¹) * (y - x) =
        2 * (x + 1)⁻¹ * (y - x) * ((y + 1)⁻¹ - (x + 1)⁻¹) := by rw [r]; grind
    rw [this, hvu]; grind
  have w1 := mul_unit (yield_weak_bound_from_strict_bound hu0) hu1 (yield_weak_bound_from_strict_bound hv0) hv1
  have w := mul_unit (yield_weak_bound_from_strict_bound hu0) hu1 w1.1 w1.2
  have hdd := Moves.Missing.sq_nonneg (y - x)
  have m := yield_product_monotone_in_one_input .weak .first w.2 hdd
  have m0 := yield_product_keeps_sign_above_zero .weak w.1 hdd
  simp only [ProductInput.withFactor] at m
  rw [e]; constructor <;> grind

/-- **The first K terms of log's series, read along z = (x − 1)/(x + 1)**, rise like
    (2 + 2z² + …) · 2/(x + 1)², to second order, on [a, b] with a ≥ 0: the chain rule (page 9.2.5.4.20). -/
theorem close_atSum_zOf {a b : Rat} (ha : 0 ≤ a) (K : Nat) :
    CloseAntiderivative (fun x => atSum (zOf x) K) (fun x => atRateSum (zOf x) K * zRate x) a b :=
  yield_close_antiderivative_along_rising_curve (close_atSum (X := 1) (by decide) K) (close_zOf ha) (rises_zOf ha)
    (mapsInto_zOf ha) (slope_zOf ha) (atRateSum_within K) (by decide) (by have := Rat.natCast_nonneg (a := K); grind)

/-- The rate in closed form: (2 + 2z² + …) · 2/(x + 1)² = (1 − z^(2K))/x. As K grows it closes in on 1/x. -/
theorem atRate_zOf_closed {x : Rat} (hx : 0 < x) (K : Nat) :
    atRateSum (zOf x) K * zRate x = x⁻¹ * (1 - (zOf x * zOf x) ^ K) := by
  obtain ⟨_, _, hu⟩ := inv_succ_facts (show 0 ≤ x by grind)
  have hw : x * x⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have h1 := atRateSum_mul (zOf x) K
  have h2 : 1 - zOf x * zOf x = 4 * x * ((x + 1)⁻¹ * (x + 1)⁻¹) := by unfold zOf; grind
  rw [h2] at h1
  unfold zRate
  have h3 : atRateSum (zOf x) K * (2 * ((x + 1)⁻¹ * (x + 1)⁻¹)) =
      atRateSum (zOf x) K * (4 * x * ((x + 1)⁻¹ * (x + 1)⁻¹)) * x⁻¹ * (1 / 2) := by grind
  rw [h3, h1]; grind

/-! ## The gap between 1/x and the rate -/

/-- The larger of A² and B². For A ≤ z ≤ B, z² is at most this. -/
def sqTop (A B : Rat) : Rat := if A * A ≤ B * B then B * B else A * A

theorem sq_le_sqTop {A B z : Rat} (hA : A ≤ z) (hB : z ≤ B) : z * z ≤ sqTop A B := by
  have hAB : A * A ≤ sqTop A B ∧ B * B ≤ sqTop A B := by unfold sqTop; split <;> constructor <;> grind
  by_cases hz : 0 ≤ z
  · have m1 := yield_product_monotone_in_one_input .weak .second hB hz
    have m2 := yield_product_monotone_in_one_input .weak .first hB (show 0 ≤ B by grind)
    simp only [ProductInput.withFactor] at m1 m2
    grind
  · have hz' : 0 ≤ -z := by grind
    have m1 := yield_product_monotone_in_one_input .weak .second (show -z ≤ -A by grind) hz'
    have m2 := yield_product_monotone_in_one_input .weak .first (show -z ≤ -A by grind) (show 0 ≤ -A by grind)
    simp only [ProductInput.withFactor] at m1 m2
    grind

/-- On [a, b] with a > 0, 1/x minus the rate of the first K terms is between 0 and (1/a) · sqTop^K. -/
theorem inv_sub_rate_between {a b x : Rat} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (K : Nat) :
    0 ≤ x⁻¹ - atRateSum (zOf x) K * zRate x ∧
      x⁻¹ - atRateSum (zOf x) K * zRate x ≤ a⁻¹ * sqTop (zOf a) (zOf b) ^ K := by
  have hx : 0 < x := by grind
  rw [atRate_zOf_closed hx K]
  have e : x⁻¹ - x⁻¹ * (1 - (zOf x * zOf x) ^ K) = x⁻¹ * (zOf x * zOf x) ^ K := by grind
  rw [e]
  have r1 := rises_zOf (yield_weak_bound_from_strict_bound ha) a x Rat.le_refl hax hxb
  have r2 := rises_zOf (yield_weak_bound_from_strict_bound ha) x b hax hxb Rat.le_refl
  have hp := pow_between (Moves.Missing.sq_nonneg (zOf x)) (sq_le_sqTop r1 r2) K
  have hi := inv_le_inv_of_le ha hax
  have hi0 := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hx)
  have m1 := yield_product_monotone_in_one_input .weak .first hi hp.1
  have m2 := yield_product_monotone_in_one_input .weak .second hp.2
    (yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha))
  simp only [ProductInput.withFactor] at m1 m2
  exact ⟨yield_product_keeps_sign_above_zero .weak hi0 hp.1, by grind⟩

/-! ## Left sums against a rise -/

/-- If F rises like f to second order, the left sum of f over 2ᵐ boxes is within M (b − a) w of F's whole rise. -/
theorem leftSum_near_rise {F f : Rat → Rat} {a b : Rat} (hab : a ≤ b) {M : Rat}
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x))
    (m : Nat) :
    F b - F a - leftSum f a b m ≤ M * (b - a) * boxWidth a b m ∧
      -(M * (b - a) * boxWidth a b m) ≤ F b - F a - leftSum f a b m := by
  have hw := boxWidth_nonneg hab m
  have hc := boxWidth_mul_count a b m
  have hrise : F b - F a = rsum (fun k => F (boxPoint a b m (k + 1)) - F (boxPoint a b m k)) (boxCount m) := by
    rw [rsum_telescope (fun k => F (boxPoint a b m k))]
    simp only [boxPoint]; push_cast; grind
  have hgap : F b - F a - leftSum f a b m = rsum (fun k => F (boxPoint a b m k + boxWidth a b m) -
      F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m) (boxCount m) := by
    rw [hrise]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; simp only [boxPoint]; push_cast; grind
  have hterm : ∀ k, k < boxCount m →
      F (boxPoint a b m k + boxWidth a b m) - F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m ≤
        M * boxWidth a b m * boxWidth a b m ∧
      -(M * boxWidth a b m * boxWidth a b m) ≤
        F (boxPoint a b m k + boxWidth a b m) - F (boxPoint a b m k) - f (boxPoint a b m k) * boxWidth a b m := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab m hk
    have := hF (boxPoint a b m k) (boxPoint a b m k + boxWidth a b m) h1 (by grind) h2
    simp only [show ∀ u v : Rat, u + v - u = v from fun u v => by grind] at this
    exact this
  have u := rsum_le _ (fun _ => M * boxWidth a b m * boxWidth a b m) _ (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(M * boxWidth a b m * boxWidth a b m)) _ _ (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount m : Rat) * (M * boxWidth a b m * boxWidth a b m) = M * (b - a) * boxWidth a b m := by
    rw [← hc]; grind
  constructor <;> grind

/-- 1/x has slope at most 1/a² on [a, b], for a > 0. -/
theorem slope_inv {a b : Rat} (ha : 0 < a) : SlopeBound (fun x => x⁻¹) a b (a⁻¹ * a⁻¹) := fun x y hx hxy _ => by
  have hx0 : 0 < x := by grind
  have hy0 : 0 < y := by grind
  have hxw : x * x⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hyw : y * y⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have ix := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hx0)
  have iy := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hy0)
  have ia := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha)
  have e : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by grind
  have b1 := inv_le_inv_of_le ha hx
  have b2 := inv_le_inv_of_le ha (show a ≤ y by grind)
  have m1 := yield_product_monotone_in_one_input .weak .first b1 iy
  have m2 := yield_product_monotone_in_one_input .weak .second b2 ia
  simp only [ProductInput.withFactor] at m1 m2
  have hd : (0 : Rat) ≤ y - x := by grind
  have m3 := yield_product_monotone_in_one_input .weak .first (Rat.le_trans m1 m2) hd
  have m0 := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak ix iy) hd
  simp only [ProductInput.withFactor] at m3
  show y⁻¹ - x⁻¹ ≤ _ ∧ x⁻¹ - y⁻¹ ≤ _
  constructor <;> grind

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
  constructor <;> grind

/-- If C ≤ K (1 − s) ε with 0 ≤ s ≤ 1, then C · s^K ≤ ε. -/
theorem pow_small_of_count {s C ε : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hε : 0 < ε) (K : Nat)
    (hCK : C ≤ (K : Rat) * ((1 - s) * ε)) : C * s ^ K ≤ ε := by
  have hb := pow_mul_le_one h0 h1 K
  have hp := Moves.Limits.Gamma.X_pow_nonneg h0 K
  have e : s ^ K * (1 + (K : Rat) * (1 - s)) = s ^ K + s ^ K * ((K : Rat) * (1 - s)) := by grind
  have hb2 : s ^ K * ((K : Rat) * (1 - s)) ≤ 1 := by grind
  have m1 := yield_product_monotone_in_one_input .weak .first hCK hp
  have m2 := yield_product_monotone_in_one_input .weak .first hb2 (yield_weak_bound_from_strict_bound hε)
  simp only [ProductInput.withFactor] at m1 m2
  have e2 : (K : Rat) * ((1 - s) * ε) * s ^ K = s ^ K * ((K : Rat) * (1 - s)) * ε := by grind
  grind

/-- For 0 ≤ s < 1, C · s^K gets below any ε > 0, from any starting step on. -/
theorem pow_eventually_small {s C ε : Rat} (h0 : 0 ≤ s) (h1 : s < 1) (hε : 0 < ε) (n : Nat) :
    ∃ K, n ≤ K ∧ C * s ^ K ≤ ε := by
  have hD : 0 < 1 - s := by grind
  have hden : 0 < (1 - s) * ε := yield_product_keeps_sign_above_zero .strict hD hε
  obtain ⟨N, hN⟩ : ∃ N : Nat, C * ((1 - s) * ε)⁻¹ ≤ (N : Rat) := ⟨_, le_ceil_toNat _⟩
  refine ⟨n + N, by constructive_linarith, pow_small_of_count h0 (by grind) hε (n + N) ?_⟩
  have hm : ((1 - s) * ε)⁻¹ * ((1 - s) * ε) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
  have hCN := yield_product_monotone_in_one_input .weak .first hN (yield_weak_bound_from_strict_bound hden)
  have hK : (N : Rat) ≤ ((n + N : Nat) : Rat) := by push_cast; have := Rat.natCast_nonneg (a := n); grind
  have hKm := yield_product_monotone_in_one_input .weak .first hK (yield_weak_bound_from_strict_bound hden)
  simp only [ProductInput.withFactor] at hCN hKm
  have e : C * ((1 - s) * ε)⁻¹ * ((1 - s) * ε) = C := by rw [Rat.mul_assoc, hm, Rat.mul_one]
  grind

/-! ## The area under 1/x is log's rise -/

/-- 1/x on [a, b] is an area with slope bound 1/a². -/
theorem inv_slope_nonneg {a : Rat} (ha : 0 < a) : 0 ≤ a⁻¹ * a⁻¹ :=
  have i := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha)
  yield_product_keeps_sign_above_zero .weak i i

/-- **The area under 1/x from a to b.** Plain words: the area under the curve y = 1/x between a and b, for
    0 < a ≤ b. Formal: `areaUnder (fun x => x⁻¹) a b` with slope bound 1/a² (page 9.2.5.4.14). -/
def areaUnderReciprocal (a b : Rat) (ha : 0 < a) (hab : a ≤ b) : Bracket Rat :=
  areaUnder (fun x => x⁻¹) a b (a⁻¹ * a⁻¹) hab (inv_slope_nonneg ha) (slope_inv ha)

theorem sqTop_facts {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ sqTop (zOf a) (zOf b) ∧ sqTop (zOf a) (zOf b) < 1 := by
  have h1 := one_sub_sq_zOf ha
  have h2 := one_sub_sq_zOf hb
  have s1 := Moves.Missing.sq_nonneg (zOf a)
  have s2 := Moves.Missing.sq_nonneg (zOf b)
  unfold sqTop; split <;> constructor <;> grind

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
    areaUnderReciprocal a b ha hab ≈ sub (log b (by grind)) (log a ha) := by
  have hb : 0 < b := by grind
  have ha0 : 0 ≤ a := yield_weak_bound_from_strict_bound ha
  have hia := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict ha)
  obtain ⟨hs0, hs1⟩ := sqTop_facts ha hb
  have hC : 0 ≤ (b - a) * a⁻¹ := yield_product_keeps_sign_above_zero .weak (by grind) hia
  have hhalf : ∀ M, ∀ j, M * (b - a) * boxWidth a b (j + 1) * 2 ≤ M * (b - a) * boxWidth a b j := by
    intro M j; simp only [boxWidth]; grind
  -- for each step n and slack ε: a term count K and a box step m ≥ n, the left sum of 1/x within ε of the series' rise
  have key : ∀ n (ε : Rat), 0 < ε → ∃ K m, n ≤ K ∧ n ≤ m ∧
      leftSum (fun x => x⁻¹) a b m - (atSum (zOf b) K - atSum (zOf a) K) ≤ ε ∧
      atSum (zOf b) K - atSum (zOf a) K - leftSum (fun x => x⁻¹) a b m ≤ ε := by
    intro n ε hε
    obtain ⟨K, hnK, hK⟩ := pow_eventually_small hs0 hs1 (C := (b - a) * a⁻¹) (show (0 : Rat) < ε / 2 by grind) n
    obtain ⟨M, hM, hF⟩ := close_atSum_zOf (a := a) (b := b) ha0 K
    obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => M * (b - a) * boxWidth a b j) (hhalf M) (ε / 2) (by grind)
    have hwm := boxWidth_anti hab (show m0 ≤ n + m0 by constructive_linarith)
    have hMba := yield_product_keeps_sign_above_zero .weak hM (show (0 : Rat) ≤ b - a by grind)
    have hmono := yield_product_monotone_in_one_input .weak .second hwm hMba
    simp only [ProductInput.withFactor] at hmono
    have near := leftSum_near_rise (F := fun x => atSum (zOf x) K) (f := fun x => atRateSum (zOf x) K * zRate x)
      hab hF (n + m0)
    have g1 := leftSum_close (f := fun x => atRateSum (zOf x) K * zRate x) (g := fun x => x⁻¹)
      (e := a⁻¹ * sqTop (zOf a) (zOf b) ^ K) hab (fun t ht1 ht2 => (inv_sub_rate_between ha ht1 ht2 K).2) (n + m0)
    have g2 := leftSum_close (f := fun x => x⁻¹) (g := fun x => atRateSum (zOf x) K * zRate x)
      (e := 0) hab (fun t ht1 ht2 => by have := (inv_sub_rate_between ha ht1 ht2 K).1; grind) (n + m0)
    refine ⟨K, n + m0, hnK, by constructive_linarith, ?_, ?_⟩ <;> grind
  constructor
  · apply le_of_points_with_slack
    intro n ε hε
    obtain ⟨K, m, hnK, hnm, h1, _⟩ := key n ε hε
    exact ⟨_, _, leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) hnm,
      sub_holds (log_holds_atSum hb hnK) (log_holds_atSum ha hnK), by grind⟩
  · apply le_of_points_with_slack
    intro n ε hε
    obtain ⟨K, m, hnK, hnm, _, h2⟩ := key n ε hε
    exact ⟨_, _, sub_holds (log_holds_atSum hb hnK) (log_holds_atSum ha hnK),
      leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) hnm, by grind⟩

/-! ## Stretching the area: log of a product -/

theorem boxWidth_scale (a b c : Rat) : ∀ n, boxWidth (c * a) (c * b) n = c * boxWidth a b n
  | 0 => by simp only [boxWidth]; grind
  | n + 1 => by simp only [boxWidth]; rw [boxWidth_scale a b c n]; grind

/-- Stretching [a, b] by c > 0 leaves the left sums of 1/x as they are: each box gets c times wider and its
    height 1/c times lower. -/
theorem leftSum_reciprocal_scale {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (n : Nat) :
    leftSum (fun x => x⁻¹) (c * a) (c * b) n = leftSum (fun x => x⁻¹) a b n := by
  unfold leftSum
  apply rsum_congr; intro k hk
  obtain ⟨h1, _⟩ := box_inside hab n hk
  have hp : 0 < boxPoint a b n k := by grind
  have e : boxPoint (c * a) (c * b) n k = c * boxPoint a b n k := by
    simp only [boxPoint]; rw [boxWidth_scale]; grind
  rw [e, boxWidth_scale]
  have hcp : 0 < c * boxPoint a b n k := yield_product_keeps_sign_above_zero .strict hc hp
  have i1 : boxPoint a b n k * (boxPoint a b n k)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have i2 : c * boxPoint a b n k * (c * boxPoint a b n k)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (by grind)
  grind

/-- **yield equal area under reciprocal by scaling both ends** (candidate move, query level).
    Layman's: multiply both ends a and b by any c > 0 and the area under 1/x stays the same.
    Formal: for 0 < a ≤ b and c > 0, ∫_{ca}^{cb} dx/x ≈ ∫_a^b dx/x; the left sums are equal box for box.
    Familiar name: scale invariance of dx/x (the substitution x = c u). Mathlib: `integral_comp_mul_left`.
    Was: yield equal area under reciprocal by scaling (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_area_under_reciprocal_by_scaling_both_ends {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    areaUnderReciprocal (c * a) (c * b) (yield_product_keeps_sign_above_zero .strict hc ha)
      (yield_product_monotone_in_one_input .weak .second hab (yield_weak_bound_from_strict_bound hc)) ≈
      areaUnderReciprocal a b ha hab := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  refine ⟨leftSum (fun x => x⁻¹) a b n, ?_, leftSum_holds hab (inv_slope_nonneg ha) (slope_inv ha) (Nat.le_refl n)⟩
  rw [← leftSum_reciprocal_scale ha hab hc n]
  exact leftSum_holds _ (inv_slope_nonneg (yield_product_keeps_sign_above_zero .strict hc ha))
    (slope_inv (yield_product_keeps_sign_above_zero .strict hc ha)) (Nat.le_refl n)

/-- log's rise from ca to cb is its rise from a to b. -/
theorem log_rise_scale {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    sub (log (c * b) (yield_product_keeps_sign_above_zero .strict hc (by grind)))
      (log (c * a) (yield_product_keeps_sign_above_zero .strict hc ha)) ≈ sub (log b (by grind)) (log a ha) :=
  equal_trans (equal_symm (yield_area_under_reciprocal_equal_log_rise _ _))
    (equal_trans (yield_equal_area_under_reciprocal_by_scaling_both_ends ha hab hc)
      (yield_area_under_reciprocal_equal_log_rise ha hab))

/-! ## From brackets to points -/

/-- Two equal numbers: any point of one is within both step-n widths of any point of the other. -/
theorem points_close_of_equal {x y : Bracket Rat} (h : x ≈ y) {n : Nat} {p q : Rat} (hp : x.Holds n p)
    (hq : y.Holds n q) :
    p - q ≤ (x.hi n - x.lo n) + (y.hi n - y.lo n) ∧ q - p ≤ (x.hi n - x.lo n) + (y.hi n - y.lo n) := by
  have h1 := h.1 n
  have h2 := h.2 n
  obtain ⟨a1, a2⟩ := hp
  obtain ⟨b1, b2⟩ := hq
  constructor <;> grind

theorem sub_width (x y : Bracket Rat) (n : Nat) :
    (sub x y).hi n - (sub x y).lo n = (x.hi n - x.lo n) + (y.hi n - y.lo n) := by
  show x.hi n + -y.lo n - (x.lo n + -y.hi n) = _; grind

theorem width_eventually (x : Bracket Rat) {ε : Rat} (hε : 0 < ε) : ∃ N, ∀ m, N ≤ m → x.hi m - x.lo m ≤ ε := by
  obtain ⟨N, hN⟩ := x.narrows ε hε
  exact ⟨N, fun m hm => Rat.le_trans (x.gap_anti hm) hN⟩

/-- **yield log of product equal sum of logs** (candidate move, query level).

    Layman's: log turns times into plus: log(xy) = log x + log y. The area under 1/x from x·q to x·y is the area
    from q to y scaled by x, so it doesn't change; take q = y/(1 + y), below both 1 and y, and the two scaled
    areas leave log(xy) − log x = log y. One statement for all x, y > 0, no cases.

    Formal: for fractions x, y > 0, log(x y) ≈ log x + log y. Familiar name: the product rule of the logarithm.
    Mathlib: `Real.log_mul`. -/
theorem yield_log_of_product_equal_sum_of_logs {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    log (x * y) (yield_product_keeps_sign_above_zero .strict hx hy) ≈ add (log x hx) (log y hy) := by
  have hy1 : 0 < 1 + y := by grind
  have hi := yield_inverse_keeps_sign_above_zero .strict hy1
  have hm : (1 + y) * (1 + y)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hq : 0 < y * (1 + y)⁻¹ := yield_product_keeps_sign_above_zero .strict hy hi
  have hqy : y * (1 + y)⁻¹ ≤ y := by
    have := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hy) (yield_weak_bound_from_strict_bound hi)
    have e : y - y * (1 + y)⁻¹ = y * y * (1 + y)⁻¹ := by grind
    have := yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg y) (yield_weak_bound_from_strict_bound hi)
    grind
  have hq1 : y * (1 + y)⁻¹ ≤ 1 := by
    have := yield_weak_bound_from_strict_bound hi
    have e : 1 - y * (1 + y)⁻¹ = (1 + y)⁻¹ := by grind
    grind
  have E1 := log_rise_scale hq hqy hx
  have E2 := log_rise_scale hq hq1 hx
  simp only [Rat.mul_one] at E2
  have F0 : log (1 : Rat) (by decide) ≈ ofRat (0 : Rat) := BracketConstructiveReals.BracketConstructiveReal.exact (log_one_equal_zero (α := Rat))
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hδ : (0 : Rat) < ε / 12 := by grind
  obtain ⟨N1, w1⟩ := width_eventually (log (x * y) (yield_product_keeps_sign_above_zero .strict hx hy)) hδ
  obtain ⟨N2, w2⟩ := width_eventually (log (x * (y * (1 + y)⁻¹)) (yield_product_keeps_sign_above_zero .strict hx hq)) hδ
  obtain ⟨N3, w3⟩ := width_eventually (log y hy) hδ
  obtain ⟨N4, w4⟩ := width_eventually (log (y * (1 + y)⁻¹) hq) hδ
  obtain ⟨N5, w5⟩ := width_eventually (log x hx) hδ
  obtain ⟨N6, w6⟩ := width_eventually (log (1 : Rat) (by decide)) hδ
  let N := n + N1 + N2 + N3 + N4 + N5 + N6
  have v1 := w1 N (by omega); have v2 := w2 N (by omega); have v3 := w3 N (by omega)
  have v4 := w4 N (by omega); have v5 := w5 N (by omega); have v6 := w6 N (by omega)
  have c1 := points_close_of_equal E1 (sub_holds (holds_lo _ N) (holds_lo _ N)) (sub_holds (holds_lo _ N) (holds_lo _ N))
  have c2 := points_close_of_equal E2 (sub_holds (holds_lo _ N) (holds_lo _ N)) (sub_holds (holds_lo _ N) (holds_lo _ N))
  have c3 := points_close_of_equal F0 (holds_lo _ N) (ofRat_holds 0 N)
  rw [sub_width, sub_width] at c1 c2
  have z0 : (ofRat (0 : Rat)).hi N - (ofRat (0 : Rat)).lo N = 0 := by show (0 : Rat) - 0 = 0; grind
  rw [z0] at c3
  refine ⟨_, _, holds_lo_later _ (show n ≤ N by omega),
    add_holds (holds_lo_later _ (show n ≤ N by omega)) (holds_lo_later _ (show n ≤ N by omega)), ?_, ?_⟩ <;> grind

end Moves.Limits.AreaLog
