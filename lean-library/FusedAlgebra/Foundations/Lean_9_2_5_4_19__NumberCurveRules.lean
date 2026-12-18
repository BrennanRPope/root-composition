/-
# The rules for number curves (9.2.5.4.19)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_19__number-curve-rules/

  Brennan (Dec 13, 2026): "Yes let's go!", to Gamma at fractional points. This is step 1 of that run: the rules of
  step 2 (9.2.5.4.15: add, scale, order, split) for curves whose heights are numbers (9.2.5.4.16), such as e^(−t).
  Fractional Gamma needs them: the area out to farther ends is compared piece by piece, and the rule
  Γ(s + 1) = s · Γ(s) subtracts one area from another.

  The picture: a number curve is a run of fraction curves closing in on it. Each rule already holds for every fraction
  curve of the run, and the run's gap carries the rule over to the number curve. Order is the one with a step of its
  own: if one number curve's heights are never above another's, then curve k of the first is never more than the two
  gaps above curve k of the second (`approx_le_of_values_le`), and the gaps shrink to nothing. Two curves with the same
  heights have the same area, however they are held (`area_equal_of_values_equal`). One argument for every curve; no
  case split.

  Known math: all of it (linearity, monotonicity and additivity of the integral of a uniform limit). Mathlib:
  `intervalIntegral.integral_add`, `integral_const_mul`, `integral_mono_on`, `integral_add_adjacent_intervals`. Ours:
  the same on brackets of fractions in core Lean, with every rate written down. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma

namespace Moves.Limits.NumberCurveRules

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves CircleOp.E Moves

open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## A number at most another, from close points -/

/-- If at every step, for every slack ε > 0, some point of x's bracket is at most some point of y's bracket plus ε,
    then x ≤ y. -/
theorem le_of_points_with_slack {x y : Bracket α}
    (h : ∀ n (ε : α), 0 < ε → ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p ≤ q + ε) : x ≤ y := by
  intro n
  by_cases hc : x.lo n ≤ y.hi n
  · exact hc
  · obtain ⟨p, q, hp, hq, h1⟩ := h n ((x.lo n - y.hi n) / 2) (by constructive_linarith)
    have := hp.1; have := hq.2; constructive_linarith

/-- A run that at least halves and stays at or above 0 never grows. -/
theorem halving_antitone {g : Nat → α} (hhalf : ∀ j, g (j + 1) * 2 ≤ g j) (hnn : ∀ j, 0 ≤ g j) {j m : Nat}
    (h : j ≤ m) : g m ≤ g j :=
  antitone_of_step g (fun i => by have := hhalf i; have := hnn (i + 1); constructive_linarith) h

end Moves.Limits.NumberCurveRules

namespace Moves.Limits.NumberCurves.NumberCurve

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurveRules CircleOp.E Moves


open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

variable {a b : α}

/-! ## Heights: the value's cuts -/

/-- The value's lower cut at step m is at least curve m's height less gap m. -/
theorem value_lo_ge (c : NumberCurve a b) (t : α) (ht : a ≤ t ∧ t ≤ b) (m : Nat) :
    c.approx m t - c.gap m ≤ (c.value t ht).lo m :=
  le_runMax (fun k => c.approx k t - c.gap k) m m (Nat.le_refl m)

/-- The value's upper cut at step m is at most curve m's height plus gap m. -/
theorem value_hi_le (c : NumberCurve a b) (t : α) (ht : a ≤ t ∧ t ≤ b) (m : Nat) :
    (c.value t ht).hi m ≤ c.approx m t + c.gap m :=
  runMin_le (fun k => c.approx k t + c.gap k) m m (Nat.le_refl m)

/-- If c's heights are never above d's, curve m of c is at most curve m of d plus the two gaps. -/
theorem approx_le_of_values_le (c d : NumberCurve a b)
    (hv : ∀ t (ht : a ≤ t ∧ t ≤ b), c.value t ht ≤ d.value t ht) (m : Nat) (t : α) (ha : a ≤ t) (hb : t ≤ b) :
    c.approx m t ≤ d.approx m t + (c.gap m + d.gap m) := by
  have h := hv t ⟨ha, hb⟩ m
  have h1 := c.value_lo_ge t ⟨ha, hb⟩ m
  have h2 := d.value_hi_le t ⟨ha, hb⟩ m
  constructive_linarith

/-! ## Restricting to a smaller interval -/

/-- **A number curve on a smaller interval**: the same run of fraction curves, slope and gaps, on [a', b'] inside
    [a, b]. -/
def restrict (c : NumberCurve a b) (a' b' : α) (ha : a ≤ a') (hb : b' ≤ b) : NumberCurve a' b' where
  approx := c.approx
  slope := c.slope
  slope_nonneg := c.slope_nonneg
  approx_slope k := fun x y hx hxy hy => c.approx_slope k x y (by constructive_linarith) hxy (by constructive_linarith)
  gap := c.gap
  gap_half := c.gap_half
  close k m h t h1 h2 := c.close k m h t (by constructive_linarith) (by constructive_linarith)

/-- The restricted curve has the same heights. -/
theorem value_restrict (c : NumberCurve a b) (a' b' : α) (ha : a ≤ a') (hb : b' ≤ b) (t : α)
    (ht : a' ≤ t ∧ t ≤ b') : (c.restrict a' b' ha hb).value t ht = c.value t ⟨by constructive_linarith, by constructive_linarith⟩ := rfl

/-! ## Order -/

/-- The two gaps times the length at least halve at every step. -/
theorem gaps_length_half (c d : NumberCurve a b) (hab : a ≤ b) (j : Nat) :
    (c.gap (j + 1) + d.gap (j + 1)) * (b - a) * 2 ≤ (c.gap j + d.gap j) * (b - a) := by
  have hc := c.gap_half j
  have hd := d.gap_half j
  have m := yield_product_monotone_in_one_input .weak .first
    (show (c.gap (j + 1) + d.gap (j + 1)) * 2 ≤ c.gap j + d.gap j by constructive_linarith) (show (0 : α) ≤ b - a by constructive_linarith)
  simp only [ProductInput.withFactor, Strictness.bound] at m
  constructive_linarith

theorem gaps_length_nonneg (c d : NumberCurve a b) (hab : a ≤ b) (j : Nat) :
    0 ≤ (c.gap j + d.gap j) * (b - a) :=
  yield_product_keeps_sign_above_zero .weak (by have := c.gap_nonneg hab j; have := d.gap_nonneg hab j; constructive_linarith)
    (show (0 : α) ≤ b - a by constructive_linarith)

end Moves.Limits.NumberCurves.NumberCurve

namespace Moves.Limits.NumberCurveRules

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves CircleOp.E Moves


open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **yield area monotone in curve** (candidate move, query level; merges the number-curve and fraction-curve forms,
    Brennan's move review, Dec 14, 2026). Settings: curves whose heights are numbers (this theorem); fraction curves
    (`IntegralRules.yield_area_monotone_in_curve_of_fraction_curves`); box heights
    (`SwapOrder.yield_area_monotone_in_curve_of_box_heights`, page 9.2.5.4.38; merged Brennan, Dec 14, 2026: "Just
    having different parameters").
    Was: yield area of number curve monotone in heights; for the box-heights setting, yield area of box heights
    monotone in heights.

    Layman's: a curve whose heights are numbers, and that is never above another such curve, has no more area under
    it. The same rule as for fraction curves (**yield area monotone in curve**); the fraction curves that close in on
    each one carry it over.

    Formal: for number curves c and d on [a, b] with value c t ≤ value d t at every t in [a, b],
    area c ≤ area d. Curve m of c is at most curve m of d plus the two gaps (`approx_le_of_values_le`), so their left
    sums differ by at most (gap c m + gap d m)(b − a), which goes to 0. Familiar name: the integral keeps order
    (monotonicity). Mathlib: `intervalIntegral.integral_mono_on`.
    Example: `area_equal_of_values_equal` (two ways of holding one curve give one area). -/
theorem yield_area_monotone_in_curve {a b : α} (c d : NumberCurve a b) (hab : a ≤ b)
    (hv : ∀ t (ht : a ≤ t ∧ t ≤ b), c.value t ht ≤ d.value t ht) : c.area hab ≤ d.area hab := by
  apply le_of_points_with_slack
  intro n ε hε
  obtain ⟨k, hk⟩ := halving_to_zero (fun j => (c.gap j + d.gap j) * (b - a)) (c.gaps_length_half d hab) ε hε
  have hanti := halving_antitone (c.gaps_length_half d hab) (c.gaps_length_nonneg d hab)
    (show k ≤ n + k by constructive_linarith)
  have hl := leftSum_close (f := d.approx (n + k)) (g := c.approx (n + k)) (e := c.gap (n + k) + d.gap (n + k)) hab
    (fun t h1 h2 => by have := c.approx_le_of_values_le d hv (n + k) t h1 h2; constructive_linarith) (n + k)
  refine ⟨leftSum (c.approx (n + k)) a b (n + k), leftSum (d.approx (n + k)) a b (n + k),
    c.area_holds hab (by constructive_linarith), d.area_holds hab (by constructive_linarith), ?_⟩
  constructive_linarith

/-- **Same heights, same area**: two number curves on [a, b] whose heights are equal numbers at every t have equal
    areas, however their fraction curves are chosen. Order both ways. -/
theorem area_equal_of_values_equal {a b : α} (c d : NumberCurve a b) (hab : a ≤ b)
    (hv : ∀ t (ht : a ≤ t ∧ t ≤ b), c.value t ht ≈ d.value t ht) : c.area hab ≈ d.area hab :=
  ⟨yield_area_monotone_in_curve c d hab (fun t ht => (hv t ht).1),
    yield_area_monotone_in_curve d c hab (fun t ht => (hv t ht).2)⟩

/-! ## Split at any point -/

/-- For one fraction curve with slope bound L on [a, c], the left sum on [a, c] is within the three error bars
    (doubled) of the left sums on [a, b] and [b, c] added. From the split rule of step 2 at one step. -/
theorem leftSum_split_close {f : α → α} {a b c L : α} (hab : a ≤ b) (hbc : b ≤ c) (hL : 0 ≤ L)
    (hf : SlopeBound f a c L) (m : Nat) :
    leftSum f a c m - (leftSum f a b m + leftSum f b c m) ≤
        2 * (errBar a c L m + errBar a b L m + errBar b c L m) ∧
      leftSum f a b m + leftSum f b c m - leftSum f a c m ≤
        2 * (errBar a c L m + errBar a b L m + errBar b c L m) := by
  have hE := yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve hab hbc hL hf
  obtain ⟨p, hp1, hp2⟩ := shared_point_of_equal hE m
  simp only [Holds, areaUnder, add] at hp1 hp2
  have := errBar_nonneg (OrderedFieldFacts.le_trans hab hbc) hL m
  have := errBar_nonneg hab hL m
  have := errBar_nonneg hbc hL m
  constructor <;> constructive_linarith

/-- The doubled sum of three error bars halves at every step. -/
theorem three_errBars_half (a b c L : α) (j : Nat) :
    2 * (errBar a c L (j + 1) + errBar a b L (j + 1) + errBar b c L (j + 1)) * 2 ≤
      2 * (errBar a c L j + errBar a b L j + errBar b c L j) := by
  have h1 := errBar_half a c L j
  have h2 := errBar_half a b L j
  have h3 := errBar_half b c L j
  constructive_linarith

/-- **yield equal area and sum of areas split at point** (candidate move, query level; merges the number-curve,
    fraction-curve and box-heights forms, Brennan's move review, Dec 14, 2026: "Merge them"). Settings: curves whose
    heights are numbers (this theorem); fraction curves
    (`IntegralRules.yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve`); box heights
    (`GammaOfNumber.yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights`, was yield area over joined
    intervals equal sum of areas). Was: yield equal area of number curve and sum of areas split at point.

    Layman's: for a curve whose heights are numbers, the area from a to c is the area from a to b plus the area from
    b to c, for any fraction b in between. The same rule as for fraction curves (**yield equal area and sum of areas
    split at point**), carried over by the fraction curves that close in on it.

    Formal: for a number curve c on [a, e] and a ≤ b ≤ e, area c ≈ area (c on [a, b]) + area (c on [b, e])
    (`NumberCurve.restrict`). Familiar name: the integral is additive over adjacent intervals. Mathlib:
    `intervalIntegral.integral_add_adjacent_intervals`.
    Example: the area under e^(−u^q) out to a far end is the area out to a nearer end plus the stretch between. -/
theorem yield_equal_area_and_sum_of_areas_split_at_point {a b e : α} (c : NumberCurve a e)
    (hab : a ≤ b) (hbe : b ≤ e) :
    c.area (OrderedFieldFacts.le_trans hab hbe) ≈
      add ((c.restrict a b (OrderedFieldFacts.le_refl) hbe).area hab) ((c.restrict b e hab (OrderedFieldFacts.le_refl)).area hbe) := by
  have hae : a ≤ e := OrderedFieldFacts.le_trans hab hbe
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨k, hk⟩ := halving_to_zero
    (fun j => 2 * (errBar a e c.slope j + errBar a b c.slope j + errBar b e c.slope j))
    (three_errBars_half a b e c.slope) ε hε
  have hnn : ∀ j, 0 ≤ 2 * (errBar a e c.slope j + errBar a b c.slope j + errBar b e c.slope j) := fun j => by
    have := errBar_nonneg hae c.slope_nonneg j
    have := errBar_nonneg hab c.slope_nonneg j
    have := errBar_nonneg hbe c.slope_nonneg j
    constructive_linarith
  have hanti := halving_antitone (three_errBars_half a b e c.slope) hnn (show k ≤ n + k by constructive_linarith)
  have hs := leftSum_split_close hab hbe c.slope_nonneg (c.approx_slope (n + k)) (n + k)
  refine ⟨leftSum (c.approx (n + k)) a e (n + k),
    leftSum (c.approx (n + k)) a b (n + k) + leftSum (c.approx (n + k)) b e (n + k),
    c.area_holds hae (by constructive_linarith),
    add_holds ((c.restrict a b (OrderedFieldFacts.le_refl) hbe).area_holds hab (by constructive_linarith))
      ((c.restrict b e hab (OrderedFieldFacts.le_refl)).area_holds hbe (by constructive_linarith)), ?_, ?_⟩ <;> constructive_linarith

/-! ## Add and scale -/

end Moves.Limits.NumberCurveRules

namespace Moves.Limits.NumberCurves.NumberCurve

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurveRules CircleOp.E Moves


open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

variable {a b : α}

/-- **The sum of two number curves**: curve k is the sum of the two curves k; slopes and gaps add. -/
def add (c d : NumberCurve a b) : NumberCurve a b where
  approx k t := c.approx k t + d.approx k t
  slope := c.slope + d.slope
  slope_nonneg := by have := c.slope_nonneg; have := d.slope_nonneg; constructive_linarith
  approx_slope k := fun x y hx hxy hy => by
    have h1 := c.approx_slope k x y hx hxy hy
    have h2 := d.approx_slope k x y hx hxy hy
    dsimp only; constructor <;> constructive_linarith
  gap k := c.gap k + d.gap k
  gap_half k := by have := c.gap_half k; have := d.gap_half k; constructive_linarith
  close k m h t h1 h2 := by
    have := c.close k m h t h1 h2
    have := d.close k m h t h1 h2
    constructor <;> constructive_linarith

/-- **A number curve scaled by a fraction r**: curve k is r times curve k; slope and gaps scale by the size of r. -/
def scale (c : NumberCurve a b) (r : α) : NumberCurve a b where
  approx k t := r * c.approx k t
  slope := size r * c.slope
  slope_nonneg := yield_product_keeps_sign_above_zero .weak (size_nonneg r) c.slope_nonneg
  approx_slope k := fun x y hx hxy hy => by
    have s := c.approx_slope k x y hx hxy hy
    have hr : -size r ≤ r ∧ r ≤ size r := by unfold size; split <;> constructor <;> constructive_linarith
    have w := mul_within hr (v := c.approx k y - c.approx k x) (V := c.slope * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩
    dsimp only; constructor <;> constructive_linarith
  gap k := size r * c.gap k
  gap_half k := by
    have m := yield_product_monotone_in_one_input .weak .second (c.gap_half k) (size_nonneg r)
    simp only [ProductInput.withFactor, Strictness.bound] at m
    constructive_linarith
  close k m h t h1 h2 := by
    have cl := c.close k m h t h1 h2
    have hr : -size r ≤ r ∧ r ≤ size r := by unfold size; split <;> constructor <;> constructive_linarith
    have w := mul_within hr (v := c.approx m t - c.approx k t) (V := c.gap k) ⟨by constructive_linarith, by constructive_linarith⟩
    constructor <;> constructive_linarith

/-- **The same curve, one step along the run**: curve k is the old curve k + 1. -/
def shift (c : NumberCurve a b) : NumberCurve a b where
  approx k := c.approx (k + 1)
  slope := c.slope
  slope_nonneg := c.slope_nonneg
  approx_slope k := c.approx_slope (k + 1)
  gap k := c.gap (k + 1)
  gap_half k := c.gap_half (k + 1)
  close k m h t h1 h2 := c.close (k + 1) (m + 1) (by constructive_linarith) t h1 h2

/-- One step along the run, the heights are the same numbers. -/
theorem value_shift (c : NumberCurve a b) (t : α) (ht : a ≤ t ∧ t ≤ b) : c.shift.value t ht ≈ c.value t ht :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c.approx (n + 1) t, c.shift.value_holds t ht (Nat.le_refl n), c.value_holds t ht (by constructive_linarith)⟩

end Moves.Limits.NumberCurves.NumberCurve

namespace Moves.Limits.NumberCurveRules

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves CircleOp.E Moves


open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **yield equal area of sum and sum of areas** (candidate move, query level; merges the number-curve and
    fraction-curve forms, Brennan's move review, Dec 14, 2026: "Merge them"). Settings: curves whose heights are
    numbers (this theorem); fraction curves (`IntegralRules.yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves`).
    Was: yield equal area of sum of number curves and sum of areas.

    Layman's: the area under the sum of two curves whose heights are numbers is the sum of their areas. The same rule
    as for fraction curves (**yield equal area of sum and sum of areas**), one fraction curve at a time.

    Formal: for number curves c and d on [a, b], area (c + d) ≈ area c + area d (`NumberCurve.add`). At every step
    the left sum of the sum is the sum of the left sums (`leftSum_add`), one point inside both brackets. Familiar
    name: the integral is additive (linearity). Mathlib: `intervalIntegral.integral_add`.
    Example: the area under u^(n+q) e^(−u^q) − ((n + 1)/q) uⁿ e^(−u^q), in the rule Γ(s + 1) = s · Γ(s). -/
theorem yield_equal_area_of_sum_and_sum_of_areas {a b : α} (c d : NumberCurve a b)
    (hab : a ≤ b) : (c.add d).area hab ≈ add (c.area hab) (d.area hab) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨leftSum (c.approx n) a b n + leftSum (d.approx n) a b n,
      leftSum_add (c.approx n) (d.approx n) a b n ▸ (c.add d).area_holds hab (Nat.le_refl n),
      add_holds (c.area_holds hab (Nat.le_refl n)) (d.area_holds hab (Nat.le_refl n))⟩

/-- **yield equal area of scaled curve and scaled area** (candidate move, query level; merges the number-curve and
    fraction-curve forms, Brennan's move review, Dec 14, 2026: "Merge all three"). Settings: curves whose heights are
    numbers (this theorem); fraction curves
    (`IntegralRules.yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve`).
    Was: yield equal area of scaled number curve and scaled area.

    Layman's: stretch a curve whose heights are numbers by a fraction r, and its area stretches by r (flipping sign
    when r is negative). The same rule as for fraction curves (**yield equal area of scaled curve and scaled area**).

    Formal: for a number curve c on [a, b] and a fraction r, area (r · c) ≈ r · area c (`NumberCurve.scale`).
    Familiar name: constants come out of the integral. Mathlib: `intervalIntegral.integral_const_mul`.
    Example: ((n + 1)/q) times the area under uⁿ e^(−u^q), in the rule Γ(s + 1) = s · Γ(s). -/
theorem yield_equal_area_of_scaled_curve_and_scaled_area {a b : α} (c : NumberCurve a b) (r : α)
    (hab : a ≤ b) : (c.scale r).area hab ≈ scale r (c.area hab) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨r * leftSum (c.approx n) a b n,
      leftSum_scale r (c.approx n) a b n ▸ (c.scale r).area_holds hab (Nat.le_refl n),
      scale_holds r (c.area_holds hab (Nat.le_refl n))⟩

/-- One step along the run, the area is the same. -/
theorem area_shift {a b : α} (c : NumberCurve a b) (hab : a ≤ b) : c.shift.area hab ≈ c.area hab :=
  area_equal_of_values_equal _ _ hab (fun t ht => c.value_shift t ht)

/-! ## First check: the area under e^(−t) from 1 to 2 -/

/-- If L + R is S and L is T, then R is S − T. -/
theorem right_equal_sub_of_add_equal {L R S T : Bracket α} (h : add L R ≈ S) (hL : L ≈ T) : R ≈ sub S T := by
  have r1 : R ≈ sub (add L R) L := by
    apply yield_equal_by_close_points_at_every_step
    intro n ε hε
    refine ⟨R.lo n, (L.lo n + R.lo n) + -L.lo n, holds_lo R n, ?_, ?_, ?_⟩
    · exact add_holds (add_holds (holds_lo L n) (holds_lo R n)) (neg_holds (holds_lo L n))
    · constructive_linarith
    · constructive_linarith
  exact equal_trans r1 (add_congr h (neg_congr hL))

/-- **∫₁² e^(−t) dt = e^(−1) − e^(−2)**: split the area from 0 to 2 at 1; the piece from 0 to 1 is the curve on
    [0, 1] held another way, with the same heights. -/
theorem area_under_exp_neg_from_one_to_two :
    ((expNegCurve (2 : α) (by constructive_linarith)).restrict 1 2 (by constructive_linarith) (OrderedFieldFacts.le_refl)).area (by constructive_linarith) ≈
      sub (sub (ofRat (1 : α)) (exp (-2 : α))) (sub (ofRat (1 : α)) (exp (-1 : α))) := by
  have h2 : (0 : α) ≤ 2 := by constructive_linarith
  have h1 : (0 : α) ≤ 1 := by constructive_linarith
  have h12 : (1 : α) ≤ 2 := by constructive_linarith
  have hs := yield_equal_area_and_sum_of_areas_split_at_point (expNegCurve 2 h2) h1 h12
  have hall := area_under_exp_neg_from_zero 2 h2
  have hleft : ((expNegCurve 2 h2).restrict 0 1 (OrderedFieldFacts.le_refl) h12).area h1 ≈ (expNegCurve 1 h1).area h1 :=
    area_equal_of_values_equal _ _ h1 (fun t ht => by
      rw [NumberCurve.value_restrict]
      exact equal_trans (expNegCurve_value_equal_exp 2 h2 t _) (equal_symm (expNegCurve_value_equal_exp 1 h1 t ht)))
  have h01 := equal_trans hleft (area_under_exp_neg_from_zero 1 h1)
  have e1 : add (((expNegCurve 2 h2).restrict 0 1 (OrderedFieldFacts.le_refl) h12).area h1)
      (((expNegCurve 2 h2).restrict 1 2 h1 (OrderedFieldFacts.le_refl)).area h12) ≈ sub (ofRat (1 : α)) (exp (-2 : α)) :=
    equal_trans (equal_symm hs) hall
  exact right_equal_sub_of_add_equal e1 h01

end Moves.Limits.NumberCurveRules
