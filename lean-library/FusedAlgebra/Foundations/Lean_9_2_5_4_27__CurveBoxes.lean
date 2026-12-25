import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas

/-!
# Number curves and box areas agree (page 9.2.5.4.27)

Brennan, Dec 14, 2026: "Yes, build those" (negative powers, then Γ written as an integral over t). Page 9.2.5.4.16
gives an area to a number curve (curves of fractions closing in) through left sums; page 9.2.5.4.26 gives an area to
number heights through floor and ceiling boxes. Here the two meet: a number curve's area sits over every honest floor
sum and under every honest ceiling sum of its values, for any cutting of [a, b]
(`yield_number_curve_area_between_lower_and_upper_box_sums`). So where both apply they give the same number
(`yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights`).

The proof: curve m, nudged up by its slope times a box and by its gap, is an honest ceiling on the m-th grid; nudged
down, an honest floor. The merge of page 9.2.5.4.26 puts any floor sum under the first and any ceiling sum over the
second, and the nudges shrink to 0 as m grows.

Known math: a Riemann integrable function's integral lies between its lower and upper Darboux sums. Mathlib:
`intervalIntegral`, `MeasureTheory.integral_mono`. Ours: on brackets of fractions in core Lean, no `sorry`.
-/

namespace Moves.Limits.CurveBoxes

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas CircleOp.E Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Boxes of height f(left end) + K on the m-th grid add up to the left sum plus K·(b − a). -/
theorem gridSum_shift {a b : α} (f : α → α) (K : α) (n : Nat) :
    gridSum a b (fun x _ => f x + K) n = leftSum f a b n + K * (b - a) := by
  have h1 := rsum_sub (fun k => (f (boxPoint a b n k) + K) * boxWidth a b n)
    (fun k => boxWidth a b n * f (boxPoint a b n k)) (boxCount n)
  have h2 : rsum (fun k => (f (boxPoint a b n k) + K) * boxWidth a b n - boxWidth a b n * f (boxPoint a b n k))
      (boxCount n) = rsum (fun _ => K * boxWidth a b n) (boxCount n) :=
    rsum_congr _ (fun k _ => by constructive_ring)
  have h3 := rsum_of_constant (K * boxWidth a b n) (boxCount n)
  have h4 := boxWidth_mul_count a b n
  unfold gridSum; unfold leftSum at *
  have e : (boxCount n : α) * (K * boxWidth a b n) = K * (boxWidth a b n * (boxCount n : α)) := by constructive_ring
  rw [h4] at e
  constructive_linarith

/-- The even grid's pieces, from a, all pass a test that each box passes. -/
theorem grid_pieces_from_start {a b : α} (hab : a ≤ b) (n : Nat) (h : α → α → α) (P : α → α → α → Prop)
    (hP : ∀ k, k < boxCount n →
      P (boxPoint a b n k) (boxPoint a b n (k + 1)) (h (boxPoint a b n k) (boxPoint a b n (k + 1)))) :
    Pieces a b P a (gridPieces a b n h 0 (boxCount n)) := by
  have := gridPieces_ok hab n h P hP (boxCount n) 0 (by constructive_linarith)
  rwa [boxPoint_zero] at this

variable {a b : α}


/-- The nudge at step m: slope times a box, plus the gap, across [a, b]. -/
def nudge (c : NumberCurve a b) (m : Nat) : α := (c.slope * boxWidth a b m + c.gap m) * (b - a)

theorem nudge_nonneg (c : NumberCurve a b) (hab : a ≤ b) (m : Nat) : 0 ≤ nudge c m := by
  have h1 := boxWidth_nonneg hab m
  have h2 := NumberCurve.gap_nonneg c hab m
  have h3 : 0 ≤ c.slope * boxWidth a b m := OrderedFieldFacts.mul_nonneg c.slope_nonneg h1
  exact OrderedFieldFacts.mul_nonneg (show 0 ≤ c.slope * boxWidth a b m + c.gap m by constructive_linarith)
    (show (0 : α) ≤ b - a by constructive_linarith)

theorem nudge_half (c : NumberCurve a b) (hab : a ≤ b) (m : Nat) : nudge c (m + 1) * 2 ≤ nudge c m := by
  have hg := c.gap_half m
  have hw : boxWidth a b (m + 1) * 2 = boxWidth a b m := by simp only [boxWidth]; constructive_linarith
  have hba : (0 : α) ≤ b - a := by constructive_linarith
  unfold nudge
  have : (b - a) * (c.slope * boxWidth a b (m + 1) * 2 + c.gap (m + 1) * 2) ≤
      (b - a) * (c.slope * boxWidth a b m + c.gap m) := OrderedFieldFacts.mul_le_mul_of_nonneg_left
    (show c.slope * boxWidth a b (m + 1) * 2 + c.gap (m + 1) * 2 ≤ c.slope * boxWidth a b m + c.gap m by
      rw [← hw]; constructive_linarith) hba
  constructive_linarith

/-- Curve m, nudged up, is an honest ceiling on every piece of [a, b]. -/
theorem curve_ceiling_ok (c : NumberCurve a b) (m : Nat) (x y : α) (hx : a ≤ x)
    (hw : y - x ≤ boxWidth a b m) :
    IsCeilingOn c.value x y (c.approx m x + (c.slope * boxWidth a b m + c.gap m)) := fun t ht hxt hty k => by
  have h1 := (c.value t ht).lo_le_hi_any k m
  have h2 := NumberCurve.value_hi_le c t ht m
  have h3 := (c.approx_slope m x t hx hxt ht.2).1
  have h4 : c.slope * (t - x) ≤ c.slope * boxWidth a b m :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left (show t - x ≤ boxWidth a b m by constructive_linarith) c.slope_nonneg
  show (c.value t ht).lo k ≤ c.approx m x + (c.slope * boxWidth a b m + c.gap m)
  constructive_linarith

/-- Curve m, nudged down, is an honest floor on every piece of [a, b]. -/
theorem curve_floor_ok (c : NumberCurve a b) (m : Nat) (x y : α) (hx : a ≤ x)
    (hw : y - x ≤ boxWidth a b m) :
    IsFloorOn c.value x y (c.approx m x + -(c.slope * boxWidth a b m + c.gap m)) := fun t ht hxt hty k => by
  have h1 := (c.value t ht).lo_le_hi_any m k
  have h2 := NumberCurve.value_lo_ge c t ht m
  have h3 := (c.approx_slope m x t hx hxt ht.2).2
  have h4 : c.slope * (t - x) ≤ c.slope * boxWidth a b m :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left (show t - x ≤ boxWidth a b m by constructive_linarith) c.slope_nonneg
  show c.approx m x + -(c.slope * boxWidth a b m + c.gap m) ≤ (c.value t ht).hi k
  constructive_linarith


/-- A nudge as small as asked, at any step from n on. -/
theorem nudge_small (c : NumberCurve a b) (hab : a ≤ b) (n : Nat) {ε : α} (hε : 0 < ε) :
    ∃ m, n ≤ m ∧ nudge c m ≤ ε := by
  obtain ⟨m0, hm0⟩ := halving_to_zero (nudge c) (nudge_half c hab) ε hε
  exact ⟨max n m0, Nat.le_max_left n m0,
    OrderedFieldFacts.le_trans (halving_antitone (nudge_half c hab) (nudge_nonneg c hab) (Nat.le_max_right n m0)) hm0⟩

/-- Any honest floor sum of a number curve's values, over any cutting of [a, b], is under its area. -/
theorem floor_sum_le_curve_area (c : NumberCurve a b) (hab : a ≤ b) {L : List (α × α × α × α)}
    (hL : Pieces a b (IsFloorOn c.value) a L) (he : pieceEnd a L = b) : ofRat (pieceSum a L) ≤ c.area hab :=
  le_of_points_with_slack fun n ε hε => by
    obtain ⟨m, hnm, hm⟩ := nudge_small c hab n hε
    refine ⟨pieceSum a L, leftSum (c.approx m) a b m, ofRat_holds _ n, c.area_holds hab hnm, ?_⟩
    have hU := grid_pieces_from_start hab m (fun x _ => c.approx m x + (c.slope * boxWidth a b m + c.gap m))
      (IsCeilingOn c.value) (fun k hk => by
        have h1 := boxPoint_in hab m (show k ≤ boxCount m by constructive_linarith)
        have h2 := boxPoint_in hab m (show k + 1 ≤ boxCount m by constructive_linarith)
        have h3 := boxPoint_succ a b m k
        have h4 := boxWidth_nonneg hab m
        exact curve_ceiling_ok c m _ _ h1.1 (by constructive_linarith))
    have hm' := yield_lower_box_sum_at_most_upper_box_sum c.value hL hU (by rw [he, gridPieces_end'])
    rw [← gridSum_eq_pieceSum, gridSum_shift] at hm'
    unfold nudge at hm
    constructive_linarith

/-- A number curve's area is under any honest ceiling sum of its values, over any cutting of [a, b]. -/
theorem curve_area_le_ceiling_sum (c : NumberCurve a b) (hab : a ≤ b) {U : List (α × α × α × α)}
    (hU : Pieces a b (IsCeilingOn c.value) a U) (he : pieceEnd a U = b) : c.area hab ≤ ofRat (pieceSum a U) :=
  le_of_points_with_slack fun n ε hε => by
    obtain ⟨m, hnm, hm⟩ := nudge_small c hab n hε
    refine ⟨leftSum (c.approx m) a b m, pieceSum a U, c.area_holds hab hnm, ofRat_holds _ n, ?_⟩
    have hL := grid_pieces_from_start hab m (fun x _ => c.approx m x + -(c.slope * boxWidth a b m + c.gap m))
      (IsFloorOn c.value) (fun k hk => by
        have h1 := boxPoint_in hab m (show k ≤ boxCount m by constructive_linarith)
        have h2 := boxPoint_in hab m (show k + 1 ≤ boxCount m by constructive_linarith)
        have h3 := boxPoint_succ a b m k
        have h4 := boxWidth_nonneg hab m
        exact curve_floor_ok c m _ _ h1.1 (by constructive_linarith))
    have hm' := yield_lower_box_sum_at_most_upper_box_sum c.value hL hU (by rw [he, gridPieces_end'])
    rw [← gridSum_eq_pieceSum, gridSum_shift] at hm'
    unfold nudge at hm
    constructive_linarith

/-- **yield number curve area between lower and upper box sums** (candidate move, query level).

    Layman's: boxes that stand under a curve never add up to more than the area under it, and boxes that cover it
    never add up to less, however [a, b] is cut. Use it to trap an area between two box sums you can work out.

    Formal: for a number curve c on [a, b], honest floor pieces L and ceiling pieces U of c's values, each cutting
    [a, b] from a to b, ⌜pieceSum L⌝ ≤ area c ≤ ⌜pieceSum U⌝. Known: the integral lies between the lower and upper
    Darboux sums; with one box, the mean value inequality for integrals (the one-box setting,
    `GammaTFormToInfinity.yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box`, was yield number
    curve area between height bounds times width). Mathlib: `MeasureTheory.integral_mono`, `intervalIntegral.integral_mono_on`.
    Standard terms: Darboux integral squeezed by lower and upper sums (analysis; Mathlib `intervalIntegral`); quadrature with an error bound (numerical computing, engineering).
    Was: yield number curve area between floor and ceiling box sums (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_number_curve_area_between_lower_and_upper_box_sums (c : NumberCurve a b) (hab : a ≤ b)
    {L U : List (α × α × α × α)} (hL : Pieces a b (IsFloorOn c.value) a L) (heL : pieceEnd a L = b)
    (hU : Pieces a b (IsCeilingOn c.value) a U) (heU : pieceEnd a U = b) :
    ofRat (pieceSum a L) ≤ c.area hab ∧ c.area hab ≤ ofRat (pieceSum a U) :=
  ⟨floor_sum_le_curve_area c hab hL heL, curve_area_le_ceiling_sum c hab hU heU⟩

/-- **yield equal area of number curve and box heights by pointwise equal heights** (candidate move, query level).

    Layman's: when box heights and a number curve give the same height at every point, the box area and the curve's
    area are the same number. Use it to move an area from one way of building it to the other.

    Formal: for a number curve c and box heights B on [a, b] with B.height t ≈ value c t at every t,
    area c ≈ B.area. Known: the Riemann and Darboux integrals agree. Mathlib: `intervalIntegral`.
    Was: yield equal area of number curve and box heights (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights (c : NumberCurve a b) (hab : a ≤ b) (B : BoxHeights a b)
    (hH : ∀ t ht, B.height t ht ≈ c.value t ht) : c.area hab ≈ B.area :=
  Bracket.equal_symm (B.yield_equal_area_of_box_heights_by_squeeze (c.area hab) fun n m => by
    have hL := grid_pieces_from_start hab n (B.floor m) (IsFloorOn c.value) (fun k hk => by
      have h1 := boxPoint_in hab n (show k ≤ boxCount n by constructive_linarith)
      have h2 := boxPoint_in hab n (show k + 1 ≤ boxCount n by constructive_linarith)
      have h3 := boxPoint_mono hab n (show k ≤ k + 1 by constructive_linarith)
      exact fun t ht hxt hty => Bracket.le_trans (B.floor_ok m _ _ h1.1 h3 h2.2 t ht hxt hty) (hH t ht).1)
    have hU := grid_pieces_from_start hab n (B.ceiling m) (IsCeilingOn c.value) (fun k hk => by
      have h1 := boxPoint_in hab n (show k ≤ boxCount n by constructive_linarith)
      have h2 := boxPoint_in hab n (show k + 1 ≤ boxCount n by constructive_linarith)
      have h3 := boxPoint_mono hab n (show k ≤ k + 1 by constructive_linarith)
      exact fun t ht hxt hty => Bracket.le_trans (hH t ht).2 (B.ceiling_ok m _ _ h1.1 h3 h2.2 t ht hxt hty))
    rw [gridSum_eq_pieceSum, gridSum_eq_pieceSum]
    exact ⟨floor_sum_le_curve_area c hab hL (gridPieces_end' a b _ n),
      curve_area_le_ceiling_sum c hab hU (gridPieces_end' a b _ n)⟩)

/-! ## Check: the flat curve 1 and the flat boxes 1 on [0, 1] give the same area -/

/-- The flat curve at 1. -/
def oneCurve (a b : α) : NumberCurve a b where
  approx _ _ := 1
  slope := 0
  slope_nonneg := OrderedFieldFacts.le_refl
  approx_slope _ := fun _ _ _ _ _ => by constructor <;> constructive_linarith
  gap _ := 0
  gap_half _ := by constructive_linarith
  close _ _ _ _ _ _ := by constructor <;> constructive_linarith

/-- **Check**: the flat curve 1 on [0, 1] has the same area as the flat boxes 1 of page 9.2.5.4.26, so area 1. -/
theorem oneCurve_area_equal_one : (oneCurve (0 : α) 1).area (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) ≈ ofRat (1 : α) :=
  Bracket.equal_trans
    (yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights (oneCurve (0 : α) 1) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (flatOne (α := α)).toBoxHeights fun t ht =>
      Bracket.equal_trans (mul_ofRat_equal (1 : α) 1)
        (Bracket.equal_symm (Moves.Limits.GammaFractions.value_equal_of_holds _ t ht _
          (fun n => ⟨0, fun _ _ => by show (ofRat (1 * 1)).Holds n 1; simp only [ofRat, Holds]; constructor <;> constructive_linarith⟩))))
    flatOne_area_equal_one

end Generic

end Moves.Limits.CurveBoxes
