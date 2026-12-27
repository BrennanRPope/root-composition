import FusedAlgebra.Foundations.Lean_9_2_5_4_37__HalfSquare

/-!
# Swap the order: rows and columns of one grid (page 9.2.5.4.38)

Step 4 of Γ(1/2)² = π. A(R) is the area under the bell
e^(−t²) from 0 to R (page 9.2.5.4.37). Proved here (`bell_area_square_between`):

  (1 − e^(−R²))·π/4 ≤ A(R)² ≤ π/4.

The picture: the wedge 0 ≤ y ≤ x ≤ R, cut by the rays y = x·s (s from 0 to 1), carries x·e^(−x²(1 + s²)).
Added row by row (over x) it gives A(R)²/2 (page 37). Added column by column (over s) each column is
(1 − e^(−R²(1 + s²)))/(2(1 + s²)), which sits between (1 − e^(−R²))/2 and 1/2 times the angle height 1/(1 + s²),
whose area to 1 is π/4 (page 35). One grid of small cells added both ways gives the same total, so the two agree
(`yield_equal_iterated_areas_by_swapping_order`), and comparing column heights compares areas
(`yield_area_monotone_in_curve_of_box_heights`).

Known math: Fubini's theorem for Riemann (Darboux) integrals on a rectangle, and the classical proof of
∫₀^∞ e^(−x²) dx = √π/2 by the substitution y = x·s instead of polar coordinates. Mathlib: `MeasureTheory.integral_prod`,
`intervalIntegral_intervalIntegral_swap`, `integral_gaussian`. Ours: on brackets of fractions in core Lean, with
box sums and no real-number type, no `sorry`. Assumptions: 0 ≤ R; the column heights are monotone in each cell (they are:
x·e^(−x²(1 + s²)) rises then falls in x and falls in s).
-/

namespace Moves.Limits.SwapOrder

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber
open Moves.Limits.AreaBySubstitution Moves.Limits.HalfSquare Moves.Limits.NegativePowers CircleOp.E Moves
open Moves.Limits.AngleArea Moves.Limits.IntegralRules Moves.Limits.PiNumber
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## Squeezes and finitely many conditions at once -/

-- `le_of_gap_squeeze` (X ≤ Y when, for every ε > 0, some u is at least X and some l is at most Y with u − l ≤ ε): same statement as `Moves.Limits.GammaTForm.le_of_close_fraction_bounds`, kept there (one proof per fact, Dec 17, 2026).

/-- Finitely many conditions, each true from some point on, are all true from one point on. -/
theorem eventually_all_of (P : Nat → Nat → Prop) (h : ∀ k, ∃ m0, ∀ m, m0 ≤ m → P k m) :
    ∀ N, ∃ M, ∀ m, M ≤ m → ∀ k, k ≤ N → P k m
  | 0 => by
    obtain ⟨m0, hm0⟩ := h 0
    exact ⟨m0, fun m hm k hk => by have : k = 0 := by constructive_linarith
                                   subst this; exact hm0 m hm⟩
  | N + 1 => by
    obtain ⟨M, hM⟩ := eventually_all_of P h N
    obtain ⟨m0, hm0⟩ := h (N + 1)
    exact ⟨max M m0, fun m hm k hk => by
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · exact hM m (Nat.le_trans (Nat.le_max_left M m0) hm) k (by constructive_linarith)
      · have : k = N + 1 := by constructive_linarith
        subst this; exact hm0 m (Nat.le_trans (Nat.le_max_right M m0) hm)⟩

/-- Adding a grid of cells row by row or column by column gives the same sum. -/
theorem gridSum_swap (a b c d : α) (g : α → α → α → α → α) (nx ns : Nat) :
    gridSum a b (fun x0 x1 => gridSum c d (g x0 x1) ns) nx =
      gridSum c d (fun s0 s1 => gridSum a b (fun x0 x1 => g x0 x1 s0 s1) nx) ns := by
  unfold gridSum
  simp only [← rsum_mul_right]
  rw [rsum_swap]
  apply rsum_congr; intro j _
  apply rsum_congr; intro i _
  constructive_linarith

/-! ## Grid sums against areas -/

theorem grid_floor_le_area_of {a b : α} (B : BoxHeights a b) (fl : α → α → α)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IsFloorOn B.height x y (fl x y)) (n : Nat) :
    ofRat (gridSum a b fl n) ≤ B.area := by
  rw [gridSum_eq_pieceSum]
  exact B.floor_sum_le_area (gridPieces_ok' B.le n _ _ h) (gridPieces_end' a b _ n)

theorem area_le_grid_ceiling_of {a b : α} (B : BoxHeights a b) (ce : α → α → α)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IsCeilingOn B.height x y (ce x y)) (n : Nat) :
    B.area ≤ ofRat (gridSum a b ce n) := by
  rw [gridSum_eq_pieceSum]
  exact B.area_le_ceiling_sum (gridPieces_ok' B.le n _ _ h) (gridPieces_end' a b _ n)

/-! ## The move -/

/-- **yield equal iterated areas by swapping order** (candidate move, query level).

    Layman's: cut a rectangle into small cells and give each cell a lowest and a highest height. If every row's area
    sits between the sums of its cells' lowest and highest heights, and every column's does too, and the two cell
    totals close in, then adding up the rows and adding up the columns give the same area.

    Formal: X on [a, b] has heights at x between the cell sums Σ_j fl(x0, x1, s_j, s_{j+1})·Δs and Σ_j ce(…)·Δs for
    x ∈ [x0, x1]; S on [c, d] has heights at s between Σ_i fl(x_i, x_{i+1}, s0, s1)·Δx and Σ_i ce(…)·Δx for
    s ∈ [s0, s1]. If the double sums of ce and fl come within any ε, then area X ≈ area S.

    Familiar terms: Fubini's theorem; swapping the order of a double sum; iterated integrals.
    Standard terms: Fubini–Tonelli (analysis); exchange of summation order (computer science, loop interchange);
    separable 2D sums (graphics, image filtering); double integral over a region (physics, engineering).
    Mathlib: `MeasureTheory.integral_prod`, `intervalIntegral_intervalIntegral_swap`. -/
theorem yield_equal_iterated_areas_by_swapping_order {a b c d : α} (X : BoxHeights a b) (S : BoxHeights c d)
    (fl ce : Nat → α → α → α → α → α)
    (hX : ∀ ns m x0 x1, a ≤ x0 → x0 ≤ x1 → x1 ≤ b →
      IsFloorOn X.height x0 x1 (gridSum c d (fl m x0 x1) ns) ∧ IsCeilingOn X.height x0 x1 (gridSum c d (ce m x0 x1) ns))
    (hS : ∀ nx m s0 s1, c ≤ s0 → s0 ≤ s1 → s1 ≤ d →
      IsFloorOn S.height s0 s1 (gridSum a b (fun x0 x1 => fl m x0 x1 s0 s1) nx) ∧
      IsCeilingOn S.height s0 s1 (gridSum a b (fun x0 x1 => ce m x0 x1 s0 s1) nx))
    (hgap : ∀ ε : α, 0 < ε → ∃ nx ns m,
      gridSum a b (fun x0 x1 => gridSum c d (ce m x0 x1) ns) nx -
        gridSum a b (fun x0 x1 => gridSum c d (fl m x0 x1) ns) nx ≤ ε) :
    X.area ≈ S.area := by
  have xLo : ∀ nx ns m, ofRat (gridSum a b (fun x0 x1 => gridSum c d (fl m x0 x1) ns) nx) ≤ X.area :=
    fun nx ns m => grid_floor_le_area_of X _ (fun x0 x1 h1 h2 h3 => (hX ns m x0 x1 h1 h2 h3).1) nx
  have xHi : ∀ nx ns m, X.area ≤ ofRat (gridSum a b (fun x0 x1 => gridSum c d (ce m x0 x1) ns) nx) :=
    fun nx ns m => area_le_grid_ceiling_of X _ (fun x0 x1 h1 h2 h3 => (hX ns m x0 x1 h1 h2 h3).2) nx
  have sLo : ∀ nx ns m, ofRat (gridSum a b (fun x0 x1 => gridSum c d (fl m x0 x1) ns) nx) ≤ S.area := fun nx ns m => by
    rw [gridSum_swap]; exact grid_floor_le_area_of S _ (fun s0 s1 h1 h2 h3 => (hS nx m s0 s1 h1 h2 h3).1) ns
  have sHi : ∀ nx ns m, S.area ≤ ofRat (gridSum a b (fun x0 x1 => gridSum c d (ce m x0 x1) ns) nx) := fun nx ns m => by
    rw [gridSum_swap]; exact area_le_grid_ceiling_of S _ (fun s0 s1 h1 h2 h3 => (hS nx m s0 s1 h1 h2 h3).2) ns
  constructor
  · exact Moves.Limits.GammaTForm.le_of_close_fraction_bounds fun ε hε => by
      obtain ⟨nx, ns, m, hg⟩ := hgap ε hε
      exact ⟨_, _, xHi nx ns m, sLo nx ns m, hg⟩
  · exact Moves.Limits.GammaTForm.le_of_close_fraction_bounds fun ε hε => by
      obtain ⟨nx, ns, m, hg⟩ := hgap ε hε
      exact ⟨_, _, sHi nx ns m, xLo nx ns m, hg⟩

/-- **The box-heights setting of yield area monotone in curve** (the move is on page 9.2.5.4.19; merged Dec 14, 2026: same action, different parameters, each setting keeping a single job).
    Was: the move yield area of box heights monotone in heights.

    Layman's: if one curve is never above another, its area is not bigger.

    Formal: B.height t ≤ B'.height t on [a, b] gives area B ≤ area B'.

    Familiar terms: monotonicity of the integral. Standard terms: integral monotone (analysis); a lower envelope has
    less area (graphics); a smaller density has less mass (physics). The same action as yield area monotone in curve
    (9.2.5.4.19), on box heights. Mathlib: `MeasureTheory.integral_mono`. -/
theorem yield_area_monotone_in_curve_of_box_heights {a b : α} (B B' : BoxHeights a b)
    (h : ∀ t ht, B.height t ht ≤ B'.height t ht) : B.area ≤ B'.area :=
  Moves.Limits.GammaTForm.le_of_close_fraction_bounds fun ε hε => by
    obtain ⟨N, hN⟩ := B.closes ε hε
    obtain ⟨m, hm⟩ := hN N (Nat.le_refl _)
    exact ⟨gridSum a b (B.floor m) N, gridSum a b (B.ceiling m) N,
      area_le_grid_ceiling_of B _ (fun x y h1 h2 h3 => B.ceiling_ok m x y h1 h2 h3) N,
      grid_floor_le_area_of B' _ (fun x y h1 h2 h3 t ht ht1 ht2 => le_trans (B.floor_ok m x y h1 h2 h3 t ht ht1 ht2) (h t ht)) N,
      hm⟩

/-! ## Columns: the bell along the line through (x, x·s) -/

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem le_sub_of_add_le {A B C : Bracket α} (h : add A B ≤ C) : B ≤ sub C A := by
  intro n; have := h n; simp only [sub, add, neg] at this ⊢; constructive_linarith

theorem sub_le_of_le_add {A B C : Bracket α} (h : C ≤ add A B) : sub C A ≤ B := by
  intro n; have := h n; simp only [sub, add, neg] at this ⊢; constructive_linarith

theorem col_q (t s : α) : t * t + (t * s) * (t * s) = (t * t) * (1 + s * s) := by constructive_linarith

/-- 1 + s² is above zero for every s. -/
theorem col_c_pos (s : α) : 0 < 1 + s * s := by have := OrderedFieldFacts.mul_self_nonneg s; constructive_linarith

theorem col_q_mono {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) (s : α) :
    x * x + (x * s) * (x * s) ≤ y * y + (y * s) * (y * s) := by
  rw [col_q, col_q]
  have h1 := sq_le_sq_of hx hxy
  have h2 := col_c_pos s
  exact OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (by constructive_linarith)

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **The column at slope s**: x ↦ x·e^(−(x² + (x s)²)) on [0, R]. Its heights at x are the row's heights at s. -/
def colSide (R : α) (hR : 0 ≤ R) (s : α) : RisingFalling 0 R where
  le := hR
  rising t _ := ofRat t
  falling t _ := exp (-(t * t + (t * s) * (t * s)))
  rising_nonneg _ ht := fun _ => ht.1
  falling_nonneg t _ := (exp_neg_between_zero_and_two_over _ (row_nonneg t s)).1
  rises _ _ _ _ hxy := fun _ => hxy
  falls x _ hx _ hxy := exp_neg_antitone (row_nonneg x s) (col_q_mono hx.1 hxy s)

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- The column's rule: (1 − e^(−x²(1 + s²)))/(2(1 + s²)). -/
def colRule (s x : α) : Bracket α := scale (2 * (1 + s * s))⁻¹ (sub (ofRat (1 : α)) (exp (-(x * x + (x * s) * (x * s)))))

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem col_rule_sub (k : α) (E F : Bracket α) :
    sub (scale k (sub (ofRat (1 : α)) F)) (scale k (sub (ofRat (1 : α)) E)) ≈ scale k (sub E F) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨k * (1 - F.lo n) - k * (1 - E.lo n),
      sub_holds (scale_holds k (sub_holds (ofRat_holds 1 n) (holds_lo F n)))
        (scale_holds k (sub_holds (ofRat_holds 1 n) (holds_lo E n))), by
      rw [show k * (1 - F.lo n) - k * (1 - E.lo n) = k * (E.lo n - F.lo n) by constructive_ring]
      exact scale_holds k (sub_holds (holds_lo E n) (holds_lo F n))⟩

theorem scale_mul_ofRat (c x : α) (E : Bracket α) : scale c (mul (ofRat x) E) ≈ scale (c * x) E :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * (x * E.lo n), scale_holds c (mul_holds (ofRat_holds x n) (holds_lo E n)), by
      rw [show c * (x * E.lo n) = c * x * E.lo n by constructive_linarith]; exact scale_holds _ (holds_lo E n)⟩

theorem scale_mul_ofRat_right (c x : α) (E : Bracket α) : scale c (mul E (ofRat x)) ≈ scale (c * x) E :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * (E.lo n * x), scale_holds c (mul_holds (holds_lo E n) (ofRat_holds x n)), by
      rw [show c * (E.lo n * x) = c * x * E.lo n by constructive_linarith]; exact scale_holds _ (holds_lo E n)⟩

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- The column's strip: across [x, y] the rule climbs by between (y − x)·x·e^(−q(y)) and (y − x)·y·e^(−q(x)). -/
theorem col_strip (s : α) {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) :
    scale (y - x) (mul (ofRat x) (exp (-(y * y + (y * s) * (y * s))))) ≤ sub (colRule s y) (colRule s x) ∧
      sub (colRule s y) (colRule s x) ≤ scale (y - x) (mul (ofRat y) (exp (-(x * x + (x * s) * (x * s))))) := by
  have hc := col_c_pos s
  have h2c : 0 < 2 * (1 + s * s) := by constructive_linarith
  have hk := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt h2c)
  have hk0 : 0 ≤ (2 * (1 + s * s))⁻¹ := by have := OrderedFieldFacts.inv_pos_of_pos h2c; constructive_linarith
  have hq := col_q_mono hx hxy s
  have hqx := row_nonneg x s
  have hsq := OrderedFieldFacts.mul_self_nonneg (y - x)
  have kd : 2 * ((2 * (1 + s * s))⁻¹ * (y * y + (y * s) * (y * s) - (x * x + (x * s) * (x * s)))) = y * y - x * x := by
    rw [col_q, col_q]
    have h : (y * y - x * x) * (2 * (1 + s * s) * (2 * (1 + s * s))⁻¹) = (y * y - x * x) * 1 := by rw [hk]
    constructive_linarith
  have e := col_rule_sub (2 * (1 + s * s))⁻¹ (exp (-(x * x + (x * s) * (x * s)))) (exp (-(y * y + (y * s) * (y * s))))
  have Ey := (exp_neg_between_zero_and_two_over _ (row_nonneg y s)).1
  have Ex := (exp_neg_between_zero_and_two_over _ (row_nonneg x s)).1
  have hK0 : 0 ≤ (2 * (1 + s * s))⁻¹ * (y * y + (y * s) * (y * s) - (x * x + (x * s) * (x * s))) :=
    OrderedFieldFacts.mul_nonneg hk0 (by constructive_linarith)
  have lowK : (y - x) * x ≤ (2 * (1 + s * s))⁻¹ * (y * y + (y * s) * (y * s) - (x * x + (x * s) * (x * s))) := by
    constructive_linarith
  have highK : (2 * (1 + s * s))⁻¹ * (y * y + (y * s) * (y * s) - (x * x + (x * s) * (x * s))) ≤ (y - x) * y := by
    constructive_linarith
  constructor
  · exact le_trans (scale_mul_ofRat _ _ _).1 (le_trans (scale_le_scale_of_factor (OrderedFieldFacts.mul_nonneg (by constructive_linarith) hx) lowK Ey)
      (le_trans (scale_mul_ofRat_right _ _ _).2 (le_trans (scale_le_scale_of_nonneg hk0
        (le_sub_of_add_le (exp_drop_ge hqx hq))) e.2)))
  · exact le_trans e.1 (le_trans (scale_le_scale_of_nonneg hk0 (sub_le_of_le_add (exp_drop_le hqx hq)))
      (le_trans (scale_mul_ofRat_right _ _ _).1 (le_trans (scale_le_scale_of_factor hK0 highK Ex)
        (scale_mul_ofRat _ _ _).2)))

/-- **Each column**: the area under x·e^(−x²(1 + s²)) for x from 0 to R is (1 − e^(−R²(1 + s²)))/(2(1 + s²)). -/
theorem col_area_equal_rule (R : α) (hR : 0 ≤ R) (s : α) :
    (colSide R hR s).toBoxHeights.area ≈ colRule s R := by
  refine equal_trans (yield_area_equal_by_antiderivative_of_rising_falling (colSide R hR s)
    (fun x _ => colRule s x) (fun x y hx _ hxy => (col_strip s hx.1 hxy).1) (fun x y hx _ hxy => (col_strip s hx.1 hxy).2)) ?_
  apply sub_zero_right
  show scale _ (sub (ofRat (1 : α)) (exp (-(0 * 0 + (0 * s) * (0 * s))))) ≈ ofRat (0 : α)
  rw [show -(0 * 0 + (0 * s) * (0 * s)) = (0 : α) by constructive_linarith]
  have hk0 : 0 ≤ (2 * (1 + s * s))⁻¹ := by
    have := OrderedFieldFacts.inv_pos_of_pos (show (0 : α) < 2 * (1 + s * s) by have := col_c_pos s; constructive_linarith); constructive_linarith
  have z : sub (ofRat (1 : α)) (exp (0 : α)) ≈ ofRat (0 : α) := equal_trans (add_congr (equal_refl _) (neg_congr exp_zero_equal_one))
    (yield_equal_by_shared_point_at_every_step _ _ fun n => ⟨1 + -1, add_holds (ofRat_holds 1 n)
      (neg_holds (ofRat_holds 1 n)), by rw [show (1 : α) + -1 = 0 by (first | decide +kernel | constructive_ring | constructive_linarith)]; exact ofRat_holds 0 n⟩)
  refine equal_trans (scale_congr_of_nonneg hk0 z) ?_
  exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨_ * 0, scale_holds _ (ofRat_holds 0 n), by rw [OrderedFieldFacts.mul_zero]; exact ofRat_holds 0 n⟩

/-! ## Floors and ceilings sharpening with precision -/

theorem gridSum_le_of {a b : α} (hab : a ≤ b) (h h' : α → α → α) (n : Nat)
    (hh : ∀ k, k < boxCount n → h (boxPoint a b n k) (boxPoint a b n (k + 1)) ≤ h' (boxPoint a b n k) (boxPoint a b n (k + 1))) :
    gridSum a b h n ≤ gridSum a b h' n := by
  unfold gridSum
  exact CircleOp.E.rsum_le _ _ _ fun k hk => OrderedFieldFacts.mul_le_mul_of_nonneg_right (hh k hk) (boxWidth_nonneg hab n)

theorem gridSum_nonneg_of {a b : α} (hab : a ≤ b) (h : α → α → α) (n : Nat) (hh : ∀ x y, 0 ≤ h x y) :
    0 ≤ gridSum a b h n := by
  have := gridSum_le_of hab (fun _ _ => 0) h n (fun k _ => hh _ _)
  have z : gridSum a b (fun _ _ => 0) n = 0 := by
    unfold gridSum; rw [show (fun k => (0 : α) * boxWidth a b n) = fun _ => (0 : α) by funext k; constructive_linarith, rsum_of_constant]
    constructive_linarith
  constructive_linarith

end GenericNumber3
namespace RisingFallingPrecision
section GenericNumber4
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


variable {a b : α} (Q : RisingFalling a b)

theorem floor_nonneg (m : Nat) (x y : α) : 0 ≤ Q.floor m x y := by
  unfold RisingFalling.floor; exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_max_right _ _) (OrderedFieldFacts.le_max_right _ _)

theorem loAt_mono (F : Heights a b) {m m' : Nat} (h : m ≤ m') (x : α) : loAt F m x ≤ loAt F m' x := by
  by_cases hx : a ≤ x ∧ x ≤ b
  · rw [loAt_of hx, loAt_of hx]; exact lo_mono _ h
  · unfold loAt; rw [dif_neg hx, dif_neg hx]; exact OrderedFieldFacts.le_refl

theorem hiAt_anti (F : Heights a b) {m m' : Nat} (h : m ≤ m') (x : α) : hiAt F m' x ≤ hiAt F m x := by
  by_cases hx : a ≤ x ∧ x ≤ b
  · rw [hiAt_of hx, hiAt_of hx]; exact hi_anti _ h
  · unfold hiAt; rw [dif_neg hx, dif_neg hx]; exact OrderedFieldFacts.le_refl

theorem hiAt_nonneg (F : Heights a b) (hF : ∀ t ht, ofRat (0 : α) ≤ F t ht) (m : Nat) (x : α) : 0 ≤ hiAt F m x := by
  by_cases hx : a ≤ x ∧ x ≤ b
  · rw [hiAt_of hx]; exact hF x hx m
  · unfold hiAt; rw [dif_neg hx]; exact OrderedFieldFacts.le_refl

/-- Floors rise with the precision. -/
theorem floor_mono {m m' : Nat} (h : m ≤ m') (x y : α) : Q.floor m x y ≤ Q.floor m' x y := by
  unfold RisingFalling.floor
  have h1 := loAt_mono Q.rising h x
  have h2 := loAt_mono Q.falling h y
  have mono : ∀ {u v : α}, u ≤ v → max u 0 ≤ max v 0 := fun h =>
    OrderedFieldFacts.max_le (OrderedFieldFacts.le_trans h (OrderedFieldFacts.le_max_left _ _)) (OrderedFieldFacts.le_max_right _ _)
  exact mul_le_mul_of_nonneg (OrderedFieldFacts.le_max_right _ _) (mono h1) (OrderedFieldFacts.le_max_right _ _) (mono h2)

/-- Ceilings fall with the precision. -/
theorem ceiling_anti {m m' : Nat} (h : m ≤ m') (x y : α) : Q.ceiling m' x y ≤ Q.ceiling m x y := by
  unfold RisingFalling.ceiling
  exact mul_le_mul_of_nonneg (hiAt_nonneg _ Q.rising_nonneg m' y) (hiAt_anti _ h y)
    (hiAt_nonneg _ Q.falling_nonneg m' x) (hiAt_anti _ h x)

/-- The gap between ceiling and floor sums on a grid shrinks with the precision. -/
theorem grid_gap_anti {m m' : Nat} (h : m ≤ m') (n : Nat) :
    gridSum a b (Q.ceiling m') n - gridSum a b (Q.floor m') n ≤ gridSum a b (Q.ceiling m) n - gridSum a b (Q.floor m) n := by
  have := gridSum_le_of Q.le _ _ n (fun k _ => ceiling_anti Q h _ _)
  have := gridSum_le_of Q.le _ _ n (fun k _ => floor_mono Q h _ _)
  constructive_linarith

end GenericNumber4
end RisingFallingPrecision

/-! ## The wedge: rows give A(R)²/2, columns give the column rules -/

section Wedge
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (R : α) (hR : 0 ≤ R)

theorem col_height_anti {t s s' : α} (ht : 0 ≤ t) (hs : 0 ≤ s) (hss : s ≤ s') :
    mul (ofRat t) (exp (-(t * t + (t * s') * (t * s')))) ≤ mul (ofRat t) (exp (-(t * t + (t * s) * (t * s)))) := by
  refine mul_le_mul_left_of_nonneg (fun _ => ht) (exp_neg_antitone (row_nonneg t s) ?_)
  rw [col_q, col_q]
  have h1 := sq_le_sq_of hs hss
  have h2 := OrderedFieldFacts.mul_self_nonneg t
  exact OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) h2

theorem cell_floor (m : Nat) {x0 x1 s s1 t : α} (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h1R : x1 ≤ R) (hs : 0 ≤ s)
    (hss : s ≤ s1) (ht0 : x0 ≤ t) (ht1 : t ≤ x1) :
    ofRat ((colSide R hR s1).floor m x0 x1) ≤ mul (ofRat t) (exp (-(t * t + (t * s) * (t * s)))) :=
  le_trans ((colSide R hR s1).floor_ok m x0 x1 h0 h01 h1R t ⟨by constructive_linarith, by constructive_linarith⟩ ht0 ht1)
    (col_height_anti (by constructive_linarith) hs hss)

theorem cell_ceiling (m : Nat) {x0 x1 s0 s t : α} (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h1R : x1 ≤ R) (hs0 : 0 ≤ s0)
    (hss : s0 ≤ s) (ht0 : x0 ≤ t) (ht1 : t ≤ x1) :
    mul (ofRat t) (exp (-(t * t + (t * s) * (t * s)))) ≤ ofRat ((colSide R hR s0).ceiling m x0 x1) :=
  le_trans (col_height_anti (by constructive_linarith) hs0 hss)
    ((colSide R hR s0).ceiling_ok m x0 x1 h0 h01 h1R t ⟨by constructive_linarith, by constructive_linarith⟩ ht0 ht1)

/-- A cell's floor: the column floor at the cell's top slope. -/
def wedgeFloor (m : Nat) (x0 x1 _s0 s1 : α) : α := (colSide R hR s1).floor m x0 x1

/-- A cell's ceiling: the column ceiling at the cell's bottom slope. -/
def wedgeCeiling (m : Nat) (x0 x1 s0 _s1 : α) : α := (colSide R hR s0).ceiling m x0 x1

/-- **The columns as one curve in s**: s ↦ (area of column s), falling as s grows. -/
def wedgeColumns : RisingFalling (0 : α) 1 where
  le := by (first | decide | constructive_ring | constructive_linarith)
  rising _ _ := ofRat (1 : α)
  falling s _ := (colSide R hR s).toBoxHeights.area
  rising_nonneg _ _ := fun _ => by show (0 : α) ≤ 1; constructive_linarith
  falling_nonneg s _ := zero_le_area_of_nonneg _ fun t ht =>
    zero_le_mul ((colSide R hR s).rising_nonneg t ht) ((colSide R hR s).falling_nonneg t ht)
  rises _ _ _ _ _ := le_refl _
  falls s _ hs _ hss := yield_area_monotone_in_curve_of_box_heights _ _ fun t ht => col_height_anti ht.1 hs.1 hss

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem one_mul_equal (X : Bracket α) : mul (ofRat (1 : α)) X ≈ X := equal_trans (mul_comm _ _) (mul_one X)

end Generic

/-- The rows' side: A(t)·e^(−t²) on [0, R] sits between the cell sums of its row. -/
theorem wedge_rows (ns m : Nat) {x0 x1 : α} (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h1R : x1 ≤ R) :
    IsFloorOn (bellAreaSide R hR).toBoxHeights.height x0 x1 (gridSum 0 1 (wedgeFloor R hR m x0 x1) ns) ∧
      IsCeilingOn (bellAreaSide R hR).toBoxHeights.height x0 x1 (gridSum 0 1 (wedgeCeiling R hR m x0 x1) ns) := by
  have row := fun t (ht : 0 ≤ t ∧ t ≤ R) => equal_trans (row_area_equal_bell_times_bell_area t ht.1) (mul_comm _ _)
  constructor
  · intro t ht hx0 hx1
    exact le_trans (grid_floor_le_area_of (rowSide t ht.1).toBoxHeights _
      (fun _ _ _ _ _ s hs _ hs1 => cell_floor R hR m h0 h01 h1R hs.1 hs1 hx0 hx1) ns) (row t ht).1
  · intro t ht hx0 hx1
    exact le_trans (row t ht).2 (area_le_grid_ceiling_of (rowSide t ht.1).toBoxHeights _
      (fun _ _ h1 _ _ _ _ hs0 _ => cell_ceiling R hR m h0 h01 h1R h1 hs0 hx0 hx1) ns)

/-- The columns' side: each column area sits between the cell sums of its column. -/
theorem wedge_cols (nx m : Nat) {s0 s1 : α} (h0 : 0 ≤ s0) (h01 : s0 ≤ s1) (h1 : s1 ≤ 1) :
    IsFloorOn (wedgeColumns R hR).toBoxHeights.height s0 s1 (gridSum 0 R (fun x0 x1 => wedgeFloor R hR m x0 x1 s0 s1) nx) ∧
      IsCeilingOn (wedgeColumns R hR).toBoxHeights.height s0 s1
        (gridSum 0 R (fun x0 x1 => wedgeCeiling R hR m x0 x1 s0 s1) nx) := by
  constructor
  · intro s hs _ hs1
    refine le_trans (grid_floor_le_area_of (colSide R hR s1).toBoxHeights _
      (fun x y a1 a2 a3 => (colSide R hR s1).floor_ok m x y a1 a2 a3) nx) ?_
    exact le_trans ((wedgeColumns R hR).falls s s1 hs ⟨by constructive_linarith, h1⟩ hs1) (one_mul_equal _).2
  · intro s hs hs0 _
    refine le_trans (one_mul_equal _).1 (le_trans ((wedgeColumns R hR).falls s0 s ⟨h0, by constructive_linarith⟩ hs hs0) ?_)
    exact area_le_grid_ceiling_of (colSide R hR s0).toBoxHeights _
      (fun x y a1 a2 a3 => (colSide R hR s0).ceiling_ok m x y a1 a2 a3) nx

theorem col_floor_sum_le (s : α) (m n : Nat) : gridSum 0 R ((colSide R hR s).floor m) n ≤ R * 2 * (R - 0) := by
  have hf : exp (-(0 * 0 + (0 * s) * (0 * s))) ≤ ofRat (2 : α) := by
    have := (exp_neg_between_zero_and_two_over (0 : α) OrderedFieldFacts.le_refl).2
    rw [Semiring.add_zero, OrderedFieldFacts.inv_one, Semiring.mul_one] at this
    rwa [show -(0 * 0 + (0 * s) * (0 * s)) = (-0 : α) by constructive_linarith]
  have lo : ofRat (gridSum 0 R ((colSide R hR s).floor m) n) ≤ (colSide R hR s).toBoxHeights.area :=
    grid_floor_le_area_of (colSide R hR s).toBoxHeights ((colSide R hR s).floor m)
      (fun x y h1 h2 h3 => (colSide R hR s).floor_ok m x y h1 h2 h3) n
  have hi : (colSide R hR s).toBoxHeights.area ≤ ofRat (R * 2 * (R - 0)) :=
    rising_falling_area_at_most_corner_box (colSide R hR s) (r := R) (f := 2) (le_refl _) hf
  exact le_of_ofRat_between lo hi

/-- The cell sums close in: a fine slope grid, then a fine grid along x, then enough precision. -/
theorem wedge_gap (ε : α) (hε : 0 < ε) : ∃ nx ns m,
    gridSum 0 R (fun x0 x1 => gridSum 0 1 (wedgeCeiling R hR m x0 x1) ns) nx -
      gridSum 0 R (fun x0 x1 => gridSum 0 1 (wedgeFloor R hR m x0 x1) ns) nx ≤ ε := by
  have he : 0 < ε / 2 := by constructive_linarith
  obtain ⟨ns, hns⟩ := halving_to_zero (fun j => boxWidth (0 : α) 1 j * (R * 2 * (R - 0)))
    (fun j => by simp only [boxWidth]; constructive_linarith) (ε / 2) he
  let sj := fun j => boxPoint (0 : α) 1 ns j
  let gap := fun j n m => gridSum 0 R ((colSide R hR (sj j)).ceiling m) n - gridSum 0 R ((colSide R hR (sj j)).floor m) n
  obtain ⟨N, hN⟩ := eventually_all_of (fun j n => ∃ m, gap j n m ≤ ε / 2)
    (fun j => (colSide R hR (sj j)).closes (ε / 2) he) (boxCount ns)
  obtain ⟨M, hM⟩ := eventually_all_of (fun j m => j ≤ boxCount ns → gap j N m ≤ ε / 2)
    (fun j => by
      by_cases hj : j ≤ boxCount ns
      · obtain ⟨m0, hm0⟩ := hN N (Nat.le_refl _) j hj
        exact ⟨m0, fun m hm _ => OrderedFieldFacts.le_trans (RisingFallingPrecision.grid_gap_anti _ hm N) hm0⟩
      · exact ⟨0, fun _ _ hj' => absurd hj' hj⟩) (boxCount ns)
  refine ⟨N, ns, M, ?_⟩
  rw [gridSum_swap 0 R 0 1 (wedgeCeiling R hR M) N ns, gridSum_swap 0 R 0 1 (wedgeFloor R hR M) N ns]
  let Cp := fun s => gridSum 0 R ((colSide R hR s).ceiling M) N
  let Cm := fun s => gridSum 0 R ((colSide R hR s).floor M) N
  show gridSum 0 1 (fun s0 _ => Cp s0) ns - gridSum 0 1 (fun _ s1 => Cm s1) ns ≤ ε
  rw [RisingFalling.gridSum_gap]
  let K := boxCount ns
  let w := boxWidth (0 : α) 1 ns
  have split : rsum (fun k => Cp (sj k) - Cm (sj (k + 1))) K =
      rsum (fun k => Cp (sj k) - Cm (sj k)) K - rsum (fun k => Cm (sj (k + 1)) - Cm (sj k)) K := by
    rw [← rsum_sub]; apply rsum_congr; intro k _; constructive_linarith
  have tel := rsum_telescope (fun k => Cm (sj k)) K
  have bound : rsum (fun k => Cp (sj k) - Cm (sj k)) K ≤ rsum (fun _ => ε / 2) K :=
    CircleOp.E.rsum_le _ _ _ fun k hk => hM M (Nat.le_refl _) k (by constructive_linarith) (by constructive_linarith)
  rw [rsum_of_constant] at bound
  have hw0 : 0 ≤ w := boxWidth_nonneg (a := (0 : α)) (b := 1) (by (first | decide | constructive_ring | constructive_linarith)) ns
  have hwK : w * (K : α) = 1 - 0 := boxWidth_mul_count (0 : α) 1 ns
  have top : 0 ≤ Cm (sj K) := gridSum_nonneg_of hR _ N (RisingFallingPrecision.floor_nonneg _ M)
  have bot : Cm (sj 0) ≤ R * 2 * (R - 0) := col_floor_sum_le R hR _ M N
  have hns' : w * (R * 2 * (R - 0)) ≤ ε / 2 := hns
  have m1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right bound hw0
  have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show Cm (sj 0) - Cm (sj K) ≤ R * 2 * (R - 0) by constructive_linarith) hw0
  have e1 : (K : α) * (ε / 2) * w = ε / 2 * (w * (K : α)) := by constructive_linarith
  rw [hwK] at e1
  show rsum (fun k => Cp (sj k) - Cm (sj (k + 1))) K * w ≤ ε
  rw [split, tel]
  constructive_linarith

/-- **Rows equal columns over the wedge**: the area under A(x)·e^(−x²) on [0, R] equals the area, over slopes s in
    [0, 1], of the column areas. -/
theorem wedge_rows_equal_columns :
    (bellAreaSide R hR).toBoxHeights.area ≈ (wedgeColumns R hR).toBoxHeights.area :=
  yield_equal_iterated_areas_by_swapping_order _ _ (wedgeFloor R hR) (wedgeCeiling R hR)
    (fun ns m _ _ h1 h2 h3 => wedge_rows R hR ns m h1 h2 h3) (fun nx m _ _ h1 h2 h3 => wedge_cols R hR nx m h1 h2 h3)
    (wedge_gap R hR)

end Wedge

/-! ## The angle heights 1/(1 + s²) and their area -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem angleRate_anti {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) : angleRate y ≤ angleRate x := by
  unfold angleRate
  exact OrderedFieldFacts.inv_le_inv_of_le (by have := OrderedFieldFacts.mul_self_nonneg x; constructive_linarith) (by have := sq_le_sq_of hx hxy; constructive_linarith)

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem angleRate_nonneg (s : α) : 0 ≤ angleRate s := OrderedFieldFacts.le_of_lt (ArctanAngle.inv_one_add_sq s).1

end Generic
section GenericNumber5
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false



/-- The angle area climbs across [u, v] by between (v − u)/(1 + v²) and (v − u)/(1 + u²). -/
theorem angleArea_rise {u v : α} (hu : 0 ≤ u) (huv : u ≤ v) :
    ofRat ((v - u) * angleRate v) ≤ sub (angleArea v (OrderedFieldFacts.le_trans hu huv)) (angleArea u hu) ∧
      sub (angleArea v (OrderedFieldFacts.le_trans hu huv)) (angleArea u hu) ≤ ofRat ((v - u) * angleRate u) := by
  have hv := OrderedFieldFacts.le_trans hu huv
  have hs : SlopeBound angleRate u v 1 := slopeBound_right (angleRate_slope (a := 0) (b := v) OrderedFieldFacts.le_refl) hu
  have split := yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve hu huv (by (first | decide | constructive_ring | constructive_linarith))
    (angleRate_slope (a := 0) (b := v) OrderedFieldFacts.le_refl)
  have piece : areaUnder angleRate u v 1 huv (by (first | decide | constructive_ring | constructive_linarith)) hs ≈ sub (angleArea v hv) (angleArea u hu) :=
    right_equal_sub_of_add_equal (equal_symm split) (equal_refl _)
  have lo := yield_area_monotone_in_curve_of_fraction_curves huv OrderedFieldFacts.le_refl (by (first | decide | constructive_ring | constructive_linarith))
    (Moves.Limits.ChainRule.slope_const (angleRate v) u v) hs (fun x hx hxv => angleRate_anti (by constructive_linarith) hxv)
  have hi := yield_area_monotone_in_curve_of_fraction_curves huv (by (first | decide | constructive_ring | constructive_linarith)) OrderedFieldFacts.le_refl hs
    (Moves.Limits.ChainRule.slope_const (angleRate u) u v) (fun x hx _ => angleRate_anti hu hx)
  have c1 := ExpOfLog.area_const_equal huv (angleRate v)
  have c2 := ExpOfLog.area_const_equal huv (angleRate u)
  rw [show (v - u) * angleRate v = angleRate v * (v - u) by constructive_linarith,
    show (v - u) * angleRate u = angleRate u * (v - u) by constructive_linarith]
  exact ⟨le_of_equal_le c1 piece lo, le_of_equal_le piece c2 hi⟩

theorem angleArea_zero : angleArea 0 OrderedFieldFacts.le_refl ≈ ofRat (0 : α) := by
  have lo := yield_area_monotone_in_curve_of_fraction_curves (OrderedFieldFacts.le_refl : (0 : α) ≤ 0) OrderedFieldFacts.le_refl (by (first | decide | constructive_ring | constructive_linarith))
    (Moves.Limits.ChainRule.slope_const 0 0 0) (angleRate_slope (a := 0) (b := 0) OrderedFieldFacts.le_refl) (fun x _ _ => angleRate_nonneg x)
  have hi := yield_area_monotone_in_curve_of_fraction_curves (OrderedFieldFacts.le_refl : (0 : α) ≤ 0) (by (first | decide | constructive_ring | constructive_linarith)) OrderedFieldFacts.le_refl
    (angleRate_slope (a := 0) (b := 0) OrderedFieldFacts.le_refl) (Moves.Limits.ChainRule.slope_const 1 0 0)
    (fun x _ _ => by unfold angleRate; exact (ArctanAngle.inv_one_add_sq x).2.1)
  have c1 := ExpOfLog.area_const_equal (OrderedFieldFacts.le_refl : (0 : α) ≤ 0) 0
  have c2 := ExpOfLog.area_const_equal (OrderedFieldFacts.le_refl : (0 : α) ≤ 0) 1
  rw [show (0 : α) * (0 - 0) = 0 by (first | decide +kernel | constructive_ring | constructive_linarith)] at c1
  rw [show (1 : α) * (0 - 0) = 0 by (first | decide +kernel | constructive_ring | constructive_linarith)] at c2
  exact ⟨le_trans hi c2.1, le_trans c1.2 lo⟩

/-- **A box under the angle heights**: a constant C ≥ 0 times 1/(1 + s²) on [0, 1]. -/
def angleBox (C : Bracket α) (hC : ofRat (0 : α) ≤ C) : RisingFalling (0 : α) 1 where
  le := by (first | decide | constructive_ring | constructive_linarith)
  rising _ _ := C
  falling s _ := ofRat (angleRate s)
  rising_nonneg _ _ := hC
  falling_nonneg s _ := fun _ => angleRate_nonneg s
  rises _ _ _ _ _ := le_refl _
  falls _ _ hx _ hxy := fun _ => angleRate_anti hx.1 hxy

/-- Its area is C times the angle area to 1. -/
theorem angle_box_area (C : Bracket α) (hC : ofRat (0 : α) ≤ C) :
    (angleBox C hC).toBoxHeights.area ≈ mul C (angleArea 1 (by (first | decide | constructive_ring | constructive_linarith))) := by
  have mulr : ∀ c r : α, scale c (mul C (ofRat r)) ≈ mul C (ofRat (c * r)) := fun c r =>
    yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨c * (C.lo n * r), scale_holds c (mul_holds (holds_lo C n) (ofRat_holds r n)), by
        rw [show c * (C.lo n * r) = C.lo n * (c * r) by constructive_linarith]; exact mul_holds (holds_lo C n) (ofRat_holds _ n)⟩
  refine equal_trans (yield_area_equal_by_antiderivative_of_rising_falling (angleBox C hC)
    (fun s hs => mul C (angleArea s hs.1)) ?_ ?_) ?_
  · intro x y hx hy hxy
    show scale (y - x) (mul C (ofRat (angleRate y))) ≤ sub (mul C (angleArea y hy.1)) (mul C (angleArea x hx.1))
    exact le_trans (mulr _ _).1 (le_trans (mul_le_mul_left_of_nonneg hC (angleArea_rise hx.1 hxy).1) (mul_sub_right _ _ _).1)
  · intro x y hx hy hxy
    show sub (mul C (angleArea y hy.1)) (mul C (angleArea x hx.1)) ≤ scale (y - x) (mul C (ofRat (angleRate x)))
    exact le_trans (mul_sub_right _ _ _).2 (le_trans (mul_le_mul_left_of_nonneg hC (angleArea_rise hx.1 hxy).2) (mulr _ _).2)
  · show sub (mul C (angleArea 1 _)) (mul C (angleArea 0 _)) ≈ _
    apply sub_zero_right
    refine equal_trans (mul_congr (equal_refl C) angleArea_zero) ?_
    exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨C.lo n * 0, mul_holds (holds_lo C n) (ofRat_holds 0 n), by rw [OrderedFieldFacts.mul_zero]; exact ofRat_holds 0 n⟩

/-! ## Step 4: A(R)² between (1 − e^(−R²))·π/4 and π/4 -/

end GenericNumber5
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem exp_neg_le_one {x : α} (hx : 0 ≤ x) : exp (-x) ≤ ofRat (1 : α) := by
  refine le_trans (exp_neg_antitone OrderedFieldFacts.le_refl hx) ?_
  rw [show (-0 : α) = 0 by constructive_ring]; exact exp_zero_equal_one.1

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem one_sub_le_one {E : Bracket α} (h : ofRat (0 : α) ≤ E) : sub (ofRat (1 : α)) E ≤ ofRat (1 : α) := by
  intro n; have := h n; simp only [sub, add, neg, ofRat] at this ⊢; constructive_linarith

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem col_factor (s : α) : (2 * (1 + s * s))⁻¹ = 1 / 2 * angleRate s := by
  unfold angleRate
  have hc := col_c_pos s
  have h1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (show (0 : α) < 2 * (1 + s * s) by constructive_linarith))
  have h2 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hc)
  have k1 : (2 * (1 + s * s))⁻¹ * ((1 + s * s) * (1 + s * s)⁻¹) = (2 * (1 + s * s))⁻¹ * 1 := by rw [h2]
  have k2 : 2 * (1 + s * s) * (2 * (1 + s * s))⁻¹ * (1 + s * s)⁻¹ = 1 * (1 + s * s)⁻¹ := by rw [h1]
  constructive_linarith

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- The lower constant: (1 − e^(−R²))/2. -/
def lowConst (R : α) : Bracket α := scale (1 / 2) (sub (ofRat (1 : α)) (exp (-(R * R))))

end Generic

section Bounds
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (R : α) (hR : 0 ≤ R)


theorem lowConst_nonneg : ofRat (0 : α) ≤ lowConst R :=
  zero_le_scale (by (first | decide +kernel | constructive_ring | constructive_linarith)) (zero_le_sub_of_le (exp_neg_le_one (OrderedFieldFacts.mul_self_nonneg R)))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem half_nonneg' : ofRat (0 : α) ≤ ofRat (1 / 2 : α) := fun _ => by show (0 : α) ≤ 1 / 2; constructive_linarith

end Generic

/-- Each column is at most half the angle height. -/
theorem wedge_col_le (s : α) (hs : 0 ≤ s ∧ s ≤ 1) :
    (wedgeColumns R hR).toBoxHeights.height s hs ≤ (angleBox (ofRat (1 / 2 : α)) half_nonneg').toBoxHeights.height s hs := by
  show mul (ofRat (1 : α)) (colSide R hR s).toBoxHeights.area ≤ mul (ofRat (1 / 2 : α)) (ofRat (angleRate s))
  have hk0 : 0 ≤ (2 * (1 + s * s))⁻¹ := by
    have := OrderedFieldFacts.inv_pos_of_pos (show (0 : α) < 2 * (1 + s * s) by have := col_c_pos s; constructive_linarith); constructive_linarith
  refine le_trans (one_mul_equal _).1 (le_trans (col_area_equal_rule R hR s).1 ?_)
  refine le_trans (scale_le_ofRat hk0 (one_sub_le_one (exp_neg_between_zero_and_two_over _ (row_nonneg R s)).1)) ?_
  rw [show (2 * (1 + s * s))⁻¹ * 1 = 1 / 2 * angleRate s by rw [col_factor]; constructive_linarith]
  exact (mul_ofRat _ _).2

/-- Each column is at least (1 − e^(−R²))/2 times the angle height. -/
theorem wedge_col_ge (s : α) (hs : 0 ≤ s ∧ s ≤ 1) :
    (angleBox (lowConst R) (lowConst_nonneg R)).toBoxHeights.height s hs ≤ (wedgeColumns R hR).toBoxHeights.height s hs := by
  show mul (lowConst R) (ofRat (angleRate s)) ≤ mul (ofRat (1 : α)) (colSide R hR s).toBoxHeights.area
  have hk0 : 0 ≤ (2 * (1 + s * s))⁻¹ := by
    have := OrderedFieldFacts.inv_pos_of_pos (show (0 : α) < 2 * (1 + s * s) by have := col_c_pos s; constructive_linarith); constructive_linarith
  have e : mul (lowConst R) (ofRat (angleRate s)) ≈ scale (2 * (1 + s * s))⁻¹ (sub (ofRat (1 : α)) (exp (-(R * R)))) :=
    yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨1 / 2 * (1 - (exp (-(R * R))).lo n) * angleRate s,
        mul_holds (scale_holds _ (sub_holds (ofRat_holds 1 n) (holds_lo _ n))) (ofRat_holds _ n), by
        rw [show 1 / 2 * (1 - (exp (-(R * R))).lo n) * angleRate s =
          (2 * (1 + s * s))⁻¹ * (1 - (exp (-(R * R))).lo n) by rw [col_factor]; constructive_linarith]
        exact scale_holds _ (sub_holds (ofRat_holds 1 n) (holds_lo _ n))⟩
  have Es : exp (-(R * R + (R * s) * (R * s))) ≤ exp (-(R * R)) :=
    exp_neg_antitone (OrderedFieldFacts.mul_self_nonneg R) (by have := OrderedFieldFacts.mul_self_nonneg (R * s); constructive_linarith)
  exact le_trans e.1 (le_trans (scale_le_scale_of_nonneg hk0 (sub_le_sub_left Es))
    (le_trans (col_area_equal_rule R hR s).2 (one_mul_equal _).2))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem scale_two_half (X : Bracket α) : scale 2 (scale (1 / 2) X) ≈ X :=
  equal_trans (GammaStep.scale_scale _ _ _) (by rw [show (2 : α) * (1 / 2) = 1 by constructive_linarith]; exact scale_one_equal X)

end Generic

/-- **Step 4 of Γ(1/2)² = π**: the square of the bell area to R sits between (1 − e^(−R²))·π/4 and π/4. Rows of
    the wedge 0 ≤ y ≤ x ≤ R give A(R)²/2; columns along each slope s give (1 − e^(−R²(1 + s²)))/(2(1 + s²)), which
    sits between (1 − e^(−R²))/2 and 1/2 times the angle height 1/(1 + s²), whose area to 1 is π/4. -/
theorem bell_area_square_between :
    scale (1 / 4) (mul (sub (ofRat (1 : α)) (exp (-(R * R)))) (pi (α := α))) ≤ mul (bellArea R hR) (bellArea R hR) ∧
      mul (bellArea R hR) (bellArea R hR) ≤ scale (1 / 4) (pi (α := α)) := by
  have fub := equal_trans (equal_symm (area_under_bell_area_times_bell_equal_half_square R hR)) (wedge_rows_equal_columns R hR)
  have up := yield_area_monotone_in_curve_of_box_heights _ _ (wedge_col_le R hR)
  have dn := yield_area_monotone_in_curve_of_box_heights _ _ (wedge_col_ge R hR)
  have q := angle_area_to_one_equal_quarter_pi (α := α)
  have h2 : (0 : α) ≤ 2 := by (first | decide | constructive_ring | constructive_linarith)
  constructor
  · have l1 := scale_le_scale_of_nonneg h2 (le_trans (angle_box_area _ _).2 (le_trans dn fub.2))
    refine le_trans ?_ (le_trans l1 (scale_two_half _).1)
    show scale (1 / 4) (mul (sub (ofRat (1 : α)) (exp (-(R * R)))) (pi (α := α))) ≤
      scale 2 (mul (scale (1 / 2) (sub (ofRat (1 : α)) (exp (-(R * R))))) (angleArea 1 _))
    refine le_trans (mul_scale_left _ _ _).2 (le_trans (mul_congr (equal_symm q) (equal_refl _)).1 ?_)
    exact le_trans (scale_two_half _).2 (scale_le_scale_of_nonneg h2 (mul_scale_left _ _ _).2)
  · refine le_trans (scale_two_half _).2 (le_trans (scale_le_scale_of_nonneg h2 (le_trans fub.1 (le_trans up
      (angle_box_area _ _).1))) ?_)
    refine le_trans (scale_le_scale_of_nonneg h2 (mul_ofRat_equal_scale _ _).1) (le_trans (scale_two_half _).1 q.1)

end Bounds

end Moves.Limits.SwapOrder
