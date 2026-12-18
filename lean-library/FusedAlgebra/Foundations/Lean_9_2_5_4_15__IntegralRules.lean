/-
# The rules of the integral (9.2.5.4.15)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_15__integral-rules/

  Brennan (Dec 13, 2026): "Yes build those 5 steps". This is step 2 of 5 toward Gamma: areas add, scale, keep order,
  and split at any point.

  Add, scale and order are one line each: the left sum of f + g is the left sum of f plus that of g, so one fraction
  sits inside both brackets at every step. Splitting is the one with a picture. The left sums on [a, b] and [b, c]
  use different box widths, so they don't line up. Cut [a, c] into 2ʲ equal boxes instead: one of its edges, b', is
  within a box of b, and at b' the boxes on the left plus the boxes on the right are all of them. Cutting every box
  of any even grid into smaller ones moves its sum by at most L·(length)·(width) (`boxSum_refine_close`), so every
  even grid is near the left sums (`leftSum_near_boxSum`); and moving an end of an interval by d moves its left sums
  by at most d times a fixed size (`leftSum_move_ends`), so the left sums at b' are near those at b. One argument
  for every b; no case split.

  Since Dec 18, 2026 everything here holds in any ordered field with whole numbers above every element (the
  fractions of page 9.2.5.7, or core's `Rat`), proved without choice. Until then the split used that a, b and c are
  fractions, so b − a and c − b are whole numbers of one 1/D (`exists_common_grid`, kept at `Rat`); the edge of a
  fine grid near b replaced it.

  Known math: all of it (linearity, monotonicity and additivity of the Riemann integral). Ours: the route on brackets
  in core Lean. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_14__Integral

namespace Moves.Limits.IntegralRules

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral CircleOp.E Moves.Limits.SeriesProduct Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## Add, scale, order -/

/-- The left sum of f + g is the left sum of f plus that of g. -/
theorem leftSum_add (f g : α → α) (a b : α) (n : Nat) :
    leftSum (fun x => f x + g x) a b n = leftSum f a b n + leftSum g a b n := by
  unfold leftSum; rw [← rsum_add]; apply rsum_congr; intro k _; dsimp only; constructive_ring

/-- The left sum of c · f is c times the left sum of f. -/
theorem leftSum_scale (c : α) (f : α → α) (a b : α) (n : Nat) :
    leftSum (fun x => c * f x) a b n = c * leftSum f a b n := by
  unfold leftSum; rw [← rsum_mul]; apply rsum_congr; intro k _; dsimp only; constructive_ring

/-- The left sum at step n lies inside the area's step-n bracket. -/
theorem area_holds_leftSum {f : α → α} {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    (n : Nat) : (areaUnder f a b L hab hL hf).Holds n (leftSum f a b n) := leftSum_holds hab hL hf (Nat.le_refl n)

/-- **The area does not depend on which slope bound is used.** Two slope bounds give brackets around the same left
    sums, so the same number. -/
theorem area_independent_of_slope_bound {f : α → α} {a b L L' : α} (hab : a ≤ b) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hf : SlopeBound f a b L) (hf' : SlopeBound f a b L') :
    areaUnder f a b L hab hL hf ≈ areaUnder f a b L' hab hL' hf' :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨leftSum f a b n, leftSum f a b n, area_holds_leftSum hab hL hf n, area_holds_leftSum hab hL' hf' n,
      by constructive_linarith, by constructive_linarith⟩

/-- **The fraction-curve setting of yield equal area of sum and sum of areas** (the move itself, for curves whose
    heights are numbers, is `NumberCurveRules.yield_equal_area_of_sum_and_sum_of_areas`) (Brennan's move review, Dec 14, 2026: "Merge them").

    Plain words: the area under f + g is the area under f plus the area under g.

    Formal: for f and g with slope bounds Lf and Lg on [a, b] and f + g with slope bound L,
    areaUnder (f + g) a b ≈ areaUnder f a b + areaUnder g a b.

    Familiar name: the integral is additive (linearity). Mathlib: `intervalIntegral.integral_add`.
    Example: x + x² from 0 to 1 has area 1/2 + 1/3. -/
theorem yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves {f g : α → α} {a b Lf Lg L : α} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hL : 0 ≤ L)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (hfg : SlopeBound (fun x => f x + g x) a b L) :
    areaUnder (fun x => f x + g x) a b L hab hL hfg ≈ add (areaUnder f a b Lf hab hLf hf) (areaUnder g a b Lg hab hLg hg) :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨leftSum f a b n + leftSum g a b n, leftSum f a b n + leftSum g a b n,
      leftSum_add f g a b n ▸ area_holds_leftSum hab hL hfg n,
      add_holds (area_holds_leftSum hab hLf hf n) (area_holds_leftSum hab hLg hg n),
      by constructive_linarith, by constructive_linarith⟩

/-- **The fraction-curve setting of yield equal area of scaled curve and scaled area** (the move itself, for curves
    whose heights are numbers, is `NumberCurveRules.yield_equal_area_of_scaled_curve_and_scaled_area`)
    (Brennan's move review, Dec 14, 2026: "Merge all three").

    Plain words: stretch a curve's height by c and its area stretches by c (and flips sign when c is negative).

    Formal: for f with slope bound L on [a, b] and c · f with slope bound L', areaUnder (c · f) a b ≈ c · areaUnder f a b.

    Familiar name: constants come out of the integral. Mathlib: `intervalIntegral.integral_const_mul`.
    Example: 3x from 0 to 1 has area 3 · 1/2. -/
theorem yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve {f : α → α} {a b L L' : α} (c : α) (hab : a ≤ b) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hf : SlopeBound f a b L) (hcf : SlopeBound (fun x => c * f x) a b L') :
    areaUnder (fun x => c * f x) a b L' hab hL' hcf ≈ scale c (areaUnder f a b L hab hL hf) :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨c * leftSum f a b n, c * leftSum f a b n,
      leftSum_scale c f a b n ▸ area_holds_leftSum hab hL' hcf n,
      scale_holds c (area_holds_leftSum hab hL hf n), by constructive_linarith, by constructive_linarith⟩

/-- **The fraction-curve setting of yield area monotone in curve** (the move itself, for curves whose heights are
    numbers, is `NumberCurveRules.yield_area_monotone_in_curve`) (Brennan's move review, Dec 14, 2026).

    Plain words: a curve that is never above another has no more area under it.

    Formal: for f, g with slope bounds on [a, b] and f x ≤ g x for every x in [a, b], areaUnder f a b ≤ areaUnder g a b.

    Familiar name: the integral keeps order (monotonicity). Mathlib: `intervalIntegral.integral_mono_on`.
    Example: x² ≤ x on [0, 1], so 1/3 ≤ 1/2. -/
theorem yield_area_monotone_in_curve_of_fraction_curves {f g : α → α} {a b Lf Lg : α} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (hle : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    areaUnder f a b Lf hab hLf hf ≤ areaUnder g a b Lg hab hLg hg := by
  intro n
  have hs : leftSum f a b n ≤ leftSum g a b n := by
    unfold leftSum
    apply rsum_le
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab n hk
    have hw := boxWidth_nonneg hab n
    have := hle (boxPoint a b n k) h1 (by constructive_linarith)
    exact yield_product_monotone_in_one_input .weak .second this hw
  have e1 := errBar_nonneg hab hLf n
  have e2 := errBar_nonneg hab hLg n
  show leftSum f a b n - errBar a b Lf n ≤ leftSum g a b n + errBar a b Lg n
  constructive_linarith


/-! ## Split at any point -/

/-- **K boxes of width w from a.** Plain words: add up width times height at each box's left edge, for K boxes of width w
    starting at a. Formal: Σ_{k < K} w · f (a + k w). The left sum at step n is the case K = 2ⁿ, w = (b − a)/2ⁿ. -/
def boxSum (f : α → α) (a w : α) (K : Nat) : α := rsum (fun k => w * f (a + (k : α) * w)) K

/-- The left sum is K = 2ⁿ boxes of width (b − a)/2ⁿ. -/
theorem leftSum_eq_boxSum (f : α → α) (a b : α) (n : Nat) :
    leftSum f a b n = boxSum f a (boxWidth a b n) (boxCount n) := rfl

/-- Summing m + J terms is the first m plus the next J. -/
theorem rsum_append (g : Nat → α) (m : Nat) : ∀ J, rsum g (m + J) = rsum g m + rsum (fun j => g (m + j)) J
  | 0 => by simp only [rsum, Nat.add_zero]; constructive_ring
  | J + 1 => by
    rw [show m + (J + 1) = m + J + 1 by constructive_linarith]; simp only [rsum]; rw [rsum_append g m J]
    constructive_ring

/-- Summing K·J terms is summing K blocks of J. -/
theorem rsum_blocks (g : Nat → α) (J : Nat) : ∀ K, rsum g (K * J) = rsum (fun k => rsum (fun j => g (k * J + j)) J) K
  | 0 => by rw [Nat.zero_mul]; rfl
  | K + 1 => by
    rw [show (K + 1) * J = K * J + J by rw [Nat.succ_mul]]
    rw [rsum_append, rsum_blocks g J K]; simp only [rsum]

/-- The boxes after the first m start where the first m end. -/
theorem boxSum_append (f : α → α) (a w : α) (m J : Nat) :
    boxSum f a w (m + J) = boxSum f a w m + boxSum f (a + (m : α) * w) w J := by
  unfold boxSum; rw [rsum_append]; congr 1; apply rsum_congr; intro j _
  show w * f (a + ((m + j : Nat) : α) * w) = w * f (a + (m : α) * w + (j : α) * w)
  rw [OrderedFieldFacts.natCast_add, show a + ((m : α) + (j : α)) * w = a + (m : α) * w + (j : α) * w by
    constructive_ring]

/-- A slope bound on [a, c] holds on the left part [a, b]. -/
theorem slopeBound_left {f : α → α} {a b c L : α} (hf : SlopeBound f a c L) (hbc : b ≤ c) : SlopeBound f a b L :=
  fun x y hx hxy hy => hf x y hx hxy (by constructive_linarith)

/-- A slope bound on [a, c] holds on the right part [b, c]. -/
theorem slopeBound_right {f : α → α} {a b c L : α} (hf : SlopeBound f a c L) (hab : a ≤ b) : SlopeBound f b c L :=
  fun x y hx hxy hy => hf x y (by constructive_linarith) hxy hy

/-- A whole number J ≥ 1 times its inverse is 1. -/
theorem natCast_mul_inv_self {J : Nat} (hJ : 0 < J) : (J : α) * (J : α)⁻¹ = 1 :=
  OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.natCast_ne_zero (Nat.ne_of_lt hJ).symm)

/-- **Cutting every box into J smaller ones moves the sum by at most L·K·w²** (K boxes of width w). -/
theorem boxSum_refine_close {f : α → α} {a w L : α} (hw : 0 ≤ w) (hL : 0 ≤ L) (K J : Nat) (hJ : 0 < J)
    (hf : SlopeBound f a (a + (K : α) * w) L) :
    boxSum f a (w / J) (K * J) - boxSum f a w K ≤ L * K * w * w ∧
    boxSum f a w K - boxSum f a (w / J) (K * J) ≤ L * K * w * w := by
  have hJ1 := natCast_mul_inv_self (α := α) hJ
  have hdiv : w / (J : α) = w * (J : α)⁻¹ := OrderedFieldFacts.div_def w J
  have hv : (0 : α) ≤ w / J := by
    rw [hdiv]; exact yield_product_keeps_sign_above_zero .weak hw
      (yield_inverse_keeps_sign_above_zero .weak OrderedFieldFacts.natCast_nonneg)
  have hJv : (J : α) * (w / J) = w := by
    rw [hdiv, show (J : α) * (w * (J : α)⁻¹) = w * ((J : α) * (J : α)⁻¹) by constructive_ring, hJ1]
    constructive_ring
  have hdiff : boxSum f a (w / J) (K * J) - boxSum f a w K =
      rsum (fun k => rsum (fun j => w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w))) J) K := by
    unfold boxSum
    rw [rsum_blocks, ← rsum_sub]
    apply rsum_congr; intro k _
    have hc := rsum_const (w / J * f (a + (k : α) * w)) J
    have e1 : w * f (a + (k : α) * w) = rsum (fun _ => w / J * f (a + (k : α) * w)) J := by
      rw [hc, show (J : α) * (w / J * f (a + (k : α) * w)) = ((J : α) * (w / J)) * f (a + (k : α) * w) by
        constructive_ring, hJv]
    show rsum (fun j => w / J * f (a + ((k * J + j : Nat) : α) * (w / J))) J - w * f (a + (k : α) * w) = _
    rw [e1, ← rsum_sub]
    apply rsum_congr; intro j _
    have : (a + ((k * J + j : Nat) : α) * (w / J)) = a + (k : α) * w + (j : α) * (w / J) := by
      rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul,
        show a + ((k : α) * (J : α) + (j : α)) * (w / J) = a + (k : α) * ((J : α) * (w / J)) + (j : α) * (w / J) by
          constructive_ring, hJv]
    show w / J * f (a + ((k * J + j : Nat) : α) * (w / J)) - w / J * f (a + (k : α) * w) = _
    rw [this]; constructive_ring
  have hterm : ∀ k, k < K → ∀ j, j < J →
      w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w)) ≤ w / J * (L * w) ∧
      -(w / J * (L * w)) ≤ w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w)) := by
    intro k hk j hj
    have hk0 : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg
    have hk1 : (k : α) + 1 ≤ (K : α) := by
      have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (show k + 1 ≤ K from hk)
      rwa [OrderedFieldFacts.natCast_add, Semiring.natCast_one] at this
    have hj0 : (0 : α) ≤ (j : α) := OrderedFieldFacts.natCast_nonneg
    have hj1 : (j : α) ≤ (J : α) := OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hj)
    have p1 : 0 ≤ (k : α) * w := yield_product_keeps_sign_above_zero .weak hk0 hw
    have p2 : 0 ≤ (j : α) * (w / J) := yield_product_keeps_sign_above_zero .weak hj0 hv
    have m1 : ((k : α) + 1) * w ≤ (K : α) * w := yield_product_monotone_in_one_input .weak .first hk1 hw
    have m2 : (j : α) * (w / J) ≤ (J : α) * (w / J) := yield_product_monotone_in_one_input .weak .first hj1 hv
    obtain ⟨s1, s2⟩ := hf (a + (k : α) * w) (a + (k : α) * w + (j : α) * (w / J)) (by constructive_linarith)
      (by constructive_linarith) (by constructive_linarith)
    have b1 : L * ((j : α) * (w / J)) ≤ L * w :=
      yield_product_monotone_in_one_input .weak .second (show (j : α) * (w / J) ≤ w by constructive_linarith) hL
    have q1 : w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w)) ≤ w / J * (L * w) :=
      yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hv
    have q2 : w / J * -(L * w) ≤ w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w)) :=
      yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hv
    constructor <;> constructive_linarith
  have inner : ∀ k, k < K →
      rsum (fun j => w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w))) J ≤ L * w * w ∧
      -(L * w * w) ≤ rsum (fun j => w / J * (f (a + (k : α) * w + (j : α) * (w / J)) - f (a + (k : α) * w))) J := by
    intro k hk
    have u := rsum_le _ (fun _ => w / J * (L * w)) J (fun j hj => (hterm k hk j hj).1)
    have l := rsum_le (fun _ => -(w / J * (L * w))) _ J (fun j hj => (hterm k hk j hj).2)
    rw [rsum_const] at u l
    have e : (J : α) * (w / J * (L * w)) = L * w * w := by
      rw [show (J : α) * (w / J * (L * w)) = ((J : α) * (w / J)) * (L * w) by constructive_ring, hJv]
      constructive_ring
    constructor <;> constructive_linarith
  have u := rsum_le _ (fun _ => L * w * w) K (fun k hk => (inner k hk).1)
  have l := rsum_le (fun _ => -(L * w * w)) _ K (fun k hk => (inner k hk).2)
  rw [rsum_const] at u l
  rw [hdiff]
  constructor <;> constructive_linarith

/-- There is always at least one box. -/
theorem boxCount_pos : ∀ n, 0 < boxCount n
  | 0 => by decide
  | n + 1 => by have := boxCount_pos n; simp only [boxCount]; constructive_linarith

/-- An interval of length 0 has boxes of width 0. -/
theorem boxWidth_self (a : α) : ∀ n, boxWidth a a n = 0
  | 0 => by simp only [boxWidth]; constructive_ring
  | n + 1 => by simp only [boxWidth]; rw [boxWidth_self a n, OrderedFieldFacts.div_def, OrderedFieldFacts.zero_mul]

/-- **A sum on any even grid is near the left sums**: K boxes of width w filling [a, b] sum to within
    L·(b − a)·(boxWidth n + w) of the left sum over 2ⁿ boxes. -/
theorem leftSum_near_boxSum {f : α → α} {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    {w : α} (hw : 0 ≤ w) (K : Nat) (hK : (K : α) * w = b - a) (n : Nat) :
    leftSum f a b n - boxSum f a w K ≤ L * (b - a) * (boxWidth a b n + w) ∧
    boxSum f a w K - leftSum f a b n ≤ L * (b - a) * (boxWidth a b n + w) := by
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · -- no boxes: the interval is a single point
    subst h0
    rw [Semiring.natCast_zero, OrderedFieldFacts.zero_mul] at hK
    have hba : b = a := by constructive_linarith
    subst hba
    have hz : leftSum f b b n = 0 := by
      unfold leftSum
      rw [show rsum (fun k => boxWidth b b n * f (boxPoint b b n k)) (boxCount n) = rsum (fun _ => (0 : α)) (boxCount n) from
        rsum_congr _ (fun k _ => by rw [boxWidth_self]; constructive_ring), rsum_const]
      constructive_ring
    have hz2 : boxSum f b w 0 = 0 := rfl
    rw [hz, hz2]; constructor <;> constructive_linarith
  · have hc := boxWidth_mul_count a b n
    have hcp := boxCount_pos n
    have hbw := boxWidth_nonneg hab n
    have hend1 : a + (boxCount n : α) * boxWidth a b n = b := by
      rw [show a + (boxCount n : α) * boxWidth a b n = a + boxWidth a b n * (boxCount n : α) by constructive_ring, hc]
      constructive_ring
    have hend2 : a + (K : α) * w = b := by rw [hK]; constructive_ring
    have r1 := boxSum_refine_close (f := f) (a := a) hbw hL (boxCount n) K hpos (by rw [hend1]; exact hf)
    have r2 := boxSum_refine_close (f := f) (a := a) hw hL K (boxCount n) hcp (by rw [hend2]; exact hf)
    have hK1 := natCast_mul_inv_self (α := α) hpos
    have hc1 := natCast_mul_inv_self (α := α) hcp
    have heq : boxSum f a (boxWidth a b n / K) (boxCount n * K) = boxSum f a (w / boxCount n) (K * boxCount n) := by
      rw [Nat.mul_comm]
      have : boxWidth a b n / (K : α) = w / (boxCount n : α) := by
        rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]
        calc boxWidth a b n * (K : α)⁻¹
            = boxWidth a b n * (K : α)⁻¹ * ((boxCount n : α) * (boxCount n : α)⁻¹) := by
              rw [hc1]; constructive_ring
          _ = (boxWidth a b n * (boxCount n : α)) * (K : α)⁻¹ * (boxCount n : α)⁻¹ := by constructive_ring
          _ = ((K : α) * w) * (K : α)⁻¹ * (boxCount n : α)⁻¹ := by rw [hc, hK]
          _ = w * (boxCount n : α)⁻¹ * ((K : α) * (K : α)⁻¹) := by constructive_ring
          _ = w * (boxCount n : α)⁻¹ := by rw [hK1]; constructive_ring
      rw [this]
    rw [← leftSum_eq_boxSum] at r1
    rw [heq] at r1
    have e1 : L * (boxCount n : α) * boxWidth a b n * boxWidth a b n = L * (b - a) * boxWidth a b n := by
      rw [← hc]; constructive_ring
    have e2 : L * (K : α) * w * w = L * (b - a) * w := by rw [← hK]; constructive_ring
    constructor <;> constructive_linarith

/-- A shorter interval from the same start has narrower boxes. -/
theorem boxWidth_le_of_shorter {a b c : α} (hbc : b ≤ c) : ∀ n, boxWidth a b n ≤ boxWidth a c n
  | 0 => by simp only [boxWidth]; constructive_linarith
  | n + 1 => by have := boxWidth_le_of_shorter (a := a) hbc n; simp only [boxWidth]; constructive_linarith

/-- A shorter interval to the same end has narrower boxes. -/
theorem boxWidth_le_of_later_start {a b c : α} (hab : a ≤ b) : ∀ n, boxWidth b c n ≤ boxWidth a c n
  | 0 => by simp only [boxWidth]; constructive_linarith
  | n + 1 => by have := boxWidth_le_of_later_start (c := c) hab n; simp only [boxWidth]; constructive_linarith

/-! ### Moving the ends of an interval a little -/

/-- A curve with a slope bound on [a, c] stays within some B of 0 there: within L·(c − a) of its height at a. -/
theorem exists_size_bound {f : α → α} {a c L : α} (hac : a ≤ c) (hL : 0 ≤ L) (hf : SlopeBound f a c L) :
    ∃ B, 0 ≤ B ∧ ∀ t, a ≤ t → t ≤ c → -B ≤ f t ∧ f t ≤ B := by
  have hE : 0 ≤ L * (c - a) := yield_product_keeps_sign_above_zero .weak hL (by constructive_linarith)
  have near : ∀ t, a ≤ t → t ≤ c → f t - f a ≤ L * (c - a) ∧ f a - f t ≤ L * (c - a) := by
    intro t hat htc
    obtain ⟨s1, s2⟩ := hf a t OrderedFieldFacts.le_refl hat htc
    have m : L * (t - a) ≤ L * (c - a) :=
      yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hL
    constructor <;> constructive_linarith
  by_cases h : 0 ≤ f a
  · exact ⟨f a + L * (c - a), by constructive_linarith, fun t hat htc => by
      have := near t hat htc; constructor <;> constructive_linarith⟩
  · have h' : f a < 0 := OrderedFieldFacts.lt_of_not_le h
    exact ⟨-f a + L * (c - a), by constructive_linarith, fun t hat htc => by
      have := near t hat htc; constructor <;> constructive_linarith⟩

/-- A slope bound read both ways: two points of [a, c] within d of each other have heights within L·d. -/
theorem slope_within {f : α → α} {a c L d x y : α} (hL : 0 ≤ L) (hf : SlopeBound f a c L)
    (hx : a ≤ x ∧ x ≤ c) (hy : a ≤ y ∧ y ≤ c) (hd : -d ≤ y - x ∧ y - x ≤ d) :
    -(L * d) ≤ f y - f x ∧ f y - f x ≤ L * d := by
  by_cases h : x ≤ y
  · obtain ⟨s1, s2⟩ := hf x y hx.1 h hy.2
    have m : L * (y - x) ≤ L * d := yield_product_monotone_in_one_input .weak .second hd.2 hL
    constructor <;> constructive_linarith
  · have h' : y ≤ x := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le h)
    obtain ⟨s1, s2⟩ := hf y x hy.1 h' hx.2
    have m : L * (x - y) ≤ L * d := yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hL
    constructor <;> constructive_linarith

/-- Box widths of two intervals whose lengths differ by at most e differ by at most the width e makes. -/
theorem boxWidth_within {a b a' b' e : α} (h : -e ≤ (b - a) - (b' - a') ∧ (b - a) - (b' - a') ≤ e) :
    ∀ n, -boxWidth 0 e n ≤ boxWidth a b n - boxWidth a' b' n ∧ boxWidth a b n - boxWidth a' b' n ≤ boxWidth 0 e n
  | 0 => by simp only [boxWidth]; constructor <;> constructive_linarith
  | n + 1 => by
    have ih := boxWidth_within h n
    simp only [boxWidth]; constructor <;> constructive_linarith

/-- Grid points of two intervals whose ends are within d of each other are within 3d of each other. -/
theorem boxPoint_within {a b a' b' d : α} {n k : Nat} (hd : 0 ≤ d) (ha : -d ≤ a - a' ∧ a - a' ≤ d)
    (hb : -d ≤ b - b' ∧ b - b' ≤ d) (hk : k < boxCount n) :
    -(3 * d) ≤ boxPoint a b n k - boxPoint a' b' n k ∧ boxPoint a b n k - boxPoint a' b' n k ≤ 3 * d := by
  have h2d : (0 : α) ≤ 2 * d := by constructive_linarith
  have hv0 := boxWidth_nonneg h2d n
  have hvc := boxWidth_mul_count 0 (2 * d) n
  have hww := boxWidth_within (a := a) (b := b) (a' := a') (b' := b') (e := 2 * d)
    ⟨by constructive_linarith, by constructive_linarith⟩ n
  have hk0 : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg
  have hkc : (k : α) ≤ (boxCount n : α) := OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hk)
  -- k times the width gap is at most 2d
  have m : (k : α) * boxWidth 0 (2 * d) n ≤ (boxCount n : α) * boxWidth 0 (2 * d) n :=
    yield_product_monotone_in_one_input .weak .first hkc hv0
  have e : (boxCount n : α) * boxWidth 0 (2 * d) n = 2 * d := by
    rw [show (boxCount n : α) * boxWidth 0 (2 * d) n = boxWidth 0 (2 * d) n * (boxCount n : α) by
      constructive_ring, hvc]; constructive_ring
  have kw := mul_within (u := (k : α)) (U := (k : α)) (v := boxWidth a b n - boxWidth a' b' n)
    (V := boxWidth 0 (2 * d) n) ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩ hww
  unfold boxPoint
  constructor <;> constructive_linarith

/-- **Moving the ends of an interval by at most d moves its left sums by at most d·(2B + 3L·(c − a))**, for
    intervals inside [lo, hi] where f has slope bound L and stays within B of 0. -/
theorem leftSum_move_ends {f : α → α} {lo hi L B d a b a' b' : α} (hL : 0 ≤ L) (hf : SlopeBound f lo hi L)
    (hB : ∀ t, lo ≤ t → t ≤ hi → -B ≤ f t ∧ f t ≤ B) (hd : 0 ≤ d)
    (hab : a ≤ b) (hab' : a' ≤ b') (hlo : lo ≤ a) (hhi : b ≤ hi) (hlo' : lo ≤ a') (hhi' : b' ≤ hi)
    (ha : -d ≤ a - a' ∧ a - a' ≤ d) (hb : -d ≤ b - b' ∧ b - b' ≤ d) (n : Nat) :
    leftSum f a b n - leftSum f a' b' n ≤ d * (2 * B + 3 * (L * (hi - lo))) ∧
    leftSum f a' b' n - leftSum f a b n ≤ d * (2 * B + 3 * (L * (hi - lo))) := by
  have h2d : (0 : α) ≤ 2 * d := by constructive_linarith
  have hv0 := boxWidth_nonneg h2d n
  have hvc := boxWidth_mul_count 0 (2 * d) n
  have hww := boxWidth_within (a := a) (b := b) (a' := a') (b' := b') (e := 2 * d)
    ⟨by constructive_linarith, by constructive_linarith⟩ n
  have hw' := boxWidth_nonneg hab' n
  have hc' := boxWidth_mul_count a' b' n
  have hB0 : 0 ≤ B := by have := hB lo OrderedFieldFacts.le_refl (by constructive_linarith); constructive_linarith
  have hterm : ∀ k, k < boxCount n →
      boxWidth a b n * f (boxPoint a b n k) - boxWidth a' b' n * f (boxPoint a' b' n k) ≤
        boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d)) ∧
      -(boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d))) ≤
        boxWidth a b n * f (boxPoint a b n k) - boxWidth a' b' n * f (boxPoint a' b' n k) := by
    intro k hk
    obtain ⟨i1, i2⟩ := box_inside hab n hk
    obtain ⟨i1', i2'⟩ := box_inside hab' n hk
    have hwn := boxWidth_nonneg hab n
    have hp := boxPoint_within (n := n) (k := k) hd ha hb hk
    have hfp := slope_within (f := f) hL hf (x := boxPoint a' b' n k) (y := boxPoint a b n k)
      ⟨by unfold boxPoint at i1' ⊢; constructive_linarith, by constructive_linarith⟩
      ⟨by unfold boxPoint at i1 ⊢; constructive_linarith, by constructive_linarith⟩ hp
    have hfb := hB (boxPoint a b n k) (by unfold boxPoint at i1 ⊢; constructive_linarith) (by constructive_linarith)
    have t1 := mul_within (u := boxWidth a b n - boxWidth a' b' n) (U := boxWidth 0 (2 * d) n)
      (v := f (boxPoint a b n k)) (V := B) hww hfb
    have t2 := mul_within (u := boxWidth a' b' n) (U := boxWidth a' b' n)
      (v := f (boxPoint a b n k) - f (boxPoint a' b' n k)) (V := L * (3 * d))
      ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩ hfp
    have split : boxWidth a b n * f (boxPoint a b n k) - boxWidth a' b' n * f (boxPoint a' b' n k) =
        (boxWidth a b n - boxWidth a' b' n) * f (boxPoint a b n k) +
          boxWidth a' b' n * (f (boxPoint a b n k) - f (boxPoint a' b' n k)) := by constructive_ring
    rw [split]; constructor <;> constructive_linarith
  have hdiff : leftSum f a b n - leftSum f a' b' n =
      rsum (fun k => boxWidth a b n * f (boxPoint a b n k) - boxWidth a' b' n * f (boxPoint a' b' n k))
        (boxCount n) := by unfold leftSum; rw [← rsum_sub]
  have u := rsum_le _ (fun _ => boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d))) _
    (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d)))) _ _
    (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  rw [← hdiff] at u l
  have e : (boxCount n : α) * (boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d))) =
      2 * d * B + (b' - a') * (L * (3 * d)) := by
    rw [show (boxCount n : α) * (boxWidth 0 (2 * d) n * B + boxWidth a' b' n * (L * (3 * d))) =
      (boxWidth 0 (2 * d) n * (boxCount n : α)) * B + (boxWidth a' b' n * (boxCount n : α)) * (L * (3 * d)) by
        constructive_ring, hvc, hc']
    constructive_ring
  have hLd : 0 ≤ L * (3 * d) := yield_product_keeps_sign_above_zero .weak hL (by constructive_linarith)
  have m : (b' - a') * (L * (3 * d)) ≤ (hi - lo) * (L * (3 * d)) :=
    yield_product_monotone_in_one_input .weak .first (by constructive_linarith) hLd
  have e2 : (hi - lo) * (L * (3 * d)) = d * (3 * (L * (hi - lo))) := by constructive_ring
  constructor <;> constructive_linarith

/-- Some whole number k ≤ N passes the test p and, unless k = N, k + 1 fails it: walk up from 0 while p holds. -/
theorem exists_last_step {p : Nat → Bool} (h0 : p 0 = true) :
    ∀ N, ∃ k, k ≤ N ∧ p k = true ∧ (k < N → p (k + 1) = false)
  | 0 => ⟨0, Nat.le_refl 0, h0, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | N + 1 => by
    obtain ⟨k, hkN, hk, hnext⟩ := exists_last_step h0 N
    rcases Nat.lt_or_ge k N with hlt | hge
    · exact ⟨k, Nat.le_succ_of_le hkN, hk, fun _ => hnext hlt⟩
    · have hkN' : k = N := Nat.le_antisymm hkN hge
      subst hkN'
      cases hP : p (k + 1) with
      | true => exact ⟨k + 1, Nat.le_refl _, hP, fun h => absurd h (Nat.lt_irrefl _)⟩
      | false => exact ⟨k, Nat.le_succ k, hk, fun _ => hP⟩

/-- **A grid edge near any point**: cut [a, c] into 2ʲ boxes; some edge a + k·w is at most b and within one box
    of it. -/
theorem exists_grid_edge_near {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) (j : Nat) :
    ∃ k, k ≤ boxCount j ∧ a + (k : α) * boxWidth a c j ≤ b ∧ b ≤ a + (k : α) * boxWidth a c j + boxWidth a c j := by
  have hac : a ≤ c := OrderedFieldFacts.le_trans hab hbc
  have hw := boxWidth_nonneg hac j
  have hc := boxWidth_mul_count a c j
  obtain ⟨k, hkN, hk, hnext⟩ := exists_last_step (p := fun k => decide (a + (k : α) * boxWidth a c j ≤ b))
    (by apply _root_.decide_eq_true
        show a + ((0 : Nat) : α) * boxWidth a c j ≤ b
        rw [Semiring.natCast_zero]; constructive_linarith) (boxCount j)
  have hk : a + (k : α) * boxWidth a c j ≤ b := of_decide_eq_true hk
  refine ⟨k, hkN, hk, ?_⟩
  rcases Nat.lt_or_ge k (boxCount j) with hlt | hge
  · have hn : ¬ (a + ((k + 1 : Nat) : α) * boxWidth a c j ≤ b) := of_decide_eq_false (hnext hlt)
    have : b < a + ((k + 1 : Nat) : α) * boxWidth a c j := OrderedFieldFacts.lt_of_not_le hn
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one] at this
    constructive_linarith
  · have hk' : k = boxCount j := Nat.le_antisymm hkN hge
    subst hk'
    have : a + (boxCount j : α) * boxWidth a c j = c := by
      rw [show a + (boxCount j : α) * boxWidth a c j = a + boxWidth a c j * (boxCount j : α) by constructive_ring, hc]
      constructive_ring
    constructive_linarith

/-- **The fraction-curve setting of yield equal area and sum of areas split at point** (the move itself, for curves
    whose heights are numbers, is `NumberCurveRules.yield_equal_area_and_sum_of_areas_split_at_point`)
    (Brennan's move review, Dec 14, 2026).

    Plain words: the area from a to c is the area from a to b plus the area from b to c, for any b in between.
    Picture: cut [a, c] into 2ʲ equal boxes; an edge b' sits within one box of b. The boxes left of b' and right of
    b' add up to all of them, every even grid is near the left sums, and moving the end b to b' moves the left sums
    by at most a fixed multiple of the box width. Both widths shrink, so the two sides meet.

    Formal: for a ≤ b ≤ c and f with slope bound L on [a, c],
    areaUnder f a c ≈ areaUnder f a b + areaUnder f b c.

    Familiar name: the integral is additive over adjacent intervals. Mathlib:
    `intervalIntegral.integral_add_adjacent_intervals`.
    Example: the area under x from 0 to 1 is the area from 0 to 1/3 plus the area from 1/3 to 1. -/
theorem yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve {f : α → α} {a b c L : α} (hab : a ≤ b) (hbc : b ≤ c) (hL : 0 ≤ L)
    (hf : SlopeBound f a c L) :
    areaUnder f a c L (OrderedFieldFacts.le_trans hab hbc) hL hf ≈
      add (areaUnder f a b L hab hL (slopeBound_left hf hbc)) (areaUnder f b c L hbc hL (slopeBound_right hf hab)) := by
  have hac : a ≤ c := OrderedFieldFacts.le_trans hab hbc
  obtain ⟨B, hB0, hB⟩ := exists_size_bound hac hL hf
  have hE : (0 : α) ≤ L * (c - a) := yield_product_keeps_sign_above_zero .weak hL (by constructive_linarith)
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  -- the left sums' step
  obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => L * (c - a) * boxWidth a c j)
    (fun j => by simp only [boxWidth]; constructive_linarith) (ε / 6) (by constructive_linarith)
  -- the grid that has an edge near b
  obtain ⟨j0, hj0⟩ := halving_to_zero (fun j => (9 * (L * (c - a)) + 4 * B) * boxWidth a c j)
    (fun j => by simp only [boxWidth]; constructive_linarith) (ε / 2) (by constructive_linarith)
  have hw := boxWidth_nonneg hac j0
  obtain ⟨k, hkc, hk1, hk2⟩ := exists_grid_edge_near hab hbc j0
  -- b' = a + k·w, and the 2ʲ boxes split there into k and 2ʲ − k
  have hab' : a ≤ a + (k : α) * boxWidth a c j0 := by
    have : 0 ≤ (k : α) * boxWidth a c j0 :=
      yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (a := k)) hw
    constructive_linarith
  have hb'c : a + (k : α) * boxWidth a c j0 ≤ c := OrderedFieldFacts.le_trans hk1 hbc
  have hcw := boxWidth_mul_count a c j0
  have hall : ((boxCount j0 : Nat) : α) * boxWidth a c j0 = c - a := by
    rw [show ((boxCount j0 : Nat) : α) * boxWidth a c j0 = boxWidth a c j0 * (boxCount j0 : α) by constructive_ring, hcw]
  have hrest : ((boxCount j0 - k : Nat) : α) * boxWidth a c j0 = c - (a + (k : α) * boxWidth a c j0) := by
    have hsum : ((boxCount j0 - k : Nat) : α) + (k : α) = (boxCount j0 : α) := by
      rw [← OrderedFieldFacts.natCast_add, Nat.sub_add_cancel hkc]
    have : ((boxCount j0 - k : Nat) : α) = (boxCount j0 : α) - (k : α) := by constructive_linarith
    rw [this, show ((boxCount j0 : α) - (k : α)) * boxWidth a c j0 =
      (boxCount j0 : α) * boxWidth a c j0 - (k : α) * boxWidth a c j0 by constructive_ring, hall]
    constructive_ring
  have hsplit : boxSum f a (boxWidth a c j0) (boxCount j0) = boxSum f a (boxWidth a c j0) k +
      boxSum f (a + (k : α) * boxWidth a c j0) (boxWidth a c j0) (boxCount j0 - k) := by
    rw [← boxSum_append, Nat.add_sub_cancel' hkc]
  let N := n + m0
  -- (1) the whole: the left sum at N is near the 2ʲ boxes
  have n1 := leftSum_near_boxSum hac hL hf hw (boxCount j0) hall N
  -- (2) the left part, on [a, b']
  have n2 := leftSum_near_boxSum hab' hL (slopeBound_left hf hb'c) hw k (by constructive_ring) N
  -- (3) the right part, on [b', c]
  have n3 := leftSum_near_boxSum hb'c hL (slopeBound_right hf hab') hw (boxCount j0 - k) hrest N
  -- (4), (5) moving b' to b
  have mv1 := leftSum_move_ends (f := f) hL hf hB hw hab' hab OrderedFieldFacts.le_refl hb'c
    OrderedFieldFacts.le_refl hbc ⟨by constructive_linarith, by constructive_linarith⟩
    ⟨by constructive_linarith, by constructive_linarith⟩ N
  have mv2 := leftSum_move_ends (f := f) hL hf hB hw hb'c hbc hab' OrderedFieldFacts.le_refl hab
    OrderedFieldFacts.le_refl ⟨by constructive_linarith, by constructive_linarith⟩
    ⟨by constructive_linarith, by constructive_linarith⟩ N
  -- every error is at most L·(c − a)·(W + w), W the width at step N on [a, c]
  have wl := boxWidth_le_of_shorter (a := a) hb'c N
  have wr := boxWidth_le_of_later_start (c := c) hab' N
  have hW := boxWidth_nonneg hac N
  have hWl := boxWidth_nonneg hab' N
  have hWr := boxWidth_nonneg hb'c N
  have x1 : L * (a + (k : α) * boxWidth a c j0 - a) ≤ L * (c - a) :=
    yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hL
  have x2 : L * (a + (k : α) * boxWidth a c j0 - a) * (boxWidth a (a + (k : α) * boxWidth a c j0) N + boxWidth a c j0) ≤
      L * (c - a) * (boxWidth a (a + (k : α) * boxWidth a c j0) N + boxWidth a c j0) :=
    yield_product_monotone_in_one_input .weak .first x1 (by constructive_linarith)
  have x3 : L * (c - a) * (boxWidth a (a + (k : α) * boxWidth a c j0) N + boxWidth a c j0) ≤
      L * (c - a) * (boxWidth a c N + boxWidth a c j0) :=
    yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hE
  have y1 : L * (c - (a + (k : α) * boxWidth a c j0)) ≤ L * (c - a) :=
    yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hL
  have y2 : L * (c - (a + (k : α) * boxWidth a c j0)) * (boxWidth (a + (k : α) * boxWidth a c j0) c N + boxWidth a c j0) ≤
      L * (c - a) * (boxWidth (a + (k : α) * boxWidth a c j0) c N + boxWidth a c j0) :=
    yield_product_monotone_in_one_input .weak .first y1 (by constructive_linarith)
  have y3 : L * (c - a) * (boxWidth (a + (k : α) * boxWidth a c j0) c N + boxWidth a c j0) ≤
      L * (c - a) * (boxWidth a c N + boxWidth a c j0) :=
    yield_product_monotone_in_one_input .weak .second (by constructive_linarith) hE
  have anti := boxWidth_anti hac (show m0 ≤ N from Nat.le_add_left m0 n)
  have ma : L * (c - a) * boxWidth a c N ≤ L * (c - a) * boxWidth a c m0 :=
    yield_product_monotone_in_one_input .weak .second anti hE
  have e1 : boxWidth a c j0 * (2 * B + 3 * (L * (c - a))) + boxWidth a c j0 * (2 * B + 3 * (L * (c - a))) +
      3 * (L * (c - a) * (boxWidth a c N + boxWidth a c j0)) =
      (9 * (L * (c - a)) + 4 * B) * boxWidth a c j0 + 3 * (L * (c - a) * boxWidth a c N) := by constructive_ring
  refine ⟨leftSum f a c N, leftSum f a b N + leftSum f b c N,
    leftSum_holds hac hL hf (Nat.le_add_right n m0),
    add_holds (leftSum_holds hab hL _ (Nat.le_add_right n m0)) (leftSum_holds hbc hL _ (Nat.le_add_right n m0)), ?_⟩
  rw [hsplit] at n1
  clear hB hw hkc hk1 hk2 hcw hall hrest hsplit wl wr hW hWl hWr x1 y1 anti hab' hb'c hE hB0 hε
  -- the error terms as plain unknowns, so the last sum is linear in a few of them
  generalize L * (a + (k : α) * boxWidth a c j0 - a) * (boxWidth a (a + (k : α) * boxWidth a c j0) N + boxWidth a c j0) = A at n2 x2
  generalize L * (c - a) * (boxWidth a (a + (k : α) * boxWidth a c j0) N + boxWidth a c j0) = A' at x2 x3
  generalize L * (c - (a + (k : α) * boxWidth a c j0)) * (boxWidth (a + (k : α) * boxWidth a c j0) c N + boxWidth a c j0) = C at n3 y2
  generalize L * (c - a) * (boxWidth (a + (k : α) * boxWidth a c j0) c N + boxWidth a c j0) = C' at y2 y3
  generalize L * (c - a) * (boxWidth a c N + boxWidth a c j0) = D at n1 x3 y3 e1
  generalize boxWidth a c j0 * (2 * B + 3 * (L * (c - a))) = M at mv1 mv2 e1
  generalize (9 * (L * (c - a)) + 4 * B) * boxWidth a c j0 = G at e1 hj0
  generalize L * (c - a) * boxWidth a c N = H at e1 ma
  generalize L * (c - a) * boxWidth a c m0 = H0 at ma hm0
  constructor <;> constructive_linarith

end Generic

/-- Two lengths that are fractions fit one grid: both are whole numbers of boxes of width 1/D. Stated on core's
    `Rat` (it reads the numerator and denominator), so it reaches choice; the split no longer uses it. -/
theorem exists_common_grid (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ u v D : Nat, 0 < D ∧ r * (D : Rat) = (u : Rat) ∧ s * (D : Rat) = (v : Rat) := by
  have num_den : ∀ q : Rat, q * (q.den : Rat) = (q.num : Rat) := by
    intro q
    have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have h3 : (q.den : Rat) * (q.den : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by exact_mod_cast q.den_nz)
    rw [Rat.div_def] at h1
    conv => lhs; rw [h1]
    grind
  have toNat_cast : ∀ q : Rat, 0 ≤ q → ((q.num.toNat : Nat) : Rat) = (q.num : Rat) := by
    intro q hq
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [← this]; push_cast; rfl
  refine ⟨r.num.toNat * s.den, s.num.toNat * r.den, r.den * s.den, Nat.mul_pos r.den_pos s.den_pos, ?_, ?_⟩
  · push_cast; rw [toNat_cast r hr, ← num_den r]; grind
  · push_cast; rw [toNat_cast s hs, ← num_den s]; grind

end Moves.Limits.IntegralRules
