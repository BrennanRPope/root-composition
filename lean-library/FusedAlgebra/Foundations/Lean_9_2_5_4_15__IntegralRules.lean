/-
# The rules of the integral (9.2.5.4.15)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_15__integral-rules/

  Brennan (Dec 13, 2026): "Yes build those 5 steps". This is step 2 of 5 toward Gamma: areas add, scale, keep order,
  and split at any point.

  Add, scale and order are one line each: the left sum of f + g is the left sum of f plus that of g, so one fraction
  sits inside both brackets at every step. Splitting is the one with a picture. The left sums on [a, b] and [b, c]
  use different box widths, so they don't line up. But a, b and c are fractions, so the lengths b − a and c − b are
  whole numbers of 1/D for one D; cut each 1/D into N boxes and one grid of equal boxes has an edge exactly at b.
  Cutting every box of any even grid into smaller ones moves its sum by at most L·(length)·(width)
  (`boxSum_refine_close`), so every even grid is near the left sums (`leftSum_near_boxSum`), and on the shared grid
  the left part plus the right part is the whole. One argument for every b; no case split.

  Known math: all of it (linearity, monotonicity and additivity of the Riemann integral). Ours: the route on brackets
  of fractions in core Lean, and the shared grid that a fraction always has. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_14__Integral

namespace Moves.Limits.IntegralRules

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral CircleOp.E Moves.Limits.SeriesProduct Moves

/-! ## Add, scale, order -/

/-- The left sum of f + g is the left sum of f plus that of g. -/
theorem leftSum_add (f g : Rat → Rat) (a b : Rat) (n : Nat) :
    leftSum (fun x => f x + g x) a b n = leftSum f a b n + leftSum g a b n := by
  unfold leftSum; rw [← rsum_add]; apply rsum_congr; intro k _; grind

/-- The left sum of c · f is c times the left sum of f. -/
theorem leftSum_scale (c : Rat) (f : Rat → Rat) (a b : Rat) (n : Nat) :
    leftSum (fun x => c * f x) a b n = c * leftSum f a b n := by
  unfold leftSum; rw [← rsum_mul]; apply rsum_congr; intro k _; grind

/-- The left sum at step n lies inside the area's step-n bracket. -/
theorem area_holds_leftSum {f : Rat → Rat} {a b L : Rat} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    (n : Nat) : (areaUnder f a b L hab hL hf).Holds n (leftSum f a b n) := leftSum_holds hab hL hf (Nat.le_refl n)

/-- **The area does not depend on which slope bound is used.** Two slope bounds give brackets around the same left
    sums, so the same number. -/
theorem area_independent_of_slope_bound {f : Rat → Rat} {a b L L' : Rat} (hab : a ≤ b) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hf : SlopeBound f a b L) (hf' : SlopeBound f a b L') :
    areaUnder f a b L hab hL hf ≈ areaUnder f a b L' hab hL' hf' :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨leftSum f a b n, leftSum f a b n, area_holds_leftSum hab hL hf n, area_holds_leftSum hab hL' hf' n,
      by grind, by grind⟩

/-- **The fraction-curve setting of yield equal area of sum and sum of areas** (the move itself, for curves whose
    heights are numbers, is `NumberCurveRules.yield_equal_area_of_sum_and_sum_of_areas`) (Brennan's move review, Dec 14, 2026: "Merge them").

    Plain words: the area under f + g is the area under f plus the area under g.

    Formal: for f and g with slope bounds Lf and Lg on [a, b] and f + g with slope bound L,
    areaUnder (f + g) a b ≈ areaUnder f a b + areaUnder g a b.

    Familiar name: the integral is additive (linearity). Mathlib: `intervalIntegral.integral_add`.
    Example: x + x² from 0 to 1 has area 1/2 + 1/3. -/
theorem yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves {f g : Rat → Rat} {a b Lf Lg L : Rat} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hL : 0 ≤ L)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (hfg : SlopeBound (fun x => f x + g x) a b L) :
    areaUnder (fun x => f x + g x) a b L hab hL hfg ≈ add (areaUnder f a b Lf hab hLf hf) (areaUnder g a b Lg hab hLg hg) :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨leftSum f a b n + leftSum g a b n, leftSum f a b n + leftSum g a b n,
      leftSum_add f g a b n ▸ area_holds_leftSum hab hL hfg n,
      add_holds (area_holds_leftSum hab hLf hf n) (area_holds_leftSum hab hLg hg n), by grind, by grind⟩

/-- **The fraction-curve setting of yield equal area of scaled curve and scaled area** (the move itself, for curves
    whose heights are numbers, is `NumberCurveRules.yield_equal_area_of_scaled_curve_and_scaled_area`)
    (Brennan's move review, Dec 14, 2026: "Merge all three").

    Plain words: stretch a curve's height by c and its area stretches by c (and flips sign when c is negative).

    Formal: for f with slope bound L on [a, b] and c · f with slope bound L', areaUnder (c · f) a b ≈ c · areaUnder f a b.

    Familiar name: constants come out of the integral. Mathlib: `intervalIntegral.integral_const_mul`.
    Example: 3x from 0 to 1 has area 3 · 1/2. -/
theorem yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve {f : Rat → Rat} {a b L L' : Rat} (c : Rat) (hab : a ≤ b) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hf : SlopeBound f a b L) (hcf : SlopeBound (fun x => c * f x) a b L') :
    areaUnder (fun x => c * f x) a b L' hab hL' hcf ≈ scale c (areaUnder f a b L hab hL hf) :=
  yield_equal_by_close_points_at_every_step _ _ fun n _ _ =>
    ⟨c * leftSum f a b n, c * leftSum f a b n,
      leftSum_scale c f a b n ▸ area_holds_leftSum hab hL' hcf n,
      scale_holds c (area_holds_leftSum hab hL hf n), by grind, by grind⟩

/-- **The fraction-curve setting of yield area monotone in curve** (the move itself, for curves whose heights are
    numbers, is `NumberCurveRules.yield_area_monotone_in_curve`) (Brennan's move review, Dec 14, 2026).

    Plain words: a curve that is never above another has no more area under it.

    Formal: for f, g with slope bounds on [a, b] and f x ≤ g x for every x in [a, b], areaUnder f a b ≤ areaUnder g a b.

    Familiar name: the integral keeps order (monotonicity). Mathlib: `intervalIntegral.integral_mono_on`.
    Example: x² ≤ x on [0, 1], so 1/3 ≤ 1/2. -/
theorem yield_area_monotone_in_curve_of_fraction_curves {f g : Rat → Rat} {a b Lf Lg : Rat} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (hle : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    areaUnder f a b Lf hab hLf hf ≤ areaUnder g a b Lg hab hLg hg := by
  intro n
  have hs : leftSum f a b n ≤ leftSum g a b n := by
    unfold leftSum
    apply rsum_le
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab n hk
    have hw := boxWidth_nonneg hab n
    have := hle (boxPoint a b n k) h1 (by grind)
    exact yield_product_monotone_in_one_input .weak .second this hw |> fun h => by
      simp only [ProductInput.withFactor] at h; grind
  have e1 := errBar_nonneg hab hLf n
  have e2 := errBar_nonneg hab hLg n
  show leftSum f a b n - errBar a b Lf n ≤ leftSum g a b n + errBar a b Lg n
  grind


/-! ## Split at any point -/

/-- **K boxes of width w from a.** Plain words: add up width times height at each box's left edge, for K boxes of width w
    starting at a. Formal: Σ_{k < K} w · f (a + k w). The left sum at step n is the case K = 2ⁿ, w = (b − a)/2ⁿ. -/
def boxSum (f : Rat → Rat) (a w : Rat) (K : Nat) : Rat := rsum (fun k => w * f (a + (k : Rat) * w)) K

/-- The left sum is K = 2ⁿ boxes of width (b − a)/2ⁿ. -/
theorem leftSum_eq_boxSum (f : Rat → Rat) (a b : Rat) (n : Nat) :
    leftSum f a b n = boxSum f a (boxWidth a b n) (boxCount n) := rfl

/-- Summing m + J terms is the first m plus the next J. -/
theorem rsum_append (g : Nat → Rat) (m : Nat) : ∀ J, rsum g (m + J) = rsum g m + rsum (fun j => g (m + j)) J
  | 0 => by simp only [rsum, Nat.add_zero]; grind
  | J + 1 => by rw [show m + (J + 1) = m + J + 1 by constructive_linarith]; simp only [rsum]; rw [rsum_append g m J]; grind

/-- Summing K·J terms is summing K blocks of J. -/
theorem rsum_blocks (g : Nat → Rat) (J : Nat) : ∀ K, rsum g (K * J) = rsum (fun k => rsum (fun j => g (k * J + j)) J) K
  | 0 => by simp [rsum]
  | K + 1 => by
    rw [show (K + 1) * J = K * J + J by rw [Nat.succ_mul]]
    rw [rsum_append, rsum_blocks g J K]; simp only [rsum]

/-- The boxes after the first m start where the first m end. -/
theorem boxSum_append (f : Rat → Rat) (a w : Rat) (m J : Nat) :
    boxSum f a w (m + J) = boxSum f a w m + boxSum f (a + (m : Rat) * w) w J := by
  unfold boxSum; rw [rsum_append]; congr 1; apply rsum_congr; intro j _; push_cast; grind

/-- A slope bound on [a, c] holds on the left part [a, b]. -/
theorem slopeBound_left {f : Rat → Rat} {a b c L : Rat} (hf : SlopeBound f a c L) (hbc : b ≤ c) : SlopeBound f a b L :=
  fun x y hx hxy hy => hf x y hx hxy (by grind)

/-- A slope bound on [a, c] holds on the right part [b, c]. -/
theorem slopeBound_right {f : Rat → Rat} {a b c L : Rat} (hf : SlopeBound f a c L) (hab : a ≤ b) : SlopeBound f b c L :=
  fun x y hx hxy hy => hf x y (by grind) hxy hy

/-- A whole number J ≥ 1 times its inverse is 1. -/
theorem natCast_mul_inv_self {J : Nat} (hJ : 0 < J) : (J : Rat) * (J : Rat)⁻¹ = 1 :=
  yield_equal_one_from_product_with_inverse .second _ (by
    have : (1 : Rat) ≤ (J : Rat) := by have := Rat.natCast_le_natCast.mpr hJ; push_cast at this; exact this
    grind)

/-- **Cutting every box into J smaller ones moves the sum by at most L·K·w²** (K boxes of width w). -/
theorem boxSum_refine_close {f : Rat → Rat} {a w L : Rat} (hw : 0 ≤ w) (hL : 0 ≤ L) (K J : Nat) (hJ : 0 < J)
    (hf : SlopeBound f a (a + (K : Rat) * w) L) :
    boxSum f a (w / J) (K * J) - boxSum f a w K ≤ L * K * w * w ∧
    boxSum f a w K - boxSum f a (w / J) (K * J) ≤ L * K * w * w := by
  have hJ1 := natCast_mul_inv_self hJ
  have hdiv : w / (J : Rat) = w * (J : Rat)⁻¹ := Rat.div_def w J
  have hv : (0 : Rat) ≤ w / J := by
    rw [hdiv]; exact yield_product_keeps_sign_above_zero .weak hw
      (yield_inverse_keeps_sign_above_zero .weak (by have := Rat.natCast_le_natCast.mpr (Nat.zero_le J); simpa using this))
  have hJv : (J : Rat) * (w / J) = w := by rw [hdiv]; grind
  have hdiff : boxSum f a (w / J) (K * J) - boxSum f a w K =
      rsum (fun k => rsum (fun j => w / J * (f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w))) J) K := by
    unfold boxSum
    rw [rsum_blocks, ← rsum_sub]
    apply rsum_congr; intro k _
    have hc := rsum_const (w / J * f (a + (k : Rat) * w)) J
    have e1 : w * f (a + (k : Rat) * w) = rsum (fun _ => w / J * f (a + (k : Rat) * w)) J := by rw [hc]; grind
    rw [e1, ← rsum_sub]
    apply rsum_congr; intro j _
    have : (a + ((k * J + j : Nat) : Rat) * (w / J)) = a + (k : Rat) * w + (j : Rat) * (w / J) := by push_cast; grind
    rw [this]; grind
  have hterm : ∀ k, k < K → ∀ j, j < J →
      w / J * (f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w)) ≤ w / J * (L * w) ∧
      -(w / J * (L * w)) ≤ w / J * (f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w)) := by
    intro k hk j hj
    have hk0 : (0 : Rat) ≤ (k : Rat) := by have := Rat.natCast_le_natCast.mpr (Nat.zero_le k); simpa using this
    have hk1 : (k : Rat) + 1 ≤ (K : Rat) := by
      have := Rat.natCast_le_natCast.mpr (show k + 1 ≤ K by constructive_linarith); push_cast at this; exact this
    have hj0 : (0 : Rat) ≤ (j : Rat) := by have := Rat.natCast_le_natCast.mpr (Nat.zero_le j); simpa using this
    have hj1 : (j : Rat) ≤ (J : Rat) := by
      have := Rat.natCast_le_natCast.mpr (show j ≤ J by constructive_linarith); exact this
    have p1 := yield_product_keeps_sign_above_zero .weak hk0 hw
    have p2 := yield_product_keeps_sign_above_zero .weak hj0 hv
    have m1 := yield_product_monotone_in_one_input .weak .first hk1 hw
    have m2 := yield_product_monotone_in_one_input .weak .first hj1 hv
    simp only [ProductInput.withFactor] at m1 m2
    obtain ⟨s1, s2⟩ := hf (a + (k : Rat) * w) (a + (k : Rat) * w + (j : Rat) * (w / J)) (by grind) (by grind) (by grind)
    have b1 : L * ((j : Rat) * (w / J)) ≤ L * w := by
      have := yield_product_monotone_in_one_input .weak .second m2 hL; simp only [ProductInput.withFactor] at this; grind
    have q1 := yield_product_monotone_in_one_input .weak .second (show f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w) ≤ L * w by grind) hv
    have q2 := yield_product_monotone_in_one_input .weak .second (show -(L * w) ≤ f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w) by grind) hv
    simp only [ProductInput.withFactor] at q1 q2
    constructor <;> grind
  have inner : ∀ k, k < K →
      rsum (fun j => w / J * (f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w))) J ≤ L * w * w ∧
      -(L * w * w) ≤ rsum (fun j => w / J * (f (a + (k : Rat) * w + (j : Rat) * (w / J)) - f (a + (k : Rat) * w))) J := by
    intro k hk
    have u := rsum_le _ (fun _ => w / J * (L * w)) J (fun j hj => (hterm k hk j hj).1)
    have l := rsum_le (fun _ => -(w / J * (L * w))) _ J (fun j hj => (hterm k hk j hj).2)
    rw [rsum_const] at u l
    have e : (J : Rat) * (w / J * (L * w)) = L * w * w := by rw [show (J : Rat) * (w / J * (L * w)) = ((J : Rat) * (w / J)) * (L * w) by grind, hJv]; grind
    constructor <;> grind
  have u := rsum_le _ (fun _ => L * w * w) K (fun k hk => (inner k hk).1)
  have l := rsum_le (fun _ => -(L * w * w)) _ K (fun k hk => (inner k hk).2)
  rw [rsum_const] at u l
  rw [hdiff]
  constructor <;> grind

/-- There is always at least one box. -/
theorem boxCount_pos : ∀ n, 0 < boxCount n
  | 0 => by decide
  | n + 1 => by have := boxCount_pos n; simp only [boxCount]; constructive_linarith

/-- An interval of length 0 has boxes of width 0. -/
theorem boxWidth_self (a : Rat) : ∀ n, boxWidth a a n = 0
  | 0 => by simp only [boxWidth]; grind
  | n + 1 => by simp only [boxWidth]; rw [boxWidth_self a n]; decide +kernel

/-- **A sum on any even grid is near the left sums**: K boxes of width w filling [a, b] sum to within
    L·(b − a)·(boxWidth n + w) of the left sum over 2ⁿ boxes. -/
theorem leftSum_near_boxSum {f : Rat → Rat} {a b L : Rat} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    {w : Rat} (hw : 0 ≤ w) (K : Nat) (hK : (K : Rat) * w = b - a) (n : Nat) :
    leftSum f a b n - boxSum f a w K ≤ L * (b - a) * (boxWidth a b n + w) ∧
    boxSum f a w K - leftSum f a b n ≤ L * (b - a) * (boxWidth a b n + w) := by
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · -- no boxes: the interval is a single point
    subst h0
    have hba : b = a := by simp at hK; grind
    subst hba
    have hz : leftSum f b b n = 0 := by
      unfold leftSum
      rw [show rsum (fun k => boxWidth b b n * f (boxPoint b b n k)) (boxCount n) = rsum (fun _ => (0 : Rat)) (boxCount n) from
        rsum_congr _ (fun k _ => by rw [boxWidth_self]; grind), rsum_const]; grind
    have hz2 : boxSum f b w 0 = 0 := rfl
    rw [hz, hz2]; grind
  · have hc := boxWidth_mul_count a b n
    have hcp := boxCount_pos n
    have hbw := boxWidth_nonneg hab n
    have r1 := boxSum_refine_close (f := f) (a := a) hbw hL (boxCount n) K hpos
      (by rw [show (boxCount n : Rat) * boxWidth a b n = b - a by grind]; grind)
    have r2 := boxSum_refine_close (f := f) (a := a) hw hL K (boxCount n) hcp
      (by rw [hK]; grind)
    have hK1 := natCast_mul_inv_self hpos
    have hc1 := natCast_mul_inv_self hcp
    have heq : boxSum f a (boxWidth a b n / K) (boxCount n * K) = boxSum f a (w / boxCount n) (K * boxCount n) := by
      rw [Nat.mul_comm]
      have : boxWidth a b n / (K : Rat) = w / (boxCount n : Rat) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [this]
    rw [← leftSum_eq_boxSum] at r1
    rw [heq] at r1
    have e1 : L * (boxCount n : Rat) * boxWidth a b n * boxWidth a b n = L * (b - a) * boxWidth a b n := by
      rw [← hc]; grind
    have e2 : L * (K : Rat) * w * w = L * (b - a) * w := by rw [← hK]; grind
    constructor <;> grind

/-- A shorter interval from the same start has narrower boxes. -/
theorem boxWidth_le_of_shorter {a b c : Rat} (hbc : b ≤ c) : ∀ n, boxWidth a b n ≤ boxWidth a c n
  | 0 => by simp only [boxWidth]; grind
  | n + 1 => by have := boxWidth_le_of_shorter (a := a) hbc n; simp only [boxWidth]; grind

/-- Two lengths that are fractions fit one grid: both are whole numbers of boxes of width 1/D. -/
theorem exists_common_grid (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ u v D : Nat, 0 < D ∧ r * (D : Rat) = (u : Rat) ∧ s * (D : Rat) = (v : Rat) := by
  have num_den : ∀ q : Rat, q * (q.den : Rat) = (q.num : Rat) := by
    intro q
    have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have h3 : (q.den : Rat) * (q.den : Rat)⁻¹ = 1 := natCast_mul_inv_self q.den_pos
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

/-- **The fraction-curve setting of yield equal area and sum of areas split at point** (the move itself, for curves
    whose heights are numbers, is `NumberCurveRules.yield_equal_area_and_sum_of_areas_split_at_point`)
    (Brennan's move review, Dec 14, 2026).

    Plain words: the area from a to c is the area from a to b plus the area from b to c, for any b in between.
    Picture: a and b and c are fractions, so one grid of equal boxes has a box edge exactly at b; on that grid the
    boxes on the left of b and the ones on the right add up to all of them, and every even grid is near the left sums.

    Formal: for a ≤ b ≤ c and f with slope bound L on [a, c],
    areaUnder f a c ≈ areaUnder f a b + areaUnder f b c.

    Familiar name: the integral is additive over adjacent intervals. Mathlib:
    `intervalIntegral.integral_add_adjacent_intervals`.
    Example: the area under x from 0 to 1 is the area from 0 to 1/3 plus the area from 1/3 to 1. -/
theorem yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve {f : Rat → Rat} {a b c L : Rat} (hab : a ≤ b) (hbc : b ≤ c) (hL : 0 ≤ L)
    (hf : SlopeBound f a c L) :
    areaUnder f a c L (Rat.le_trans hab hbc) hL hf ≈
      add (areaUnder f a b L hab hL (slopeBound_left hf hbc)) (areaUnder f b c L hbc hL (slopeBound_right hf hab)) := by
  have hac : a ≤ c := Rat.le_trans hab hbc
  obtain ⟨u, v, D, hD, hu, hv⟩ := exists_common_grid (b - a) (c - b) (by grind) (by grind)
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hE : (0 : Rat) ≤ L * (c - a) := yield_product_keeps_sign_above_zero .weak hL (by grind)
  -- step of the left sums
  obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => L * (c - a) * boxWidth a c j)
    (fun j => by simp only [boxWidth]; grind) (ε / 4) (by grind)
  -- the common grid: N boxes per 1/D, each of width w
  obtain ⟨j0, hj0⟩ := halving_to_zero (fun j => L * (c - a) * boxWidth 0 (1 / (D : Rat)) j)
    (fun j => by simp only [boxWidth]; grind) (ε / 4) (by grind)
  have hD1 := natCast_mul_inv_self hD
  have hDpos : (0 : Rat) ≤ 1 / (D : Rat) := by
    rw [Rat.div_def]; exact yield_product_keeps_sign_above_zero .weak (by decide +kernel)
      (yield_inverse_keeps_sign_above_zero .weak (by have := Rat.natCast_le_natCast.mpr (Nat.zero_le D); simpa using this))
  have hwN := boxWidth_mul_count 0 (1 / (D : Rat)) j0
  have hw := boxWidth_nonneg hDpos j0
  have hinvD : 1 / (D : Rat) = (D : Rat)⁻¹ := by rw [Rat.div_def]; grind
  -- K boxes of width w cover length K/(D) · ... : u·N boxes fill [a, b], v·N fill [b, c]
  have hab_w : ((u * boxCount j0 : Nat) : Rat) * boxWidth 0 (1 / (D : Rat)) j0 = b - a := by
    push_cast
    rw [show (u : Rat) * (boxCount j0 : Rat) * boxWidth 0 (1 / (D : Rat)) j0 =
      (u : Rat) * (boxWidth 0 (1 / (D : Rat)) j0 * (boxCount j0 : Rat)) by grind, hwN, ← hu, hinvD]; grind
  have hbc_w : ((v * boxCount j0 : Nat) : Rat) * boxWidth 0 (1 / (D : Rat)) j0 = c - b := by
    push_cast
    rw [show (v : Rat) * (boxCount j0 : Rat) * boxWidth 0 (1 / (D : Rat)) j0 =
      (v : Rat) * (boxWidth 0 (1 / (D : Rat)) j0 * (boxCount j0 : Rat)) by grind, hwN, ← hv, hinvD]; grind
  have hac_w : ((u * boxCount j0 + v * boxCount j0 : Nat) : Rat) * boxWidth 0 (1 / (D : Rat)) j0 = c - a := by
    rw [Rat.natCast_add, Rat.add_mul, hab_w, hbc_w]; grind
  have hsplit : boxSum f a (boxWidth 0 (1 / (D : Rat)) j0) (u * boxCount j0 + v * boxCount j0) =
      boxSum f a (boxWidth 0 (1 / (D : Rat)) j0) (u * boxCount j0) +
      boxSum f b (boxWidth 0 (1 / (D : Rat)) j0) (v * boxCount j0) := by
    rw [boxSum_append, hab_w, show a + (b - a) = b by grind]
  have nac := leftSum_near_boxSum hac hL hf hw _ hac_w (n + m0)
  have nab := leftSum_near_boxSum hab hL (slopeBound_left hf hbc) hw _ hab_w (n + m0)
  have nbc := leftSum_near_boxSum hbc hL (slopeBound_right hf hab) hw _ hbc_w (n + m0)
  refine ⟨leftSum f a c (n + m0), leftSum f a b (n + m0) + leftSum f b c (n + m0),
    leftSum_holds hac hL hf (by constructive_linarith),
    add_holds (leftSum_holds hab hL _ (by constructive_linarith)) (leftSum_holds hbc hL _ (by constructive_linarith)), ?_⟩
  -- every error is at most L·(c − a)·(width at step n + m0 + w)
  have wab := boxWidth_le_of_shorter (a := a) hbc (n + m0)
  have wbc : boxWidth b c (n + m0) ≤ boxWidth a c (n + m0) := by
    have h1 := boxWidth_mul_count b c (n + m0); have h2 := boxWidth_mul_count a c (n + m0)
    have hcp : (0 : Rat) < (boxCount (n + m0) : Rat) := by
      have := Rat.natCast_le_natCast.mpr (boxCount_pos (n + m0)); push_cast at this; grind
    apply Rat.not_lt.mp; intro hlt
    have := yield_product_monotone_in_one_input .strict .first hlt hcp
    simp only [ProductInput.withFactor] at this; grind
  have X0 : (0 : Rat) ≤ boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0 := by
    have := boxWidth_nonneg hac (n + m0); grind
  have hLab : (0 : Rat) ≤ L * (b - a) := yield_product_keeps_sign_above_zero .weak hL (by grind)
  have hLbc : (0 : Rat) ≤ L * (c - b) := yield_product_keeps_sign_above_zero .weak hL (by grind)
  have mab := yield_product_monotone_in_one_input .weak .second
    (show boxWidth a b (n + m0) + boxWidth 0 (1 / (D : Rat)) j0 ≤ boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0 by grind) hLab
  have mbc := yield_product_monotone_in_one_input .weak .second
    (show boxWidth b c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0 ≤ boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0 by grind) hLbc
  simp only [ProductInput.withFactor] at mab mbc
  have anti := boxWidth_anti hac (show m0 ≤ n + m0 by constructive_linarith)
  have ma := yield_product_monotone_in_one_input .weak .second anti hE
  simp only [ProductInput.withFactor] at ma hm0 hj0
  have sum3 : L * (b - a) * (boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0) +
      L * (c - b) * (boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0) =
      L * (c - a) * boxWidth a c (n + m0) + L * (c - a) * boxWidth 0 (1 / (D : Rat)) j0 := by grind
  have sum1 : L * (c - a) * (boxWidth a c (n + m0) + boxWidth 0 (1 / (D : Rat)) j0) =
      L * (c - a) * boxWidth a c (n + m0) + L * (c - a) * boxWidth 0 (1 / (D : Rat)) j0 := by grind
  rw [hsplit] at nac
  constructor <;> grind

end Moves.Limits.IntegralRules
