/-
# The integral: area under a curve (9.2.5.4.14)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_14__integral/

  Brennan (Dec 13, 2026, call): "In my own words, I want to work on putting integrals and gamma in the root
  composition language." Typed the same day: "Yes build those 5 steps". This is step 1 of 5: the integral itself.

  The picture: cut [a, b] into 1, 2, 4, 8, ... equal boxes and add up box width times the curve's height at each
  box's left edge (the left sum). If the curve's slope is at most L, the curve can't drift more than L times a box
  width inside a box, so the true area sits within L·(b − a)·w/2 of the left sum, w the box width. Halving the
  boxes halves that error bar, so the brackets close in on one number: the area (`areaUnder`).

  To get an exact value, use a curve F that climbs like f (the move `yield_area_equal_by_antiderivative_of_fraction_curve`): over
  every box, F's rise is the box's left-sum term up to a square of the width, and the rises add up to F b − F a.
  First checks: the area under x from 0 to 1 is 1/2 and under x² is 1/3.

  Known math: all of it (Riemann sums, Newton and Leibniz). Ours: the route, an area built as a number by brackets
  of fractions in core Lean with no real-number type, and slope bounds in place of continuity. Mathlib has
  `intervalIntegral` and `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the reals. The discrete form by the
  operation is `ftc` on page 7.2.1. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits.Integral

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct Moves

/-- **Slope bound.** Plain words: between any two points of [a, b], f changes by at most L times the distance.
    Formal: for a ≤ x ≤ y ≤ b, |f y − f x| ≤ L (y − x) (Lipschitz with constant L). -/
def SlopeBound (f : Rat → Rat) (a b L : Rat) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ L * (y - x) ∧ f x - f y ≤ L * (y - x)

/-- **Box width at step n.** Plain words: [a, b] cut into 2ⁿ equal boxes; each is this wide.
    Formal: (b − a)/2ⁿ, by halving. -/
def boxWidth (a b : Rat) : Nat → Rat
  | 0 => b - a
  | n + 1 => boxWidth a b n / 2

/-- **Number of boxes at step n.** Plain words: 1, 2, 4, 8, ... Formal: 2ⁿ. -/
def boxCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * boxCount n

theorem boxWidth_mul_count (a b : Rat) : ∀ n, boxWidth a b n * (boxCount n : Rat) = b - a
  | 0 => by simp [boxWidth, boxCount]
  | n + 1 => by
    have ih := boxWidth_mul_count a b n
    simp only [boxWidth, boxCount]; push_cast; grind

theorem boxWidth_nonneg {a b : Rat} (hab : a ≤ b) : ∀ n, 0 ≤ boxWidth a b n
  | 0 => by simp [boxWidth]; grind
  | n + 1 => by have := boxWidth_nonneg hab n; simp only [boxWidth]; grind

theorem boxWidth_anti {a b : Rat} (hab : a ≤ b) {n m : Nat} (h : n ≤ m) : boxWidth a b m ≤ boxWidth a b n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Rat.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · have := ih (by constructive_linarith); have := boxWidth_nonneg hab m; simp only [boxWidth]; grind
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Rat.le_refl

/-- **Left edge of box k at step n.** Plain words: start at a and step k box widths. Formal: a + k (b − a)/2ⁿ. -/
def boxPoint (a b : Rat) (n k : Nat) : Rat := a + (k : Rat) * boxWidth a b n

/-- **Left sum at step n.** Plain words: add up width times height at each box's left edge.
    Formal: Σ_{k < 2ⁿ} w · f (a + k w), w = (b − a)/2ⁿ (a Riemann sum). -/
def leftSum (f : Rat → Rat) (a b : Rat) (n : Nat) : Rat :=
  rsum (fun k => boxWidth a b n * f (boxPoint a b n k)) (boxCount n)

/-- Summing 2M terms is summing M neighbouring pairs. -/
theorem rsum_pairs (g : Nat → Rat) : ∀ M, rsum g (2 * M) = rsum (fun k => g (2 * k) + g (2 * k + 1)) M
  | 0 => by simp [rsum]
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_pairs g M]; grind

/-- Adding the same c, m times, gives m · c. -/
theorem rsum_const (c : Rat) : ∀ m, rsum (fun _ => c) m = (m : Rat) * c
  | 0 => by simp [rsum]
  | m + 1 => by simp only [rsum]; rw [rsum_const c m]; push_cast; grind

/-- **Telescope**: the steps of g add up to g's whole rise. Formal: Σ_{k < m} (g (k+1) − g k) = g m − g 0. The same
    fact as `ftc_add` on page 7.2.1 and `stepSum_telescope` on page 9.2.5.1, stated for `rsum` on fractions. -/
theorem rsum_telescope (g : Nat → Rat) : ∀ m, rsum (fun k => g (k + 1) - g k) m = g m - g 0
  | 0 => by simp only [rsum]; grind
  | m + 1 => by simp only [rsum]; rw [rsum_telescope g m]; grind

/-- Inside the interval: the k-th box, k < count, runs from boxPoint k to boxPoint k + width, inside [a, b]. -/
theorem box_inside {a b : Rat} (hab : a ≤ b) (n : Nat) {k : Nat} (hk : k < boxCount n) :
    a ≤ boxPoint a b n k ∧ boxPoint a b n k + boxWidth a b n ≤ b := by
  have hw := boxWidth_nonneg hab n
  have hc := boxWidth_mul_count a b n
  have hk1 : ((k : Rat) + 1) ≤ (boxCount n : Rat) := by
    have : k + 1 ≤ boxCount n := hk
    have := Rat.natCast_le_natCast.mpr this; push_cast at this; exact this
  have hk0 : (0 : Rat) ≤ (k : Rat) := by have := Rat.natCast_le_natCast.mpr (Nat.zero_le k); simpa using this
  have m1 := yield_product_monotone_in_one_input .weak .first hk1 hw
  have m2 := yield_product_keeps_sign_above_zero .weak hk0 hw
  simp only [ProductInput.withFactor] at m1
  unfold boxPoint
  constructor <;> grind


/-- The left sum at twice as many boxes: each box splits into its two halves. -/
theorem leftSum_succ (f : Rat → Rat) (a b : Rat) (n : Nat) :
    leftSum f a b (n + 1) = rsum (fun k => boxWidth a b n / 2 * f (boxPoint a b n k) +
      boxWidth a b n / 2 * f (boxPoint a b n k + boxWidth a b n / 2)) (boxCount n) := by
  unfold leftSum
  simp only [boxCount]
  rw [rsum_pairs]
  apply rsum_congr
  intro k _
  simp only [boxPoint, boxWidth]
  push_cast
  grind

/-- **Halving the boxes moves the left sum by at most L·(b − a)·w/4**, w the old box width. -/
theorem leftSum_succ_close {f : Rat → Rat} {a b L : Rat} (hab : a ≤ b) (hf : SlopeBound f a b L)
    (n : Nat) :
    leftSum f a b (n + 1) - leftSum f a b n ≤ L * (b - a) * boxWidth a b n / 4 ∧
    leftSum f a b n - leftSum f a b (n + 1) ≤ L * (b - a) * boxWidth a b n / 4 := by
  have hw := boxWidth_nonneg hab n
  have hc := boxWidth_mul_count a b n
  have hd : leftSum f a b (n + 1) - leftSum f a b n =
      rsum (fun k => (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k))) (boxCount n) := by
    rw [leftSum_succ]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; grind
  have hterm : ∀ k, k < boxCount n →
      (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k)) ≤ L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2) ∧
      -(L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) ≤ (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab n hk
    have hw2 : (0 : Rat) ≤ (boxWidth a b n) / 2 := by grind
    obtain ⟨s1, s2⟩ := hf (boxPoint a b n k) (boxPoint a b n k + (boxWidth a b n) / 2) h1 (by grind) (by grind)
    have m1 := yield_product_monotone_in_one_input .weak .second s1 hw2
    have m2 := yield_product_monotone_in_one_input .weak .second s2 hw2
    simp only [ProductInput.withFactor] at m1 m2
    constructor <;> grind
  have u := rsum_le _ (fun _ => L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) (boxCount n) (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2))) _ (boxCount n) (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount n : Rat) * (L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) = L * (b - a) * (boxWidth a b n) / 4 := by
    rw [← hc]; grind
  constructor <;> grind

/-- **Error bar at step n.** Plain words: how far the true area can be from the left sum, since the curve drifts at
    most L times a box width inside a box. Formal: L (b − a) w/2, w the box width. -/
def errBar (a b L : Rat) (n : Nat) : Rat := L * (b - a) * boxWidth a b n / 2

/-- The error bar is never negative. -/
theorem errBar_nonneg {a b L : Rat} (hab : a ≤ b) (hL : 0 ≤ L) (n : Nat) : 0 ≤ errBar a b L n := by
  have := boxWidth_nonneg hab n
  have h1 := yield_product_keeps_sign_above_zero .weak hL (show (0 : Rat) ≤ b - a by grind)
  have h2 := yield_product_keeps_sign_above_zero .weak h1 this
  unfold errBar; grind

/-- **The area under f from a to b.** Plain words: the number the left sums close in on, as the boxes halve.
    Formal: for f with slope bound L on [a, b], the bracket whose step-n ends are the left sum over 2ⁿ boxes minus
    and plus L (b − a) w/2; it is ∫_a^b f (the Riemann integral). -/
def areaUnder (f : Rat → Rat) (a b L : Rat) (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L) : Bracket Rat where
  lo n := leftSum f a b n - errBar a b L n
  hi n := leftSum f a b n + errBar a b L n
  lo_le_hi n := by have := errBar_nonneg hab hL n; grind
  lo_up n := by
    have := (leftSum_succ_close hab hf n).2
    simp only [errBar, boxWidth]; grind
  hi_down n := by
    have := (leftSum_succ_close hab hf n).1
    simp only [errBar, boxWidth]; grind
  narrows ε hε := by
    have hhalf : ∀ j, L * (b - a) * boxWidth a b (j + 1) * 2 ≤ L * (b - a) * boxWidth a b j := by
      intro j; simp only [boxWidth]; grind
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => L * (b - a) * boxWidth a b j) hhalf ε hε
    exact ⟨n, by simp only [errBar]; grind⟩

/-- Every later left sum sits inside the area's step-n bracket. -/
theorem leftSum_holds {f : Rat → Rat} {a b L : Rat} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    {n m : Nat} (h : n ≤ m) : (areaUnder f a b L hab hL hf).Holds n (leftSum f a b m) := by
  have h1 := (areaUnder f a b L hab hL hf).lo_mono h
  have h2 := (areaUnder f a b L hab hL hf).hi_anti h
  have := errBar_nonneg hab hL m
  simp only [areaUnder] at h1 h2 ⊢
  constructor <;> grind


/-- **The fraction-curve setting of yield area equal by antiderivative** (one antiderivative F for one fraction curve;
    the move itself, for curves whose heights are numbers, is `NumberCurves.yield_area_equal_by_antiderivative`)
    (Brennan's move review, Dec 14, 2026: "Merge them").

    Plain words: if F climbs like f, so that over any short stretch F's rise is f's height times the length up to
    a square of the length, then the area under f from a to b is F's whole rise, F(b) − F(a).

    Formal: for f with slope bound L on [a, b] and F with |F y − F x − f x · (y − x)| ≤ M (y − x)² for
    a ≤ x ≤ y ≤ b, returns areaUnder f a b ≈ F b − F a.

    Familiar name: the fundamental theorem of calculus (second part, Newton and Leibniz); the discrete form by the
    operation is `ftc` on page 7.2.1. Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

    Example: `area_under_x_from_zero_to_one` (F = x²/2). -/
theorem yield_area_equal_by_antiderivative_of_fraction_curve {f : Rat → Rat} {a b L : Rat} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : SlopeBound f a b L) (F : Rat → Rat) {M : Rat} (hM : 0 ≤ M)
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x)) :
    areaUnder f a b L hab hL hf ≈ ofRat (F b - F a) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hhalf : ∀ j, M * (b - a) * boxWidth a b (j + 1) * 2 ≤ M * (b - a) * boxWidth a b j := by
    intro j; simp only [boxWidth]; grind
  obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => M * (b - a) * boxWidth a b j) hhalf ε hε
  refine ⟨leftSum f a b (n + m0), F b - F a, leftSum_holds hab hL hf (by constructive_linarith), ofRat_holds _ _, ?_⟩
  -- the gap between the left sum and F's rise, box by box
  have hw := boxWidth_nonneg hab (n + m0)
  have hc := boxWidth_mul_count a b (n + m0)
  have hwm := boxWidth_anti hab (show m0 ≤ n + m0 by constructive_linarith)
  have hrise : F b - F a = rsum (fun k => F (boxPoint a b (n + m0) (k + 1)) - F (boxPoint a b (n + m0) k))
      (boxCount (n + m0)) := by
    rw [rsum_telescope (fun k => F (boxPoint a b (n + m0) k))]
    simp only [boxPoint]; push_cast; grind
  have hgap : F b - F a - leftSum f a b (n + m0) = rsum (fun k => F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) -
      F (boxPoint a b (n + m0) k) - f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0)) (boxCount (n + m0)) := by
    rw [hrise]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; simp only [boxPoint]; push_cast; grind
  have hterm : ∀ k, k < boxCount (n + m0) →
      F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) - F (boxPoint a b (n + m0) k) -
        f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0) ≤ M * boxWidth a b (n + m0) * boxWidth a b (n + m0) ∧
      -(M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) ≤ F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) -
        F (boxPoint a b (n + m0) k) - f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0) := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab (n + m0) hk
    have := hF (boxPoint a b (n + m0) k) (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) h1 (by grind) h2
    simp only [show ∀ u v : Rat, u + v - u = v from fun u v => by grind] at this
    exact this
  have u := rsum_le _ (fun _ => M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) _ (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(M * boxWidth a b (n + m0) * boxWidth a b (n + m0))) _ _ (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount (n + m0) : Rat) * (M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) =
      M * (b - a) * boxWidth a b (n + m0) := by rw [← hc]; grind
  have hMba := yield_product_keeps_sign_above_zero .weak hM (show (0 : Rat) ≤ b - a by grind)
  have hmono := yield_product_monotone_in_one_input .weak .second hwm hMba
  simp only [ProductInput.withFactor] at hmono
  constructor <;> grind

/-! ## First checks -/

/-- x has slope at most 1 on [0, 1]. -/
theorem slope_x_zero_one : SlopeBound (fun x => x) 0 1 1 := by
  intro x y _ _ _; constructor <;> grind

/-- **The area under x from 0 to 1 is 1/2.** -/
theorem area_under_x_from_zero_to_one :
    areaUnder (fun x => x) 0 1 1 (by decide +kernel) (by decide +kernel) slope_x_zero_one ≈ ofRat (1 / 2 : Rat) := by
  have h := yield_area_equal_by_antiderivative_of_fraction_curve (by decide +kernel) (by decide +kernel) slope_x_zero_one (fun x => x * x / 2)
    (M := 1 / 2) (by decide +kernel) (by
      intro x y _ hxy _
      have hs := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ y - x by grind)
        (show (0 : Rat) ≤ y - x by grind)
      constructor <;> grind)
  exact equal_trans h (by
    have : (fun x : Rat => x * x / 2) 1 - (fun x : Rat => x * x / 2) 0 = 1 / 2 := by decide +kernel
    rw [this]; exact equal_refl _)

/-- x² has slope at most 2 on [0, 1]. -/
theorem slope_sq_zero_one : SlopeBound (fun x => x * x) 0 1 2 := by
  intro x y hx hxy hy
  have hd : (0 : Rat) ≤ y - x := by grind
  have hs : x + y ≤ 2 := by grind
  have m := yield_product_monotone_in_one_input .weak .second hs hd
  have p := yield_product_keeps_sign_above_zero .weak hd (show (0 : Rat) ≤ x + y by grind)
  simp only [ProductInput.withFactor] at m
  constructor <;> grind

/-- **The area under x² from 0 to 1 is 1/3.** -/
theorem area_under_sq_from_zero_to_one :
    areaUnder (fun x => x * x) 0 1 2 (by decide +kernel) (by decide +kernel) slope_sq_zero_one ≈ ofRat (1 / 3 : Rat) := by
  have h := yield_area_equal_by_antiderivative_of_fraction_curve (by decide +kernel) (by decide +kernel) slope_sq_zero_one (fun x => x * x * x / 3)
    (M := 1) (by decide +kernel) (by
      intro x y hx hxy hy
      have hd : (0 : Rat) ≤ y - x := by grind
      have hsq := yield_product_keeps_sign_above_zero .weak hd hd
      have hr : y + 2 * x ≤ 3 := by grind
      have m := yield_product_monotone_in_one_input .weak .second hr hsq
      have p := yield_product_keeps_sign_above_zero .weak hsq (show (0 : Rat) ≤ y + 2 * x by grind)
      simp only [ProductInput.withFactor] at m
      have e : y * y * y / 3 - x * x * x / 3 - x * x * (y - x) = (y - x) * (y - x) * (y + 2 * x) / 3 := by grind
      constructor <;> grind)
  exact equal_trans h (by
    have : (fun x : Rat => x * x * x / 3) 1 - (fun x : Rat => x * x * x / 3) 0 = 1 / 3 := by decide +kernel
    rw [this]; exact equal_refl _)

end Moves.Limits.Integral
