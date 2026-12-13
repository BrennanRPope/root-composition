/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__Curves: hull, push and bisect, from the spline and alternatives surveys
  (tree 9.2.5.1)
  ===========================================================================================================

  Brennan, Dec 10, 2026: "Both" (build the showcase's three missing moves, then hull, push and bisect). These three
  were the likeliest picks of the surveys on page 9.2.5.1 (rounds 4 and 5).

  * **yield_bound_by_hull** (query; was hull; Three.js `Curve`, Bézier control points): a weighted average with weights at least zero stays
    between its lowest and highest value, so a Bézier curve never leaves the band of its control points. This is the
    "curve never goes below a certain length" picture: put the floor under the control points and the whole curve
    clears it. De Casteljau's construction is repeated `lerp`, and `lerp t a b = a + t(b − a)` is an affine map
    y = mx + b in a with slope 1 − t.
  * **push** (camera; Manim's ApplyComplexFunction): push a closed loop through z ↦ zᵐ and its turn count is
    multiplied by m. In the finite form of `morph` (page 9.2.5.1) angles are whole numbers on a circle of p, the loop
    is n points, and pushing multiplies each angle by m. The climb reads the same way: `wpow_lift` says climbing m
    times raises the stretch to the m-th power, which multiplies its angle by m.
  * **yield_crossing** (query; was bisect; D3's bisector): a sampled curve that starts at or below zero and ends above it crosses zero
    between two neighbouring samples, and halving finds the crossing.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Curves

open CircleOp Lean.Grind Moves.Animate

/-! ### hull: a weighted average stays in the band of its values -/

/-- Weighted sum Σ wᵢvᵢ of a list of (weight, value) pairs. -/
def wsum : List (Rat × Rat) → Rat
  | [] => 0
  | q :: l => q.1 * q.2 + wsum l

/-- Total weight Σ wᵢ. -/
def wtot : List (Rat × Rat) → Rat
  | [] => 0
  | q :: l => q.1 + wtot l

/-- **yield_bound_by_hull** (ceiling): weights at least zero and values at most M give Σ wᵢvᵢ ≤ M Σ wᵢ.
Mathlib: `Finset.sum_le_sum`, `Finset.mul_sum`. -/
theorem yield_bound_by_hull (M : Rat) : ∀ l : List (Rat × Rat), (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 ≤ M) → wsum l ≤ M * wtot l
  | [], _ => by simp [wsum, wtot]
  | q :: l, h => by
    have hq := h q (by simp)
    have ih := yield_bound_by_hull M l (fun r hr => h r (by simp [hr]))
    have : q.1 * q.2 ≤ q.1 * M := yield_product_monotone_in_one_input .weak .second hq.2 hq.1
    simp only [wsum, wtot]; grind

/-- Old name of `yield_bound_by_hull`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem hull_above (M : Rat) : ∀ l : List (Rat × Rat), (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 ≤ M) → wsum l ≤ M * wtot l := by
  intros; apply yield_bound_by_hull <;> assumption

/-- **yield_bound_by_hull_below** (floor): weights at least zero and values at least M give M Σ wᵢ ≤ Σ wᵢvᵢ. -/
theorem yield_bound_by_hull_below (M : Rat) : ∀ l : List (Rat × Rat), (∀ q ∈ l, 0 ≤ q.1 ∧ M ≤ q.2) → M * wtot l ≤ wsum l
  | [], _ => by simp [wsum, wtot]
  | q :: l, h => by
    have hq := h q (by simp)
    have ih := yield_bound_by_hull_below M l (fun r hr => h r (by simp [hr]))
    have : q.1 * M ≤ q.1 * q.2 := yield_product_monotone_in_one_input .weak .second hq.2 hq.1
    simp only [wsum, wtot]; grind

/-- Old name of `yield_bound_by_hull_below`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem hull_below (M : Rat) : ∀ l : List (Rat × Rat), (∀ q ∈ l, 0 ≤ q.1 ∧ M ≤ q.2) → M * wtot l ≤ wsum l := by
  intros; apply yield_bound_by_hull_below <;> assumption

/-- One step of de Casteljau: the point a fraction t of the way from a to b, y = mx + b with slope 1 − t in a. -/
def lerp (t a b : Rat) : Rat := a + t * (b - a)

/-- The quadratic Bézier curve with control values P₀, P₁, P₂. -/
def bez2 (P₀ P₁ P₂ t : Rat) : Rat := (1 - t) * (1 - t) * P₀ + 2 * t * (1 - t) * P₁ + t * t * P₂

/-- De Casteljau: the Bézier curve is a lerp of two lerps. -/
theorem bez2_lerp (P₀ P₁ P₂ t : Rat) : bez2 P₀ P₁ P₂ t = lerp t (lerp t P₀ P₁) (lerp t P₁ P₂) := by
  unfold bez2 lerp; grind

theorem bez2_wsum (P₀ P₁ P₂ t : Rat) :
    bez2 P₀ P₁ P₂ t = wsum [((1 - t) * (1 - t), P₀), (2 * t * (1 - t), P₁), (t * t, P₂)] ∧
    wtot [((1 - t) * (1 - t), P₀), (2 * t * (1 - t), P₁), (t * t, P₂)] = 1 := by
  simp only [bez2, wsum, wtot]; constructor <;> grind

theorem bez2_weights {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (1 - t) * (1 - t) ∧ 0 ≤ 2 * t * (1 - t) ∧ 0 ≤ t * t :=
  ⟨yield_product_keeps_sign_above_zero .weak (by grind) (by grind), yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (by grind) h0) (by grind),
   yield_product_keeps_sign_above_zero .weak h0 h0⟩

/-- **yield_bound_by_hull_bezier_below**: on a Bézier curve (floor): if the three control values clear a floor M, so does the whole curve on
    0 ≤ t ≤ 1. -/
theorem yield_bound_by_hull_bezier_below {M P₀ P₁ P₂ t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hP₀ : M ≤ P₀) (hP₁ : M ≤ P₁) (hP₂ : M ≤ P₂) : M ≤ bez2 P₀ P₁ P₂ t := by
  obtain ⟨e, w⟩ := bez2_wsum P₀ P₁ P₂ t
  obtain ⟨w₀, w₁, w₂⟩ := bez2_weights h0 h1
  have := yield_bound_by_hull_below M [((1 - t) * (1 - t), P₀), (2 * t * (1 - t), P₁), (t * t, P₂)] (by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
  rw [w] at this; rw [e]; grind

/-- Old name of `yield_bound_by_hull_bezier_below`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem hull_bezier_below {M P₀ P₁ P₂ t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hP₀ : M ≤ P₀) (hP₁ : M ≤ P₁) (hP₂ : M ≤ P₂) : M ≤ bez2 P₀ P₁ P₂ t := by
  intros; apply yield_bound_by_hull_bezier_below <;> assumption

/-- **yield_bound_by_hull_bezier**: on a Bézier curve (ceiling). -/
theorem yield_bound_by_hull_bezier {M P₀ P₁ P₂ t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hP₀ : P₀ ≤ M) (hP₁ : P₁ ≤ M) (hP₂ : P₂ ≤ M) : bez2 P₀ P₁ P₂ t ≤ M := by
  obtain ⟨e, w⟩ := bez2_wsum P₀ P₁ P₂ t
  obtain ⟨w₀, w₁, w₂⟩ := bez2_weights h0 h1
  have := yield_bound_by_hull M [((1 - t) * (1 - t), P₀), (2 * t * (1 - t), P₁), (t * t, P₂)] (by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
  rw [w] at this; rw [e]; grind

/-- Old name of `yield_bound_by_hull_bezier`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem hull_bezier_above {M P₀ P₁ P₂ t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hP₀ : P₀ ≤ M) (hP₁ : P₁ ≤ M) (hP₂ : P₂ ≤ M) : bez2 P₀ P₁ P₂ t ≤ M := by
  intros; apply yield_bound_by_hull_bezier <;> assumption

/-! ### push: a loop pushed through z ↦ zᵐ turns m times as often -/

theorem stepSum_mul (m : Int) (f : Nat → Int) : ∀ n, stepSum (fun i => m * f i) n = m * stepSum f n
  | 0 => by simp [stepSum]
  | n + 1 => by simp only [stepSum]; rw [stepSum_mul m f n, Int.mul_add]

/-- One step pushed: if m times the short step is still under a quarter turn, the short step of the pushed points
    is m times the short step. -/
theorem push_step {p m x y : Int} (h : Small p (m * shortStep p (x - y))) :
    shortStep p (m * x - m * y) = m * shortStep p (x - y) := by
  have e := shortStep_eq p (x - y)
  generalize shortStep p (x - y) = s at e h
  generalize (x - y + p / 2) / p = q at e
  have : m * x - m * y = m * s + p * (m * q) := by
    rw [show m * x - m * y = m * (x - y) by rw [Int.mul_sub]]; rw [e]; grind
  rw [this, shortStep_add_mul]
  generalize m * s = t at h ⊢
  unfold Small at h
  exact unwrap_step (by omega) (by omega)

/-- **push**: pushing a loop of n points on a circle of p through z ↦ zᵐ (each angle times m) multiplies its turn
    count by m, as long as every pushed step stays under a quarter turn. -/
theorem push {p m : Int} {n : Nat} (P : Nat → Int)
    (h : ∀ i < n, Small p (m * shortStep p (P ((i + 1) % n) - P (i % n)))) :
    turnSum p n (fun i => m * P i) = m * turnSum p n P := by
  unfold turnSum
  rw [← stepSum_mul]
  exact stepSum_congr n (fun i hi => push_step (h i hi))

/-- A loop of 12 points once round a circle of 64 (turn sum 64, one whole turn), pushed through z ↦ z², goes round
    twice (turn sum 128). -/
example : turnSum 64 12 (fun i => [0, 5, 11, 16, 21, 27, 32, 37, 43, 48, 53, 59].getD i 0) = 64 := by decide

example : turnSum 64 12 (fun i => 2 * [0, 5, 11, 16, 21, 27, 32, 37, 43, 48, 53, 59].getD i 0) = 128 := by decide

/-! ### bisect: a sign change is crossed between two neighbours -/

/-- **yield_crossing** (was bisect; where): a sampled curve with f 0 ≤ 0 < f n crosses zero between some i and i + 1, with i < n. -/
theorem yield_crossing (f : Nat → Rat) : ∀ n, f 0 ≤ 0 → 0 < f n → ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1)
  | 0, h0, hn => absurd hn (by grind)
  | n + 1, h0, hn => by
    by_cases h : f n ≤ 0
    · exact ⟨n, by omega, h, hn⟩
    · obtain ⟨i, hi, h1, h2⟩ := yield_crossing f n h0 (by grind)
      exact ⟨i, by omega, h1, h2⟩

/-- Old name of `yield_crossing`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem bisect (f : Nat → Rat) : ∀ n, f 0 ≤ 0 → 0 < f n → ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) := by
  intros; apply yield_crossing <;> assumption

/-- Halving search for the crossing between lo and hi (D3's bisector). `below i` says whether the sample at i is at
    or below zero; `fuel` bounds the number of halvings. -/
def crossAt (below : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if below ((lo + hi) / 2) then crossAt below fuel ((lo + hi) / 2) hi else crossAt below fuel lo ((lo + hi) / 2)

/-- With `below lo` true, `below hi` false and enough halvings, `crossAt` lands on a crossing. -/
theorem crossAt_spec (below : Nat → Bool) : ∀ fuel lo hi, lo < hi → hi ≤ lo + fuel + 1 → below lo = true →
    below hi = false → below (crossAt below fuel lo hi) = true ∧ below (crossAt below fuel lo hi + 1) = false
  | 0, lo, hi, h1, h2, hl, hh => by
    simp only [crossAt]; exact ⟨hl, by rw [show lo + 1 = hi by omega]; exact hh⟩
  | fuel + 1, lo, hi, h1, h2, hl, hh => by
    simp only [crossAt]
    by_cases hc : hi ≤ lo + 1
    · simp only [hc, ite_true]; exact ⟨hl, by rw [show lo + 1 = hi by omega]; exact hh⟩
    · simp only [hc, ite_false]
      cases hm : below ((lo + hi) / 2)
      · simp only [Bool.false_eq_true, ite_false]
        exact crossAt_spec below fuel lo _ (by omega) (by omega) hl hm
      · simp only [ite_true]
        exact crossAt_spec below fuel _ hi (by omega) (by omega) hm hh

/-- **yield_crossing_find** (was bisect; how): for a sampled curve with f lo ≤ 0 < f hi, halving lands on a crossing. -/
theorem yield_crossing_find (f : Nat → Rat) {fuel lo hi : Nat} (h1 : lo < hi) (h2 : hi ≤ lo + fuel + 1) (hl : f lo ≤ 0)
    (hh : 0 < f hi) :
    f (crossAt (fun i => decide (f i ≤ 0)) fuel lo hi) ≤ 0 ∧ 0 < f (crossAt (fun i => decide (f i ≤ 0)) fuel lo hi + 1) := by
  have := crossAt_spec (fun i => decide (f i ≤ 0)) fuel lo hi h1 h2 (by simp [hl]) (by simp; grind)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
  exact ⟨this.1, by grind⟩

/-- Old name of `yield_crossing_find`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem bisect_find (f : Nat → Rat) {fuel lo hi : Nat} (h1 : lo < hi) (h2 : hi ≤ lo + fuel + 1) (hl : f lo ≤ 0)
    (hh : 0 < f hi) :
    f (crossAt (fun i => decide (f i ≤ 0)) fuel lo hi) ≤ 0 ∧ 0 < f (crossAt (fun i => decide (f i ≤ 0)) fuel lo hi + 1) := by
  intros; apply yield_crossing_find <;> assumption

/-- The cubic x³ − 2 sampled at x = i/8 (so 512 times it is i³ − 1024) changes sign between 1.25 and 1.375: the
    cube root of 2 is 1.26. -/
example : crossAt (fun i => decide ((i * i * i : Int) ≤ 1024)) 16 0 16 = 10 := by decide

end Moves.Curves
