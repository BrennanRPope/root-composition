/-
# Curves whose values are numbers (9.2.5.4.16)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_16__number-curves/

  Brennan (Dec 13, 2026): "Yes build those 5 steps". This is step 3 of 5 toward Gamma. Steps 1 and 2 (9.2.5.4.14,
  9.2.5.4.15) took the area under a curve whose heights are fractions. e^(−t) is not such a curve: its heights are
  numbers. Here a curve with number heights is a run of fraction curves closing in on it (`NumberCurve`): one slope
  bound for all of them, and a gap that halves at every step. Its value at t and its area are numbers built from cuts
  that never cross (`ofConsistentCuts`, moved to 9.2.5.4.3 for this).

  The picture for the area: curve k's left sum over 2ᵏ boxes is off from curve k's area by its error bar, and curve
  k's area is off from the true area by the gap times the length. Both halve, so the cuts close. To find the area,
  give each curve an antiderivative; if the antiderivatives' end differences close in on a number Y, the area is Y
  (**yield area equal by antiderivative**, candidate move). One argument for every curve; no case split.

  First check: ∫₀^X e^(−t) dt = 1 − e^(−X) for every fraction X ≥ 0 (`area_under_exp_neg_from_zero`). Curve k is the
  partial sum of e^(−t)'s series, a polynomial; its antiderivative is −(the next partial sum). The slope bound is the
  ceiling of e^X's partial sums (`expSumCeiling`), and the second-order bound comes from terms that bend slowly
  (`expTerm_second_close`). The value of the curve at t is e^(−t) (`expNegCurve_value_equal_exp`).

  Known math: all of it (uniform limits of Lipschitz functions; the integral of a uniform limit is the limit of the
  integrals; ∫ e^(−t) = 1 − e^(−X)). Mathlib: `intervalIntegral.integral_exp`, `integral_exp_neg_Ioi` (Lebesgue, on ℝ).
  Ours: the same on brackets of fractions in core Lean, with every rate written down. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_15__IntegralRules

namespace Moves.Limits.NumberCurves

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct CircleOp.E Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## A curve whose values are numbers -/

/-- **Number curve** on [a, b].

    Layman's: a curve whose height at each point is a number, not just a fraction. We hold it as a run of fraction
    curves that close in on it: each one is no steeper than a fixed slope, and from curve k on they all stay within a
    gap of curve k, a gap that at least halves at every step.

    Formal: `approx k` are fraction-valued functions with one slope bound `slope` on [a, b] (`SlopeBound`); for
    k ≤ m and t in [a, b], |approx m t − approx k t| ≤ gap k, and gap (k + 1) · 2 ≤ gap k. Familiar name: a uniformly
    Cauchy sequence of uniformly Lipschitz functions, with its rate written down. -/
structure NumberCurve (a b : α) where
  approx : Nat → α → α
  slope : α
  slope_nonneg : 0 ≤ slope
  approx_slope : ∀ k, SlopeBound (approx k) a b slope
  gap : Nat → α
  gap_half : ∀ k, gap (k + 1) * 2 ≤ gap k
  close : ∀ k m, k ≤ m → ∀ t, a ≤ t → t ≤ b →
    approx m t - approx k t ≤ gap k ∧ approx k t - approx m t ≤ gap k

namespace NumberCurve

variable {a b : α} (c : NumberCurve a b)

theorem gap_nonneg (hab : a ≤ b) (k : Nat) : 0 ≤ c.gap k := by
  have := c.close k k (Nat.le_refl k) a (OrderedFieldFacts.le_refl) hab; constructive_linarith

/-- **The value of a number curve at t.** Layman's: the number the curves close in on at t.
    Formal: the number with cuts approx k t ∓ gap k (`ofConsistentCuts`). -/
def value (t : α) (ht : a ≤ t ∧ t ≤ b) : Bracket α :=
  ofConsistentCuts (fun k => c.approx k t - c.gap k) (fun k => c.approx k t + c.gap k)
    (fun k j => by
      have h1 := c.close k (max k j) (Nat.le_max_left k j) t ht.1 ht.2
      have h2 := c.close j (max k j) (Nat.le_max_right k j) t ht.1 ht.2
      show c.approx k t - c.gap k ≤ c.approx j t + c.gap j
      constructive_linarith)
    (fun ε hε => by
      obtain ⟨k, hk⟩ := halving_to_zero c.gap c.gap_half (ε / 2) (by constructive_linarith)
      exact ⟨k, by show c.approx k t + c.gap k - (c.approx k t - c.gap k) ≤ ε; constructive_linarith⟩)

/-- Every later curve's height at t is inside the value's step-n cut. -/
theorem value_holds (t : α) (ht : a ≤ t ∧ t ≤ b) {n m : Nat} (h : n ≤ m) :
    (c.value t ht).Holds n (c.approx m t) :=
  ofConsistentCuts_holds _ _ _ _ (fun k hk => by
    have := c.close k m (by constructive_linarith) t ht.1 ht.2
    show c.approx k t - c.gap k ≤ c.approx m t ∧ c.approx m t ≤ c.approx k t + c.gap k
    constructor <;> constructive_linarith)

end NumberCurve

/-- Two fraction curves within e of each other on [a, b] have left sums within e · (b − a). -/
theorem leftSum_close {f g : α → α} {a b e : α} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → g t - f t ≤ e) (n : Nat) :
    leftSum g a b n - leftSum f a b n ≤ e * (b - a) := by
  have hw := boxWidth_nonneg hab n
  have hc := boxWidth_mul_count a b n
  unfold leftSum
  rw [← rsum_sub]
  have hle := CircleOp.E.rsum_le (f := fun k => boxWidth a b n * g (boxPoint a b n k) - boxWidth a b n * f (boxPoint a b n k))
    (g := fun _ => boxWidth a b n * e) (boxCount n) (fun k hk => by
      have hin := box_inside hab n hk
      have hd := h (boxPoint a b n k) hin.1 (by constructive_linarith)
      have m := yield_product_monotone_in_one_input .weak .second hd hw
      simp only [ProductInput.withFactor, Strictness.bound] at m
      show boxWidth a b n * g (boxPoint a b n k) - boxWidth a b n * f (boxPoint a b n k) ≤ boxWidth a b n * e
      constructive_linarith)
  rw [rsum_of_constant] at hle
  have e2 : (boxCount n : α) * (boxWidth a b n * e) = e * (b - a) := by rw [← hc]; constructive_ring
  constructive_linarith

/-- The error bar halves at every step. -/
theorem errBar_half (a b L : α) (n : Nat) : errBar a b L (n + 1) * 2 = errBar a b L n := by
  simp only [errBar, boxWidth]; constructive_linarith

namespace NumberCurve

variable {a b : α} (c : NumberCurve a b)

/-- Lower cut of the area at step k: curve k's left sum over 2ᵏ boxes, less its error bar and the gap times the length. -/
def areaLo (k : Nat) : α := leftSum (c.approx k) a b k - errBar a b c.slope k - c.gap k * (b - a)

/-- Upper cut of the area at step k. -/
def areaHi (k : Nat) : α := leftSum (c.approx k) a b k + errBar a b c.slope k + c.gap k * (b - a)

/-- A later curve's left sum, at its own step, sits between the step-k cuts. -/
theorem area_cut (hab : a ≤ b) {k m : Nat} (h : k ≤ m) :
    c.areaLo k ≤ leftSum (c.approx m) a b m ∧ leftSum (c.approx m) a b m ≤ c.areaHi k := by
  have h1 := leftSum_holds hab c.slope_nonneg (c.approx_slope k) h
  simp only [Holds, areaUnder] at h1
  have h2 := leftSum_close (f := c.approx k) (g := c.approx m) (e := c.gap k) hab
    (fun t ht1 ht2 => (c.close k m h t ht1 ht2).1) m
  have h3 := leftSum_close (f := c.approx m) (g := c.approx k) (e := c.gap k) hab
    (fun t ht1 ht2 => (c.close k m h t ht1 ht2).2) m
  unfold areaLo areaHi
  constructor <;> constructive_linarith

/-- **The area under a number curve from a to b.** Layman's: the number the areas under the fraction curves close in
    on. Formal: the number with cuts areaLo k and areaHi k (`ofConsistentCuts`); the cuts close because the error bar
    and the gap both halve. -/
def area (hab : a ≤ b) : Bracket α :=
  ofConsistentCuts c.areaLo c.areaHi
    (fun k j => by
      have h1 := c.area_cut hab (Nat.le_max_left k j)
      have h2 := c.area_cut hab (Nat.le_max_right k j)
      constructive_linarith)
    (fun ε hε => by
      have hba : 0 ≤ b - a := by constructive_linarith
      obtain ⟨k, hk⟩ := halving_to_zero (fun j => 2 * errBar a b c.slope j + 2 * (c.gap j * (b - a)))
        (fun j => by
          have e := errBar_half a b c.slope j
          have g := yield_product_monotone_in_one_input .weak .first (c.gap_half j) hba
          simp only [ProductInput.withFactor, Strictness.bound] at g
          show (2 * errBar a b c.slope (j + 1) + 2 * (c.gap (j + 1) * (b - a))) * 2 ≤
            2 * errBar a b c.slope j + 2 * (c.gap j * (b - a))
          constructive_linarith) ε hε
      exact ⟨k, by unfold areaHi areaLo; constructive_linarith⟩)

/-- A later curve's left sum, at its own step, is inside the area's step-n cut. -/
theorem area_holds (hab : a ≤ b) {n m : Nat} (h : n ≤ m) :
    (c.area hab).Holds n (leftSum (c.approx m) a b m) :=
  ofConsistentCuts_holds _ _ _ _ (fun k hk => c.area_cut hab (by constructive_linarith))

end NumberCurve

/-- **yield area equal by antiderivative** (candidate move, query level; merges the number-curve and fraction-curve
    forms, Brennan's move review, Dec 14, 2026: "Merge them"). Settings: curves whose heights are numbers (this theorem, one
    antiderivative F k per fraction curve of the run); one fraction curve with one F
    (`Integral.yield_area_equal_by_antiderivative_of_fraction_curve`); a rising part times a falling part, with Φ
    climbing between the lowest and highest box over every piece
    (`HalfSquare.yield_area_equal_by_antiderivative_of_rising_falling`, page 9.2.5.4.37; merged Brennan, Dec 14, 2026:
    "Just having different parameters").
    Was: yield area of number curve equal by antiderivatives; for the rising-falling setting, yield area of rising
    falling equal by antiderivative.

    Layman's: to find the area under a curve whose heights are numbers, find an antiderivative for each of the
    fraction curves that close in on it. If the antiderivatives' rises from a to b close in on a number Y, the area is
    Y. It is the area move of 9.2.5.4.14 applied to each fraction curve, with the gaps carried along.

    Formal: for a number curve c on [a, b] and functions F k with |F k y − F k x − c.approx k x · (y − x)| ≤
    M_k (y − x)² on [a, b], if Y holds F k b − F k a at step n for all large k, then area c ≈ Y. Familiar name: the
    fundamental theorem of calculus for a uniform limit (the integral of the limit is the limit of the integrals).
    Example: ∫₀^X e^(−t) dt = 1 − e^(−X) (`area_under_exp_neg_from_zero`). -/
theorem yield_area_equal_by_antiderivative {a b : α} (c : NumberCurve a b) (hab : a ≤ b)
    (F : Nat → α → α)
    (hF : ∀ k, ∃ M, 0 ≤ M ∧ ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F k y - F k x - c.approx k x * (y - x) ≤ M * (y - x) * (y - x) ∧
        -(M * (y - x) * (y - x)) ≤ F k y - F k x - c.approx k x * (y - x))
    (Y : Bracket α) (hY : ∀ n, ∃ N0, ∀ k, N0 ≤ k → Y.Holds n (F k b - F k a)) :
    c.area hab ≈ Y := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨k1, hk1⟩ := halving_to_zero (fun j => errBar a b c.slope j)
    (fun j => by have := errBar_half a b c.slope j; constructive_linarith) ε hε
  obtain ⟨N0, hN0⟩ := hY n
  obtain ⟨M, hM, hFk⟩ := hF (n + k1 + N0)
  have heq := yield_area_equal_by_antiderivative_of_fraction_curve hab c.slope_nonneg (c.approx_slope (n + k1 + N0))
    (F (n + k1 + N0)) hM hFk
  have hq := (equal_ofRat_iff _ _).mp heq (n + k1 + N0)
  simp only [Holds, areaUnder] at hq
  have hanti : errBar a b c.slope (n + k1 + N0) ≤ errBar a b c.slope k1 :=
    antitone_of_step (fun j => errBar a b c.slope j)
      (fun j => by have := errBar_half a b c.slope j; have := errBar_nonneg hab c.slope_nonneg (j + 1); constructive_linarith)
      (by constructive_linarith)
  refine ⟨leftSum (c.approx (n + k1 + N0)) a b (n + k1 + N0), F (n + k1 + N0) b - F (n + k1 + N0) a,
    c.area_holds hab (by constructive_linarith), hN0 _ (by constructive_linarith), ?_, ?_⟩ <;> constructive_linarith

/-! ## e^(−t) as a number curve -/

/-- A ceiling for every partial sum of the series of X ≥ 0: the sum up to its start plus twice its start term. -/
def expSumCeiling (X : α) : α := expSum X (expStart X) + 2 * expTerm X (expStart X)

theorem expSum_le_ceiling {X : α} (hX : 0 ≤ X) (N : Nat) : expSum X N ≤ expSumCeiling X := by
  have h1 := expSum_mono hX (show N ≤ expStart X + N by constructive_linarith)
  have h2 := expSum_tail_le hX (Nat.le_refl (expStart X)) N
  unfold expSumCeiling; constructive_linarith

theorem expSumCeiling_nonneg {X : α} (hX : 0 ≤ X) : 0 ≤ expSumCeiling X := by
  have := expSum_le_ceiling hX 0; simp only [expSum] at this; exact this

/-- **The partial sums move slowly**: for s, t in [−X, X] within d, the first N + 1 terms' sums are within
    d · (sum of the first N terms at X). -/
theorem expSum_succ_close {s t X d : α} (hs : -X ≤ s ∧ s ≤ X) (ht : -X ≤ t ∧ t ≤ X)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ N, -(d * expSum X N) ≤ expSum s (N + 1) - expSum t (N + 1) ∧
      expSum s (N + 1) - expSum t (N + 1) ≤ d * expSum X N := fun N =>
  within_of_start_within_of_steps_within (fun N => expSum s (N + 1) - expSum t (N + 1)) (fun N => d * expSum X N) N
    (by simp only [expSum, expTerm]; constructor <;> constructive_linarith)
    fun n _ => by have := expTerm_succ_close hs ht hd n; simp only [expSum]; constructor <;> constructive_linarith

/-- Within [−X, X], the partial sums of s are within ceiling · d of those of t. -/
theorem expSum_close_by_ceiling {s t X d : α} (hX : 0 ≤ X) (hs : -X ≤ s ∧ s ≤ X) (ht : -X ≤ t ∧ t ≤ X)
    (hd : -d ≤ s - t ∧ s - t ≤ d) (N : Nat) :
    -(expSumCeiling X * d) ≤ expSum s N - expSum t N ∧ expSum s N - expSum t N ≤ expSumCeiling X * d := by
  have hd0 : 0 ≤ d := by constructive_linarith
  have hC := expSumCeiling_nonneg hX
  have hCd := yield_product_keeps_sign_above_zero .weak hC hd0
  simp only [Strictness.aboveZero] at hCd
  cases N with
  | zero => simp only [expSum]; constructor <;> constructive_linarith
  | succ M =>
    have h := expSum_succ_close hs ht hd M
    have hle := yield_product_monotone_in_one_input .weak .second (expSum_le_ceiling hX M) hd0
    simp only [ProductInput.withFactor, Strictness.bound] at hle
    constructor <;> constructive_linarith

/-- From term N on, the sums at s in [−X, X] move by no more than the sums at X do. -/
theorem expSum_gap_within {s X : α} (hs : -X ≤ s ∧ s ≤ X) (N : Nat) :
    ∀ D, -(expSum X (N + D) - expSum X N) ≤ expSum s (N + D) - expSum s N ∧
      expSum s (N + D) - expSum s N ≤ expSum X (N + D) - expSum X N := fun D =>
  within_of_start_within_of_steps_within (fun D => expSum s (N + D) - expSum s N) (fun D => expSum X (N + D) - expSum X N) D
    (by simp only [Nat.add_zero]; constructor <;> constructive_linarith)
    fun k _ => by have := expTerm_within hs (N + k); simp only [← Nat.add_assoc]; simp only [expSum]; constructor <;> constructive_linarith

/-- **e^(−t) on [0, X] as a number curve.** Layman's: the curve e^(−t), held as the partial sums of its series, each a
    polynomial in t; all are no steeper than the ceiling of e^X's sums, and past the start each next term at most
    halves. Formal: approx k t = Σ_{j < start + k} (−t)ʲ/j!, slope = `expSumCeiling X`, gap k = 2 Xᵐ/m! with
    m = start + k. -/
def expNegCurve (X : α) (hX : 0 ≤ X) : NumberCurve 0 X where
  approx k t := expSum (-t) (expStart X + k)
  slope := expSumCeiling X
  slope_nonneg := expSumCeiling_nonneg hX
  approx_slope k := fun x y hx hxy hy => by
    have h := expSum_close_by_ceiling (s := -y) (t := -x) (d := y - x) hX
      ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ (expStart X + k)
    constructor <;> constructive_linarith
  gap k := 2 * expTerm X (expStart X + k)
  gap_half k := by
    have := expTerm_half hX (show expStart X ≤ expStart X + k by constructive_linarith)
    rw [show expStart X + (k + 1) = (expStart X + k) + 1 by constructive_linarith]; constructive_linarith
  close k m h t ht0 htX := by
    have g := expSum_gap_within (s := -t) (X := X) ⟨by constructive_linarith, by constructive_linarith⟩ (expStart X + k) (m - k)
    have tl := expSum_tail_le hX (show expStart X ≤ expStart X + k by constructive_linarith) (m - k)
    rw [show expStart X + k + (m - k) = expStart X + m by constructive_linarith] at g tl
    have := expTerm_nonneg hX (expStart X + k)
    show expSum (-t) (expStart X + m) - expSum (-t) (expStart X + k) ≤ 2 * expTerm X (expStart X + k) ∧
      expSum (-t) (expStart X + k) - expSum (-t) (expStart X + m) ≤ 2 * expTerm X (expStart X + k)
    constructor <;> constructive_linarith

/-- The value of the e^(−t) curve at t is the number e^(−t). -/
theorem expNegCurve_value_equal_exp (X : α) (hX : 0 ≤ X) (t : α) (ht : 0 ≤ t ∧ t ≤ X) :
    (expNegCurve X hX).value t ht ≈ exp (-t) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-t) n
  refine ⟨expSum (-t) (expStart X + (n + N0)), expSum (-t) (expStart X + (n + N0)),
    (expNegCurve X hX).value_holds t ht (m := n + N0) (by constructive_linarith), hN0 _ (by constructive_linarith), ?_, ?_⟩ <;> constructive_linarith

/-! ## e^(−t) has the antiderivative −e^(−t), sum by sum -/

/-- The second-order coefficient for term k + 1 of the series on [−X, X]: C 0 = 0 and
    C (k + 1) = (Xᵏ/k! + X · C k)/(k + 2). -/
def secondCoef (X : α) : Nat → α
  | 0 => 0
  | k + 1 => (expTerm X k + X * secondCoef X k) * (((k + 1 : Nat) : α) + 1)⁻¹

theorem secondCoef_nonneg {X : α} (hX : 0 ≤ X) : ∀ k, 0 ≤ secondCoef X k
  | 0 => OrderedFieldFacts.le_refl
  | k + 1 => by
    have ih := secondCoef_nonneg hX k
    have hk : (0 : α) < ((k + 1 : Nat) : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k + 1); constructive_linarith
    have hw := inv_nonneg_of_pos hk
    have h1 : 0 ≤ X * secondCoef X k := yield_product_keeps_sign_above_zero .weak hX ih
    have h2 := expTerm_nonneg hX k
    exact yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ expTerm X k + X * secondCoef X k by constructive_linarith) hw

/-- The first-power term of the exponential series is x itself: x¹/1! = x. -/
theorem expTerm_one_eq_self (x : α) : expTerm x 1 = x := by
  have h : (((0:Nat):α) + 1)⁻¹ = 1 := by rw [Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one]
  show 1 * (x * (((0:Nat):α) + 1)⁻¹) = x
  rw [h]; constructive_ring

/-- **Terms bend slowly**: for s, t in [−X, X] within d, term k + 1 at s differs from its value at t plus term k at t
    times (s − t) by at most C k · d². -/
theorem expTerm_second_close {s t X d : α} (hs : -X ≤ s ∧ s ≤ X) (ht : -X ≤ t ∧ t ≤ X)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ k, -(secondCoef X k * (d * d)) ≤ expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t) ∧
      expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t) ≤ secondCoef X k * (d * d)
  | 0 => by
    rw [expTerm_one_eq_self, expTerm_one_eq_self]; simp only [secondCoef, expTerm]; constructor <;> constructive_linarith
  | k + 1 => by
    have ih := expTerm_second_close hs ht hd k
    have a1 := mul_within hd (expTerm_succ_close hs ht hd k)
    have a2 := mul_within ht ih
    have hk : (0 : α) < ((k + 1 : Nat) : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k + 1); constructive_linarith
    have hw := inv_nonneg_of_pos hk
    have hc : (((k + 1 : Nat) : α) + 1) * (((k + 1 : Nat) : α) + 1)⁻¹ = 1 :=
      OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hk)
    have hcast : ((k + 1 : Nat) : α) = (k : α) + 1 := by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    have hsucc := succ_mul_expTerm t k
    have hW : -((expTerm X k + X * secondCoef X k) * (d * d)) ≤
          (s - t) * (expTerm s (k + 1) - expTerm t (k + 1)) +
            t * (expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t)) ∧
        (s - t) * (expTerm s (k + 1) - expTerm t (k + 1)) +
            t * (expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t)) ≤
          (expTerm X k + X * secondCoef X k) * (d * d) := by
      constructor <;> constructive_linarith
    have m := mul_within hW (show -(((k + 1 : Nat) : α) + 1)⁻¹ ≤ (((k + 1 : Nat) : α) + 1)⁻¹ ∧
      (((k + 1 : Nat) : α) + 1)⁻¹ ≤ (((k + 1 : Nat) : α) + 1)⁻¹ by constructor <;> constructive_linarith)
    have hid : expTerm s (k + 1 + 1) - expTerm t (k + 1 + 1) - expTerm t (k + 1) * (s - t) =
        ((s - t) * (expTerm s (k + 1) - expTerm t (k + 1)) +
            t * (expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t))) *
          (((k + 1 : Nat) : α) + 1)⁻¹ := by
      have key : (((k + 1 : Nat) : α) + 1)⁻¹ * (expTerm t (k + 1) + t * expTerm t k) = expTerm t (k + 1) := by
        rw [← hsucc]
        calc (((k + 1 : Nat) : α) + 1)⁻¹ * (expTerm t (k + 1) + ((k : α) + 1) * expTerm t (k + 1))
            = (((k : α) + 1) + 1) * (((k + 1 : Nat) : α) + 1)⁻¹ * expTerm t (k + 1) := by constructive_ring
          _ = expTerm t (k + 1) := by rw [← hcast, hc]; constructive_ring
      have diff : expTerm s (k + 1 + 1) - expTerm t (k + 1 + 1) - expTerm t (k + 1) * (s - t) -
          ((s - t) * (expTerm s (k + 1) - expTerm t (k + 1)) +
            t * (expTerm s (k + 1) - expTerm t (k + 1) - expTerm t k * (s - t))) * (((k + 1 : Nat) : α) + 1)⁻¹ =
          (s - t) * ((((k + 1 : Nat) : α) + 1)⁻¹ * (expTerm t (k + 1) + t * expTerm t k) - expTerm t (k + 1)) := by
        rw [show expTerm s (k + 1 + 1) = expTerm s (k + 1) * (s * (((k + 1 : Nat) : α) + 1)⁻¹) from rfl,
          show expTerm t (k + 1 + 1) = expTerm t (k + 1) * (t * (((k + 1 : Nat) : α) + 1)⁻¹) from rfl]
        constructive_ring
      rw [key] at diff
      constructive_linarith
    have hco : secondCoef X (k + 1) * (d * d) =
        (expTerm X k + X * secondCoef X k) * (d * d) * (((k + 1 : Nat) : α) + 1)⁻¹ := by
      simp only [secondCoef]; constructive_ring
    rw [hid, hco]
    exact m

/-- **Sums bend slowly**: the first N + 1 terms' sum at s differs from its value at t plus the first N terms' sum at t
    times (s − t) by at most (C 0 + … + C (N − 1)) · d². -/
theorem expSum_second_close {s t X d : α} (hs : -X ≤ s ∧ s ≤ X) (ht : -X ≤ t ∧ t ≤ X)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ N, -(rsum (secondCoef X) N * (d * d)) ≤ expSum s (N + 1) - expSum t (N + 1) - expSum t N * (s - t) ∧
      expSum s (N + 1) - expSum t (N + 1) - expSum t N * (s - t) ≤ rsum (secondCoef X) N * (d * d) := fun N =>
  within_of_start_within_of_steps_within (fun N => expSum s (N + 1) - expSum t (N + 1) - expSum t N * (s - t))
    (fun N => rsum (secondCoef X) N * (d * d)) N
    (by simp only [expSum, expTerm, rsum]; constructor <;> constructive_linarith)
    fun n _ => by have := expTerm_second_close hs ht hd n; simp only [expSum, rsum]; constructor <;> constructive_linarith

/-- The series at 0 adds to 1 from its first term on. -/
theorem expSum_zero_succ : ∀ N, expSum (0 : α) (N + 1) = 1
  | 0 => by simp only [expSum, expTerm]; constructive_linarith
  | N + 1 => by
    have ih := expSum_zero_succ N
    rw [show N + 1 + 1 = (N + 1) + 1 from rfl]
    simp only [expSum] at ih ⊢
    rw [ih]; simp only [expTerm]; constructive_linarith

/-- The antiderivatives of the e^(−t) curve: F k t = −(sum of the first start + k + 1 terms at −t). -/
def expNegAntiderivative (X : α) (k : Nat) (t : α) : α := -expSum (-t) (expStart X + k + 1)

/-- Each F k is an antiderivative of curve k, with second-order constant C 0 + … + C (start + k − 1). -/
theorem expNegAntiderivative_close (X : α) (hX : 0 ≤ X) : ∀ k, ∃ M, 0 ≤ M ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ X →
    expNegAntiderivative X k y - expNegAntiderivative X k x - (expNegCurve X hX).approx k x * (y - x) ≤
      M * (y - x) * (y - x) ∧
    -(M * (y - x) * (y - x)) ≤
      expNegAntiderivative X k y - expNegAntiderivative X k x - (expNegCurve X hX).approx k x * (y - x) := by
  intro k
  refine ⟨rsum (secondCoef X) (expStart X + k),
    rsum_nonneg _ _ (fun j _ => secondCoef_nonneg hX j), fun x y hx hxy hy => ?_⟩
  have h := expSum_second_close (s := -y) (t := -x) (X := X) (d := y - x)
    ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ (expStart X + k)
  have e1 : -y - -x = -(y - x) := by constructive_linarith
  rw [e1] at h
  have hm : expSum (-x) (expStart X + k) * -(y - x) = -(expSum (-x) (expStart X + k) * (y - x)) := by constructive_linarith
  have hr : rsum (secondCoef X) (expStart X + k) * ((y - x) * (y - x)) =
      rsum (secondCoef X) (expStart X + k) * (y - x) * (y - x) := by constructive_linarith
  rw [hm, hr] at h
  show -expSum (-y) (expStart X + k + 1) - -expSum (-x) (expStart X + k + 1) -
      expSum (-x) (expStart X + k) * (y - x) ≤ rsum (secondCoef X) (expStart X + k) * (y - x) * (y - x) ∧
    -(rsum (secondCoef X) (expStart X + k) * (y - x) * (y - x)) ≤
      -expSum (-y) (expStart X + k + 1) - -expSum (-x) (expStart X + k + 1) - expSum (-x) (expStart X + k) * (y - x)
  constructor <;> constructive_linarith

/-- The ends: F k X − F k 0 = 1 − (sum at −X), which lands in 1 − e^(−X)'s step-n cut once k is large. -/
theorem expNegAntiderivative_ends_hold (X : α) : ∀ n, ∃ N0, ∀ k, N0 ≤ k →
    (sub (ofRat (1 : α)) (exp (-X))).Holds n (expNegAntiderivative X k X - expNegAntiderivative X k 0) := by
  intro n
  obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-X) n
  refine ⟨N0, fun k hk => ?_⟩
  have h := sub_holds (ofRat_holds 1 n) (hN0 (expStart X + k + 1) (by constructive_linarith))
  have e : expNegAntiderivative X k X - expNegAntiderivative X k 0 = 1 - expSum (-X) (expStart X + k + 1) := by
    unfold expNegAntiderivative
    rw [show (-(0 : α)) = 0 by constructive_linarith, expSum_zero_succ]; constructive_linarith
  rw [e]; exact h

/-- **∫₀^X e^(−t) dt = 1 − e^(−X)** for every fraction X ≥ 0, by **yield area of number curve equal by
    antiderivatives**. -/
theorem area_under_exp_neg_from_zero (X : α) (hX : 0 ≤ X) :
    (expNegCurve X hX).area hX ≈ sub (ofRat (1 : α)) (exp (-X)) :=
  yield_area_equal_by_antiderivative (expNegCurve X hX) hX (expNegAntiderivative X)
    (expNegAntiderivative_close X hX) _ (expNegAntiderivative_ends_hold X)

end Generic

end Moves.Limits.NumberCurves
