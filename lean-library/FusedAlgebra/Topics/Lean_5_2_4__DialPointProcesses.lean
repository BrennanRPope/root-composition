/-
  Point processes on the dial
  ===========================

  Companion page: ../index.html.  Numbers: ../checks.py.
  Core Lean 4.37 only (no mathlib), no `sorry`.  Intended module path:
  FusedAlgebra/Topics/Lean_5_2_4__DialPointProcesses.lean (imports Base only).

  The α-determinantal processes of Shirai and Takahashi (2003) with α read as
  the dial weight k: k = −1 fermions (determinantal), k = 0 Poisson, k = +1
  bosons (permanental).  On a region the kernel's eigenvalues μᵢ act as
  independent modes.  What this file proves, by part:

  1. The hole lift.  1 + k·(μ₁ ◯ₖ μ₂ ◯ₖ …) = ∏(1 + k·μᵢ) = det(I + kK) on the
     region, so P(no point) = (1 + k·fold)^(−1/k).  An eigenvalue on the wall
     −1/k makes the product 0: that region is never empty.
  2. Number variance.  Each mode contributes μ(1 + kμ), its value times its
     lift, which vanishes at 0 and at the wall.  Summed: Var = Σμ + k·Σμ², a
     straight line in k (the Fano line).  Second factorial moment
     (Σμ)² + k·Σμ².
  3. Superposition.  m independent copies of (k, K) are (k/m, m·K): the dial
     identity c·(a ◯ₖ b) = (c·a) ◯_{k/c} (c·b), and the variance matches.
  4. Tilting.  Weighting a mode's count by tᴺ moves its mean; in the ruler
     x = (mean − μ)/Var the moves compose by the landscape lens law at
     p = 1 + 2s, q = s(1 + s), s = kμ, which always has p² − 4q = 1.
     s = 0 is the circle operation (called mult-add before 1.0), s = −1 the union of failures, s = −1/2 velocity
     addition with speed limit 2.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_5_2_4__DialPointProcesses.lean; merged unchanged; no exact twins. Its Moves.Fraction helper sq_nonneg'
  stays local like the other topics' Moves.Fraction helpers.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace DialPointProcesses

open CircleOp

set_option linter.unusedSectionVars false

open scoped CircleOp

/-! # 1. The dial fold of the eigenvalues and the hole -/

/-- μ₁ ◯ₖ μ₂ ◯ₖ … ◯ₖ μₙ. -/
def fold (k : Moves.Fraction) : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | x :: l => circK k x (fold k l)

/-- Two independent groups of modes: the fold of the whole is the dial sum of the parts. -/
theorem fold_append (k : Moves.Fraction) (A B : List Moves.Fraction) : fold k (A ++ B) = circK k (fold k A) (fold k B) := by
  induction A with
  | nil => simp only [List.nil_append, fold]; unfold circK; constructive_ring
  | cons x A ih => simp only [List.cons_append, fold]; rw [ih, circK_assoc]

/-- The hole lift: 1 + k·fold = ∏(1 + k·μᵢ), the determinant det(I + kK). -/
theorem fold_lift (k : Moves.Fraction) (l : List Moves.Fraction) :
    1 + k * fold k l = prodL (l.map (fun x => 1 + k * x)) := by
  induction l with
  | nil => simp only [fold, List.map, prodL]; constructive_ring
  | cons x l ih => simp only [fold, List.map, prodL]; rw [circK_lift, ih]

/-- k·fold is the plain circle operation of the scaled eigenvalues k·μᵢ. -/
theorem fold_scale (k : Moves.Fraction) (l : List Moves.Fraction) : k * fold k l = foldCirc (l.map (fun x => k * x)) := by
  induction l with
  | nil => simp only [fold, List.map, foldCirc]; constructive_ring
  | cons x l ih => simp only [fold, List.map, foldCirc]; rw [circK_scale, ih]

/-- Poisson (k = 0): the fold is the expected count Σμ. -/
theorem fold_poisson (l : List Moves.Fraction) : fold 0 l = sumL l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [fold, sumL]; rw [circK_weight_zero, ih]

/-- Fermions (k = −1): the fold is P(at least one point) = 1 − ∏(1 − μᵢ). -/
theorem fold_fermion (l : List Moves.Fraction) : fold (-1) l = 1 - prodL (l.map (fun x => 1 - x)) := by
  induction l with
  | nil => simp only [fold, List.map, prodL]; constructive_ring
  | cons x l ih => simp only [fold, List.map, prodL]; rw [ih]; unfold circK; constructive_ring

/-- Bosons (k = +1): the fold is the plain circle operation of the eigenvalues. -/
theorem fold_boson (l : List Moves.Fraction) : fold 1 l = foldCirc l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [fold, foldCirc]; rw [circK_one, ih]

/-- Order of the modes never matters. -/
theorem fold_swap (k x y : Moves.Fraction) (l : List Moves.Fraction) : fold k (x :: y :: l) = fold k (y :: x :: l) := by
  simp only [fold]; unfold circK; constructive_ring

/-- Two modes, written out: the corner carries the dial weight. -/
theorem fold_two (k a b : Moves.Fraction) : fold k [a, b] = a + b + k * a * b := by
  simp only [fold]; unfold circK; constructive_ring

theorem prodL_zero_of_mem (l : List Moves.Fraction) (y : Moves.Fraction) (h : y ∈ l) (h0 : y = 0) : prodL l = 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [prodL]
    cases h with
    | head => rw [h0]; constructive_ring
    | tail _ h' => rw [ih h']; constructive_ring

/-- An eigenvalue on the wall −1/k (k·μ = −1) kills the lift: 1 + k·fold = 0,
    so the hole probability (1 + k·fold)^(−1/k) is 0 for k < 0. -/
theorem wall_mode_fills (k x : Moves.Fraction) (l : List Moves.Fraction) (hx : x ∈ l) (hw : k * x = -1) :
    1 + k * fold k l = 0 := by
  rw [fold_lift]
  apply prodL_zero_of_mem _ (1 + k * x)
  · exact List.mem_map_of_mem hx
  · constructive_linarith

/-- The wall absorbs the fold: once one mode is at −1/k, so is the whole. -/
theorem wall_absorbs (k x : Moves.Fraction) (hk : k ≠ 0) : circK k (-1 / k) x = -1 / k := by
  rw [circK_comm]; exact circK_wall k x hk

/-- k = −1/m with eigenvalue m (the wall): each of the m slots is filled for sure. -/
theorem slots_full (m : Moves.Fraction) (hm : m ≠ 0) : 1 + (-1 / m) * m = 0 := by
  have : (-1 / m) * m = -1 := by constructive_arith
  constructive_linarith

/-! # 2. Number variance: value times lift -/

/-- One mode's variance: μ(1 + kμ). Binomial(m, μ/m) at k = −1/m, Poisson at 0,
    negative binomial of shape 1/k at k > 0 (Morris 1982's quadratic variance). -/
def modeVar (k x : Moves.Fraction) : Moves.Fraction := x * (1 + k * x)

theorem modeVar_expand (k x : Moves.Fraction) : modeVar k x = x + k * (x * x) := by unfold modeVar; constructive_ring

theorem modeVar_empty (k : Moves.Fraction) : modeVar k 0 = 0 := by unfold modeVar; constructive_ring

/-- On the wall the count is fixed: no variance. -/
theorem modeVar_wall (k : Moves.Fraction) (hk : k ≠ 0) : modeVar k (-1 / k) = 0 := by
  unfold modeVar
  have : k * (-1 / k) = -1 := by
    constructive_arith
  rw [this]; constructive_ring

/-- Poisson: variance equals mean. -/
theorem modeVar_poisson (x : Moves.Fraction) : modeVar 0 x = x := by unfold modeVar; constructive_ring

/-- Fano factor of a mode, Var/mean = 1 + kμ (the lift). -/
theorem mode_fano (k x : Moves.Fraction) (hx : x ≠ 0) : modeVar k x / x = 1 + k * x := by
  unfold modeVar
  constructive_arith

-- `sq_nonneg'`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- Fermion side (k ≤ 0) is sub-Poisson, boson side (k ≥ 0) super-Poisson. -/
theorem fermion_subpoisson (k x : Moves.Fraction) (hk : k ≤ 0) : modeVar k x ≤ x := by
  rw [modeVar_expand]
  have h := Moves.Missing.sq_nonneg x
  have : k * (x * x) ≤ 0 := by
    have h2 : 0 ≤ (-k) * (x * x) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) h
    constructive_linarith
  constructive_linarith

theorem boson_superpoisson (k x : Moves.Fraction) (hk : 0 ≤ k) : x ≤ modeVar k x := by
  rw [modeVar_expand]
  have : 0 ≤ k * (x * x) := OrderedFieldFacts.mul_nonneg hk (Moves.Missing.sq_nonneg x)
  constructive_linarith

/-- Total variance over the modes of a region. -/
def varL (k : Moves.Fraction) (l : List Moves.Fraction) : Moves.Fraction := sumL (l.map (modeVar k))

/-- Sum of squared eigenvalues, tr K². -/
def sqL (l : List Moves.Fraction) : Moves.Fraction := sumL (l.map (fun x => x * x))

/-- Var N = Σμ + k·Σμ² = tr K + k·tr K². -/
theorem var_formula (k : Moves.Fraction) (l : List Moves.Fraction) : varL k l = sumL l + k * sqL l := by
  induction l with
  | nil => simp only [varL, sqL, List.map, sumL]; constructive_ring
  | cons x l ih =>
    simp only [varL, sqL, List.map, sumL] at ih ⊢
    rw [ih, modeVar_expand]; constructive_ring

/-- The Fano line: variance is affine in k, through the Poisson value at k = 0. -/
theorem fano_line (k : Moves.Fraction) (l : List Moves.Fraction) : varL k l = varL 0 l + k * sqL l := by
  rw [var_formula, var_formula]; constructive_ring

/-- Disjoint groups of modes: variances add. -/
theorem var_append (k : Moves.Fraction) (A B : List Moves.Fraction) : varL k (A ++ B) = varL k A + varL k B := by
  simp only [varL, List.map_append]; rw [sumL_append]

/-- Second factorial moment of independent modes, built one mode at a time:
    E[N(N−1)] for N = M + N', M one mode with E M(M−1) = (1 + k)μ². -/
def fact2 (k : Moves.Fraction) : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | x :: l => (1 + k) * (x * x) + fact2 k l + 2 * x * sumL l

theorem fact2_formula (k : Moves.Fraction) (l : List Moves.Fraction) : fact2 k l = sumL l * sumL l + k * sqL l := by
  induction l with
  | nil => simp only [fact2, sumL, sqL, List.map]; constructive_ring
  | cons x l ih =>
    simp only [fact2, sqL, List.map, sumL] at ih ⊢
    rw [ih]; constructive_ring

/-- Var = E N(N−1) + E N − (E N)², checked against the two formulas. -/
theorem var_from_fact2 (k : Moves.Fraction) (l : List Moves.Fraction) :
    varL k l = fact2 k l + sumL l - sumL l * sumL l := by
  rw [var_formula, fact2_formula]; constructive_ring

/-! # 3. Superposition: m copies of (k, K) are (k/m, m·K) -/

/-- The dial identity behind it: scaling values by c and the weight by 1/c. -/
theorem dial_rescale (k a b c : Moves.Fraction) (hc : c ≠ 0) : c * circK k a b = circK (k / c) (c * a) (c * b) := by
  unfold circK
  have : k / c * (c * a) * (c * b) = c * (k * a * b) := by
    rw [OrderedFieldFacts.div_def]
    have e : k * c⁻¹ * (c * a) * (c * b) = (c * c⁻¹) * (c * (k * a * b)) := by constructive_ring
    rw [e, OrderedFieldFacts.mul_inv_cancel c hc]; constructive_ring
  rw [this]; constructive_ring

/-- The lifted kernel k·K is what the count sees: unchanged by (k, K) ↦ (k/c, cK). -/
theorem lifted_kernel_same (k x c : Moves.Fraction) (hc : c ≠ 0) : (k / c) * (c * x) = k * x := by
  rw [OrderedFieldFacts.div_def]
  have e : k * c⁻¹ * (c * x) = (c * c⁻¹) * (k * x) := by constructive_ring
  rw [e, OrderedFieldFacts.mul_inv_cancel c hc]; constructive_ring

theorem modeVar_rescale (k x c : Moves.Fraction) (hc : c ≠ 0) : modeVar (k / c) (c * x) = c * modeVar k x := by
  unfold modeVar; rw [lifted_kernel_same k x c hc]; constructive_ring

/-- Variance of m superposed copies: Var(k/m, mK) = m·Var(k, K). -/
theorem var_superpose (k c : Moves.Fraction) (hc : c ≠ 0) (l : List Moves.Fraction) :
    varL (k / c) (l.map (fun x => c * x)) = c * varL k l := by
  induction l with
  | nil => simp only [varL, List.map, sumL]; constructive_ring
  | cons x l ih =>
    simp only [varL, List.map, sumL] at ih ⊢
    rw [ih, modeVar_rescale k x c hc]; constructive_ring

/-- Two fermion copies, each with eigenvalue μ/2, leave a mode empty with chance (1 − μ/2)²:
    the k = −1/2 hole with eigenvalue μ. -/
theorem two_fermion_copies (x : Moves.Fraction) : (1 - x / 2) * (1 - x / 2) = (1 + (-1 / 2) * x) * (1 + (-1 / 2) * x) := by
  constructive_linarith

/-! # 4. Tilting a mode: the landscape lens law -/

/-- The landscape law (a + b + p·ab)/(1 − q·ab). -/
def lens (p q a b : Moves.Fraction) : Moves.Fraction := (a + b + p * a * b) / (1 - q * a * b)

/-- The tilt ruler: tilt factor t = 1 + u (u composes by the circle operation), x = u/(1 − s·u). -/
def ruler (s u : Moves.Fraction) : Moves.Fraction := u / (1 - s * u)

/-- Tilted mean: weighting a mode's count by tᴺ gives mean μt/(1 + kμ(1 − t)).
    Read in the ruler (mean − μ)/Var it is u/(1 − kμ·u), u = t − 1. -/
theorem tilt_in_ruler (k x t : Moves.Fraction) (hx : x ≠ 0) (hv : 1 + k * x ≠ 0)
    (hd : 1 + k * x * (1 - t) ≠ 0) :
    (x * t / (1 + k * x * (1 - t)) - x) / (x * (1 + k * x)) = ruler (k * x) (t - 1) := by
  unfold ruler
  have e1 : 1 - k * x * (t - 1) = 1 + k * x * (1 - t) := by constructive_ring
  rw [e1]
  constructive_arith

/-- Tilts compose by the circle operation in u, and by the lens law in the ruler:
    p = 1 + 2s, q = s(1 + s). -/
theorem tilt_lens (s u v : Moves.Fraction) (hu : 1 - s * u ≠ 0) (hv : 1 - s * v ≠ 0)
    (huv : 1 - s * (u ◯ v) ≠ 0) :
    ruler s (u ◯ v) = lens (1 + 2 * s) (s * (1 + s)) (ruler s u) (ruler s v) := by
  unfold ruler lens circ at *
  constructive_arith

/-- Every dial count lands on one parabola: p² − 4q = 1, two real walls. -/
theorem count_parabola (s : Moves.Fraction) : (1 + 2 * s) * (1 + 2 * s) - 4 * (s * (1 + s)) = 1 := by constructive_ring

/-- Its two walls are the empty mode and the full mode: 1 + p·x + q·x² = (1 + s·x)(1 + (1+s)·x). -/
theorem count_walls (s x : Moves.Fraction) :
    1 + (1 + 2 * s) * x + s * (1 + s) * (x * x) = (1 + s * x) * (1 + (1 + s) * x) := by constructive_ring

/-- The mean's rate, re-centred: V(μ + h) = V(μ) + (1 + 2kμ)h + k·h². -/
theorem rate_shift (k x h : Moves.Fraction) : modeVar k (x + h) = modeVar k x + (1 + 2 * k * x) * h + k * (h * h) := by
  unfold modeVar; constructive_ring

/-- Shape p = 2·Fano − 1 (Fano = 1 + s), so the units-free shape p²/(p² − 4q) = (2F − 1)². -/
theorem shape_is_fano (s : Moves.Fraction) : 1 + 2 * s = 2 * (1 + s) - 1 := by constructive_ring

/-- Particle-hole: s and −1 − s give the same shape. -/
theorem particle_hole (s : Moves.Fraction) : (1 + 2 * (-1 - s)) * (1 + 2 * (-1 - s)) = (1 + 2 * s) * (1 + 2 * s) := by constructive_ring

/-- s = 0 (rare points, Poisson): the circle operation. -/
theorem empty_mode_multadd (a b : Moves.Fraction) : lens (1 + 2 * 0) (0 * (1 + 0)) a b = a ◯ b := by
  unfold lens circ; constructive_arith

/-- s = −1 (a full fermion mode): the union of failures, k = −1 on the dial line. -/
theorem full_mode_union (a b : Moves.Fraction) : lens (1 + 2 * (-1)) ((-1) * (1 + (-1))) a b = circK (-1) a b := by
  unfold lens circK; constructive_arith

/-- s = −1/2 (a half-filled fermion mode): velocity addition with speed limit 2. -/
theorem half_mode_velocity (a b : Moves.Fraction) :
    lens (1 + 2 * (-1 / 2)) ((-1 / 2) * (1 + (-1 / 2))) a b = (a + b) / (1 + a * b / 4) := by
  unfold lens
  have e1 : a + b + (1 + 2 * (-1 / 2)) * a * b = a + b := by constructive_linarith
  have e2 : 1 - (-1 / 2) * (1 + (-1 / 2)) * a * b = 1 + a * b / 4 := by constructive_linarith
  rw [e1, e2]

end DialPointProcesses
