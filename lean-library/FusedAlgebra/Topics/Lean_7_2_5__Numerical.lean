/-
  Numerical analysis through the circle operation (called mult-add before 1.0)
  ===================================

  Part of Fused Hyperoperation Algebra. Page and float64 checks: ../ (numerical-analysis).
  Core Lean 4 only (no mathlib), no `sorry`. Checked with Lean 4.37.0-rc1.

  Rounding is not real-number arithmetic, so floats themselves live in ../checks.py.
  What Lean proves here is the exact algebra underneath:
  * relative errors compose by the circle operation (products) and circle-operation subtraction (quotients);
  * Higham's θₙ is the circle-operation fold of the step errors, bounded by (1+u)ⁿ − 1 ≤ nu/(1 − nu);
  * the lift's way back amplifies a rounding by (1 + a)/a; the inverse is sensitive only at the wall;
  * Sterbenz's window: inside the octave 1/2 ≤ 1 + a ≤ 2 the inverse is within a factor 2 of −a;
  * Newton's division-free inverse is v ↦ v ◯ (−(u ◯ v)), and the residual squares: e ↦ −e²;
  * Goldschmidt's factors fold to −e^(2ⁿ);
  * a chain of circle operations is a chain of Horner (fma) steps, and Bernoulli: a^(◯n) ≥ n·a.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_2_5__Numerical.lean; merged unchanged. Since Dec 17, 2026 (one proof per fact) this file imports
  ComplexAnalysis and uses its corner_bound in place of its own circ_bound, and uses the shared Moves.Fraction helpers
  (OrderedFieldFacts.mul_self_nonneg and OrderedFieldFacts.pow_nonneg) in place of its local copies.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_0_9__FractionCore

namespace Numerical

open CircleOp
open scoped CircleOp

set_option linter.unusedSectionVars false

/-! ## 1. The three fused shapes (what one fma computes) -/

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

theorem fma_shape_corner (a b : R) : a ◯ b = a * b + (a + b) := by unfold circ; constructive_ring
theorem fma_shape_right (a b : R) : a ◯ b = a * (1 + b) + b := by unfold circ; constructive_ring
theorem fma_shape_left (a b : R) : a ◯ b = b * (1 + a) + a := by unfold circ; constructive_ring

/-! ## 2. Relative errors are circle-operation numbers -/

/-- Multiply two perturbed values: the relative errors combine by the circle operation. -/
theorem relerr_mul (x y d₁ d₂ : R) :
    (x * (1 + d₁)) * (y * (1 + d₂)) = x * y * (1 + (d₁ ◯ d₂)) := by
  have h := slope_of_circ_equal_product_of_slopes d₁ d₂; rw [h]; constructive_ring

/-- Three perturbed factors: the errors fold. -/
theorem relerr_mul3 (x y z d₁ d₂ d₃ : R) :
    (x * (1 + d₁)) * (y * (1 + d₂)) * (z * (1 + d₃)) = x * y * z * (1 + (d₁ ◯ d₂ ◯ d₃)) := by
  have h := slope_of_circ_equal_product_of_slopes (d₁ ◯ d₂) d₃; have h' := slope_of_circ_equal_product_of_slopes d₁ d₂; rw [h, h']; constructive_ring

/-- Higham's θₙ: the product of the factors (1 + δᵢ), minus 1, is the circle-operation fold. -/
theorem theta_is_fold (ds : List R) : prodL (ds.map (fun d => 1 + d)) - 1 = foldCirc ds := by
  have h := slope_of_circ_aggregate_equal_product_of_slopes ds; constructive_arith

/-- A chain of rounded products: each step's error δ multiplies in. -/
def chain : List R → R → R
  | [], p => p
  | d :: ds, p => chain ds (p * (1 + d))

theorem chain_eq (ds : List R) (p : R) : chain ds p = p * (1 + foldCirc ds) := by
  induction ds generalizing p with
  | nil => show p = p * (1 + 0); constructive_ring
  | cons d ds ih =>
    show chain ds (p * (1 + d)) = p * (1 + (d ◯ foldCirc ds))
    rw [ih, slope_of_circ_equal_product_of_slopes]; constructive_ring

/-- Perturbing a value moves a ◯ b by exactly h·(1 + b): the sensitivity is the other lift. -/
theorem circ_sensitivity (a b h : R) : ((a + h) ◯ b) - (a ◯ b) = h * (1 + b) := by
  unfold circ; constructive_ring

/-- Newton's step for the inverse, without division. -/
def newton (u v : R) : R := v ◯ (-(u ◯ v))

/-- The residual squares (with a sign): the corner e·e is all that is left. -/
theorem newton_residual (u v : R) : u ◯ newton u v = -((u ◯ v) * (u ◯ v)) := by
  unfold newton circ; constructive_ring

/-- n Newton steps. -/
def newtonIter (u : R) : Nat → R → R
  | 0, v => v
  | n + 1, v => newtonIter u n (newton u v)

/-- After n steps the residual is −(−e₀)^(2ⁿ): quadratic convergence, digits double. -/
theorem newton_iter_residual (u : R) : ∀ (n : Nat) (v : R),
    u ◯ newtonIter u n v = -(pw (-(u ◯ v)) (2 ^ n))
  | 0, v => by simp only [newtonIter, Nat.pow_zero, pw]; constructive_ring
  | n + 1, v => by
    simp only [newtonIter]
    rw [newton_iter_residual u n (newton u v), newton_residual, Nat.pow_succ, pw_mul]
    generalize u ◯ v = e
    have h1 : -(-(e * e)) = (-e) * (-e) := by constructive_ring
    rw [h1, pw_mul_base]
    simp only [pw]; constructive_ring

/-- At the exact inverse the residual is 0 and Newton stands still. -/
theorem newton_fixed (u v : R) (h : u ◯ v = 0) : newton u v = v := by
  unfold newton; rw [h, show -(0 : R) = 0 by constructive_ring, circ_zero]

/-- Goldschmidt's factors: (−e) ◯ e ◯ e² ◯ e⁴ ◯ … -/
def gold (e : R) : Nat → R
  | 0 => -e
  | n + 1 => gold e n ◯ pw e (2 ^ n)

theorem gold_eq (e : R) : ∀ n, gold e n = -(pw e (2 ^ n))
  | 0 => by simp only [gold, Nat.pow_zero, pw]; constructive_ring
  | n + 1 => by
    simp only [gold]; rw [gold_eq e n, Nat.pow_succ, pw_mul]
    generalize pw e (2 ^ n) = y
    unfold circ; simp only [pw]; constructive_ring

/-- In the lift: (1 − e)(1 + e)(1 + e²)…(1 + e^(2^(n−1))) = 1 − e^(2ⁿ). -/
theorem gold_lift (e : R) (n : Nat) : 1 + gold e n = 1 - pw e (2 ^ n) := by
  rw [gold_eq]; constructive_ring

/-! ## 3. Horner: a chain of circle operations is a chain of fma steps -/

/-- Left-to-right fold with one Horner/fma step per entry: acc ↦ acc·(1 + b) + b. -/
def hornerCirc : R → List R → R
  | acc, [] => acc
  | acc, b :: bs => hornerCirc (acc * (1 + b) + b) bs

theorem hornerCirc_eq (acc : R) (bs : List R) : hornerCirc acc bs = acc ◯ foldCirc bs := by
  induction bs generalizing acc with
  | nil => simp only [hornerCirc, foldCirc]; rw [circ_zero]
  | cons b bs ih =>
    simp only [hornerCirc, foldCirc]; rw [ih]; unfold circ; constructive_ring

/-- Starting from 0, the n Horner steps give the whole cube: every corner product once. -/
theorem horner_cube (bs : List R) : 1 + hornerCirc 0 bs = sumL ((groups bs).map prodL) := by
  rw [hornerCirc_eq, zero_circ, one_add_foldCirc_eq_corners]

/-- Ordinary Horner evaluation, coefficients from the top. -/
def horner (x : R) : List R → R
  | [] => 0
  | c :: cs => c + x * horner x cs

/-- Combining with the same b n times by the circle operation is Horner on the polynomial b(1 + y + … + yⁿ⁻¹), y = 1 + b. -/
theorem composition_power_equal_nested_polynomial_evaluation (b : R) : ∀ n, mpow b n = horner (1 + b) (List.replicate n b)
  | 0 => rfl
  | n + 1 => by
    simp only [mpow, List.replicate, horner]
    rw [← composition_power_equal_nested_polynomial_evaluation b n, fma_shape_left]; constructive_ring

/-- Powers by squaring: a^(◯2n) = a^(◯n) ◯ a^(◯n). -/
theorem mpow_double (a : R) (n : Nat) : mpow a (2 * n) = mpow a n ◯ mpow a n := by
  rw [Nat.two_mul, mpow_add]

end Ring

/-! ## 4. Quotients, conditioning and Sterbenz's window (fields, ordered Moves.Fraction) -/

section Field
variable {K : Type} [Lean.Grind.Field K]

/-- Divide two perturbed values: the relative errors mult-subtract (Fisher's rule). -/
theorem relerr_div (x y d₁ d₂ : K) (hy : y ≠ 0) (h₂ : 1 + d₂ ≠ 0) :
    (x * (1 + d₁)) / (y * (1 + d₂)) = (x / y) * (1 + msub d₁ d₂) := by
  unfold msub; constructive_arith

/-- The way back from the lift: a relative rounding η of 1 + a becomes η·(1 + a)/a in a. -/
theorem lift_amplifier (a η : K) (ha : a ≠ 0) :
    ((1 + a) * (1 + η) - 1 - a) / a = η * ((1 + a) / a) := by
  have : a / a = 1 := by constructive_arith
  constructive_arith

/-- The inverse's exact sensitivity: only 1 + u near 0 (the wall) makes it large. -/
theorem inverse_sensitivity (u h : K) (h1 : 1 + u ≠ 0) (h2 : 1 + u + h ≠ 0) :
    circInv (u + h) - circInv u = -h / ((1 + u) * (1 + u + h)) := by
  unfold circInv; constructive_arith

/-- The fused inverse undoes the lift's reciprocal: 1 + inv u = 1/(1 + u). -/
theorem inverse_lift (u : K) (h : 1 + u ≠ 0) : (1 + circInv u) * (1 + u) = 1 := by
  unfold circInv; constructive_arith

end Field

-- `sq_nonneg_rat`: same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

theorem nonneg_of_mul_pos {x y : Moves.Fraction} (hy : 0 < y) (h : 0 ≤ x * y) : 0 ≤ x := by
  rcases (OrderedFieldFacts.le_total : (0:Moves.Fraction) ≤ x ∨ x ≤ 0) with hx | hx
  · exact hx
  · rcases OrderedFieldFacts.lt_or_eq_of_le hx with hlt | heq
    · have : 0 < (-x) * y := OrderedFieldFacts.mul_pos (by constructive_linarith) hy
      constructive_linarith
    · constructive_linarith

/-- Sterbenz's window, part 1: for 0 ≤ a ≤ 1 (lift in [1, 2]) the inverse b lies in [−2a, −a/2],
    so a + b is computed exactly in floating point. -/
theorem sterbenz_window_pos {a b : Moves.Fraction} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hb : b * (1 + a) = -a) :
    -2 * a ≤ b ∧ 2 * b ≤ -a := by
  have hp : (0:Moves.Fraction) < 1 + a := by constructive_linarith
  constructor
  · have : 0 ≤ (b + 2 * a) * (1 + a) := by
      have e : (b + 2 * a) * (1 + a) = a + 2 * (a * a) := by constructive_linarith
      rw [e]; have := OrderedFieldFacts.mul_nonneg h0 h0; constructive_linarith
    have := nonneg_of_mul_pos hp this; constructive_linarith
  · have : 0 ≤ (-a - 2 * b) * (1 + a) := by
      have e : (-a - 2 * b) * (1 + a) = a * (1 - a) := by constructive_linarith
      rw [e]; exact OrderedFieldFacts.mul_nonneg h0 (by constructive_linarith)
    have := nonneg_of_mul_pos hp this; constructive_linarith

/-- Sterbenz's window, part 2: for −1/2 ≤ a ≤ 0 (lift in [1/2, 1]) the inverse b lies in
    [−a/2, −2a]. -/
theorem sterbenz_window_neg {a b : Moves.Fraction} (h0 : a ≤ 0) (h1 : -1 ≤ 2 * a) (hb : b * (1 + a) = -a) :
    -a ≤ 2 * b ∧ b ≤ -2 * a := by
  have hp : (0:Moves.Fraction) < 1 + a := by constructive_linarith
  constructor
  · have : 0 ≤ (2 * b + a) * (1 + a) := by
      have e : (2 * b + a) * (1 + a) = (-a) * (1 - a) := by constructive_linarith
      rw [e]; exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    have := nonneg_of_mul_pos hp this; constructive_linarith
  · have : 0 ≤ (-2 * a - b) * (1 + a) := by
      have e : (-2 * a - b) * (1 + a) = (-a) * (1 + 2 * a) := by constructive_linarith
      rw [e]; exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    have := nonneg_of_mul_pos hp this; constructive_linarith

/-! ## 5. Error bounds: θₙ stays inside ±((1+u)ⁿ − 1), and (1+u)ⁿ − 1 ≤ nu/(1 − nu) -/

-- `circ_bound` (|a| ≤ u and |t| ≤ M give |a ◯ t| ≤ u ◯ M (the corner of the bounds bounds the corner)): same statement as `ComplexAnalysis.corner_bound`, kept there (one proof per fact, Dec 17, 2026).

theorem mpow_nonneg {u : Moves.Fraction} (hu : 0 ≤ u) : ∀ n, 0 ≤ mpow u n := by
  intro n
  rw [← wpow_one, ← aggregate_replicate_eq_wpow]
  refine Moves.aggregate_property_of_any_operation (fun a : Moves.Fraction => 0 ≤ a) OrderedFieldFacts.le_refl (fun a b ha hb => ?_) _
    fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact hu
  rw [circK_one]; unfold circ
  have := OrderedFieldFacts.mul_nonneg ha hb; constructive_linarith

/-- Higham's Lemma 3.1 in circle-operation form: n step errors of size at most u fold to at most
    (1 + u)ⁿ − 1 = u^(◯n). -/
theorem theta_bound {u : Moves.Fraction} (hu : 0 ≤ u) : ∀ (ds : List Moves.Fraction), (∀ d ∈ ds, -u ≤ d ∧ d ≤ u) →
    -(mpow u ds.length) ≤ foldCirc ds ∧ foldCirc ds ≤ mpow u ds.length := by
  intro ds h
  have c := Moves.yield_aggregate_relation_by_stepwise_relation ComplexAnalysis.within (fun d => d) (fun _ => u) ds h
  rw [List.map_id', List.map_const', aggregate_replicate_eq_wpow, wpow_one, aggregate_one_eq_foldCirc] at c; exact c

-- `pow_nonneg_rat`: same statement as `OrderedFieldFacts.pow_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- (1 + u)ⁿ(1 − nu) ≤ 1 for u ≥ 0: the γₙ bound without division. -/
theorem gamma_lift {u : Moves.Fraction} (hu : 0 ≤ u) : ∀ n : Nat, (1 + u) ^ n * (1 - n * u) ≤ 1
  | 0 => by rw [OrderedFieldFacts.pow_zero]; constructive_arith
  | n + 1 => by
    have ih := gamma_lift hu n
    have hp := OrderedFieldFacts.pow_nonneg (n := n) (by constructive_linarith : (0:Moves.Fraction) ≤ 1 + u)
    rw [OrderedFieldFacts.pow_succ]
    have hsq := OrderedFieldFacts.mul_nonneg hu hu
    have step : (1 + u) * (1 - ((n + 1 : Nat) : Moves.Fraction) * u) ≤ 1 - n * u := by
      have hn : (0:Moves.Fraction) ≤ (n : Moves.Fraction) := OrderedFieldFacts.natCast_nonneg
      have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.add_nonneg hn (by constructive_linarith : (0:Moves.Fraction) ≤ 1)) hsq
      rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]; constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left step hp
    constructive_linarith

/-- γₙ: u^(◯n)·(1 − nu) ≤ nu, i.e. (1 + u)ⁿ − 1 ≤ nu/(1 − nu) whenever nu < 1. -/
theorem gamma_bound {u : Moves.Fraction} (hu : 0 ≤ u) (n : Nat) : mpow u n * (1 - n * u) ≤ n * u := by
  have h := gamma_lift hu n
  rw [mpow_eq]; constructive_linarith

/-- Bernoulli: compounding never loses to simple interest, a^(◯n) ≥ n·a for a ≥ −1. The operation-power reading of
    Bernoulli's inequality, `FractionCore.bernoulli` (page 0.9), through a^(◯n) = (1 + a)ⁿ − 1 (one proof per fact,
    Dec 20, 2026). -/
theorem bernoulli {a : Moves.Fraction} (ha : -1 ≤ a) (n : Nat) : (n : Moves.Fraction) * a ≤ mpow a n := by
  have h := FractionCore.bernoulli a ha n
  rw [mpow_eq]; constructive_linarith

end Numerical
