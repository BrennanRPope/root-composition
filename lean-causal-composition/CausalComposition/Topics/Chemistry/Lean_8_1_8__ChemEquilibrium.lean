/-
  Chemistry 8, equilibrium and mass action
  ========================================

  Companion page and checks: ../index.html, ../checks.py (12 checks).
  Core Lean 4.37.0-rc1, no mathlib, no `sorry`.

  Two binding sites with interaction factor ω: P − 1 = a ◯[ω] b.
  A symmetric diacid has ω = 4·10^(−ΔpKa).
  For two equal sites the binding polynomial 1 + 2x + ωx² has real zeros
  exactly when ω ≤ 1 (discriminant 4 − 4ω), so positive cooperativity and
  zeros off the real axis begin together at the circle-operation setting (called mult-add setting before 1.0) ω = 1.
  Folding the dial over n sites gives 1 + ((1 + kx)^n − 1)/k, the MWC model
  with binding only to the relaxed state and L = k − 1.

  LIBRARY NOTE: the local infix for circ was replaced by Base's scoped ◯ (`open scoped CircleOp`) in the 1.0 rename.
  Merged unchanged at Topics/Chemistry/Lean_8_1_8__ChemEquilibrium; it now uses Base's ◯. No exact twins;
  the Moves.Fraction helper sq_nonneg_rat stays local like the other topics' Moves.Fraction helpers.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ChemEquilibrium
open CircleOp

open scoped CircleOp

/-- Two-site binding polynomial minus one is the dial. -/
theorem binding_dial (a b ω : Moves.Fraction) : (1 + a + b + ω * a * b) - 1 = circK ω a b := by
  rw [circK_def]; constructive_ring

/-- Symmetric diacid, association form: β₁ = 2K, β₂ = ωK², so β₂·4 = ω·β₁². -/
theorem diacid_gap (K ω : Moves.Fraction) : (ω * K * K) * 4 = ω * ((2 * K) * (2 * K)) := by constructive_ring

/-- Two equal sites: discriminant of ωx² + 2x + 1 is 4(1 − ω). -/
theorem two_site_disc (ω : Moves.Fraction) : 2 * 2 - 4 * ω * 1 = 4 * (1 - ω) := by constructive_ring

/-- If ω ≤ 1 the polynomial factors over the reals in principle; for ω > 1 there is no
    real (here: rational) zero, since ω(ωx² + 2x + 1) = (ωx + 1)² + (ω − 1). -/
theorem two_site_square (ω x : Moves.Fraction) : ω * (ω * x * x + 2 * x + 1) = (ω * x + 1) * (ω * x + 1) + (ω - 1) := by
  constructive_ring

-- `sq_nonneg_rat`: same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- Cooperative pairs (ω > 1) have no real binding zero. -/
theorem cooperative_no_real_zero (ω x : Moves.Fraction) (h : 1 < ω) : ω * x * x + 2 * x + 1 ≠ 0 := by
  intro h0
  have e := two_site_square ω x
  have s := OrderedFieldFacts.mul_self_nonneg (ω * x + 1)
  rw [h0] at e
  constructive_linarith

/-- Independent pair (ω = 1): the polynomial is (1 + x)², a double zero at x = −1. -/
theorem independent_double_zero (x : Moves.Fraction) : 1 * x * x + 2 * x + 1 = (1 + x) * (1 + x) := by constructive_ring

-- `fold_lift` (The dial folded over n copies of x): same statement as `CircleOp.ReflectionPositivity.slices_lift`, kept there (one proof per fact, Dec 17, 2026).

/-- MWC with exclusive binding: k·(1 + fold) = (k − 1) + (1 + kx)^n, i.e. L = k − 1. -/
theorem fold_is_mwc (k x : Moves.Fraction) (n : Nat) : k * (1 + wpow k x n) = (k - 1) + (1 + k * x) ^ n := by
  rw [← slope_of_circK_power_equal_power_of_slope]; constructive_ring

/-- Four sites: the fold's coefficients 4, 6k, 4k², k³ (j ligands carry k^(j−1)). -/
theorem four_site_coeffs (k x : Moves.Fraction) :
    1 + k * (4 * x + 6 * k * x * x + 4 * k * k * x * x * x + k * k * k * x * x * x * x) = (1 + k * x) ^ 4 := by
  simp only [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero]; constructive_ring

/-- Mass action: activities multiply into Q, so log Q adds; here Q for N₂ + 3H₂ ⇌ 2NH₃
    scales as p⁻² when every partial pressure is multiplied by p. -/
theorem haber_pressure (a b c p : Moves.Fraction) (hp : p ≠ 0) (hb : b ≠ 0) (ha : a ≠ 0) :
    (p * c) * (p * c) / ((p * a) * ((p * b) * (p * b) * (p * b))) * (p * p) = c * c / (a * (b * b * b)) := by
  constructive_arith

end ChemEquilibrium
