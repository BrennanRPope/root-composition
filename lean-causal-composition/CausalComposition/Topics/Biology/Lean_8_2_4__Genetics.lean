/-
  Fused Hyperoperation Algebra: genetics and heredity.
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports FusedAlgebra.Lean_0_1__Base only.
  Intended library path: CausalComposition/Topics/Biology/Lean_8_2_4__Genetics.lean

  1. Linkage without interference (Haldane): recombination fractions of adjacent intervals
     combine by the dial at k = −2, and the wall −1/k = 1/2 is "unlinked".
  2. Interference with coincidence c is the dial at k = −2c (bookkeeping identity).
  3. Lens laws (a + b + k·ab)/(1 − q·ab) keep r = 1/2 absorbing exactly on the line
     2k + q = −4; Haldane is (−2, 0) and Kosambi (0, −4). Kosambi is plain ◯ after w = 2R/(1−R).
  4. Gene–environment risk: excess risks combine on the dial; k = 0 additive, k = 1
     multiplicative, and the interaction contrast RERI is k·ERR₁·ERR₂.
  LIBRARY NOTE: first compiled in the shared library. 3 exact twins removed (star_def,
  risk_multiplicative, affected_children); each is marked where it stood. No proof step or
  statement changed.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Genetics
open CircleOp

set_option linter.unusedSectionVars false

open scoped CircleOp

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

-- LIBRARY: star_def was an exact twin of ShapeDependencies.circ_needs_add_and_mul and is removed.

/-! ## 1. Haldane -/

/-- No interference: r₁₂ = r₁ + r₂ − 2r₁r₂, the dial at k = −2. -/
theorem haldane (r₁ r₂ : R) : r₁ + r₂ - 2 * r₁ * r₂ = circK (-2) r₁ r₂ := by unfold circK; constructive_ring

/-- The lift of dial −2 is 1 − 2r, so 1 − 2r multiplies along the chromosome. -/
theorem haldane_lift (r₁ r₂ : R) : 1 - 2 * circK (-2) r₁ r₂ = (1 - 2 * r₁) * (1 - 2 * r₂) :=
  one_sub_mul_circK_neg 2 r₁ r₂

/-- In the coordinate u = −2r Haldane is the plain circle operation (called mult-add before 1.0). -/
theorem haldane_star (r₁ r₂ : R) : -2 * circK (-2) r₁ r₂ = (-2 * r₁) ◯ (-2 * r₂) := circK_scale (-2) r₁ r₂

/-- Three intervals: the lift is a product of three factors. -/
theorem haldane_three (r₁ r₂ r₃ : R) :
    1 - 2 * circK (-2) (circK (-2) r₁ r₂) r₃ = (1 - 2 * r₁) * (1 - 2 * r₂) * (1 - 2 * r₃) := by
  rw [haldane_lift, haldane_lift]

/-! ## 2. Interference -/

/-- With double-recombinant frequency d₁₂ = c·r₁·r₂, the outer recombination fraction is the
    dial at k = −2c. -/
theorem interference (c r₁ r₂ : R) : r₁ + r₂ - 2 * (c * r₁ * r₂) = circK (-2 * c) r₁ r₂ := by
  unfold circK; constructive_ring

/-- Complete interference (c = 0) is plain addition of map lengths. -/
theorem complete_interference (r₁ r₂ : R) : circK (-2 * 0) r₁ r₂ = r₁ + r₂ := by unfold circK; constructive_ring

/-! ## 4. Gene–environment risk -/

/-- The interaction contrast (RERI) is the dial times the two excess risks. -/
theorem reri (k e₁ e₂ : R) : circK k e₁ e₂ - e₁ - e₂ = k * (e₁ * e₂) := by unfold circK; constructive_ring

-- LIBRARY: risk_multiplicative (k = 1: relative risks multiply) was an exact twin of LeeYang.edge_gas_free and is removed.

-- `risk_additive` (k = 0): same statement as `CircleOp.circK_weight_zero`, kept there (one proof per fact, Dec 17, 2026).

-- LIBRARY: affected_children (Children of two carriers: at least one affected among n is wpow(−1, 1/4, n), stated for any per-child risk p) was an exact twin of Metabolism.limitation_pow and is removed.

end Ring

section Field
variable {K : Type} [Lean.Grind.Field K]

/-- **The wall is "unlinked".** An interval at r = 1/2 makes the combined pair unlinked,
    whatever the other interval is. -/
theorem haldane_unlinked (r : K) (h2 : (2 : K) ≠ 0) : circK (-2) r (1 / 2) = 1 / 2 := by
  have hk : (-2 : K) ≠ 0 := by intro e; apply h2; constructive_arith
  have e : (1 : K) / 2 = -1 / -2 := by constructive_arith
  rw [e, circK_wall (-2) r hk]

/-- **Unlinked absorbs exactly on the line 2k + q = −4.** -/
theorem composeOnTwoDials_one_div_two_eq_one_div_two (k q a : K) (two_nonzero : (2 : K) ≠ 0) (on_line : 2 * k + q = -4)
    (bottom_nonzero : 1 - q * a * (1 / 2) ≠ 0) : composeOnTwoDials k q a (1 / 2) = 1 / 2 := by
  simp only [composeOnTwoDials_eq_div]
  have hq : q = -4 - 2 * k := by constructive_arith
  subst hq
  constructive_arith

/-- Haldane's rule has no second dial: (−2, 0) is the operation on dial −2. -/
theorem composeOnTwoDials_neg_two_zero_eq_circK (a b : K) : composeOnTwoDials (-2) 0 a b = circK (-2) a b :=
  composeOnTwoDials_zero_eq_circK (-2) a b

/-- Kosambi's addition rule composes on the dials (0, −4). -/
theorem composeOnTwoDials_zero_neg_four_eq_add_div (a b : K) : composeOnTwoDials 0 (-4) a b = (a + b) / (1 + 4 * a * b) := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- **Kosambi is plain ◯ after a change of variable.** With R = 2r and
    R₁₂ = (R₁ + R₂)/(1 + R₁R₂), the quantity 1 + w = (1 + R)/(1 − R) multiplies. -/
theorem kosambi_lift (R₁ R₂ : K) (hd : 1 + R₁ * R₂ ≠ 0) :
    (1 + (R₁ + R₂) / (1 + R₁ * R₂)) * ((1 - R₁) * (1 - R₂)) =
      (1 - (R₁ + R₂) / (1 + R₁ * R₂)) * ((1 + R₁) * (1 + R₂)) := by
  have e1 : 1 + (R₁ + R₂) / (1 + R₁ * R₂) = (1 + R₁) * (1 + R₂) / (1 + R₁ * R₂) := by constructive_arith
  have e2 : 1 - (R₁ + R₂) / (1 + R₁ * R₂) = (1 - R₁) * (1 - R₂) / (1 + R₁ * R₂) := by constructive_arith
  rw [e1, e2]; constructive_arith

end Field

end Genetics
