/-
  Fused Hyperoperation Algebra: behaviour (learning, discounting, vigilance).
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports FusedAlgebra.Lean_0_1__Base only.
  Intended library path: CausalComposition/Topics/Biology/Lean_8_2_11__Behaviour.lean

  1. Rescorla–Wagner: V_n = λ·wpow(−1, αβ, n); training phases compose by the "or" law.
  2. Discounting, in the 'interest' u = 1/d − 1: hyperbolic u adds over split delays (dial 0),
     exponential u composes by ◯ (dial 1), and any family with 1 + κu multiplicative over
     delays composes by the dial κ. Splitting a hyperbolic delay raises 1/d by exactly k²D₁D₂.
  3. Many-eyes vigilance is wpow(−1, p, n).
  LIBRARY NOTE: first compiled in the shared library. 4 exact twins removed (star_def,
  rw_curve, exponential_split, many_eyes); each is marked where it stood. No proof step or
  statement changed. Later removed the same way: dial_split
  and dial_steps.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace Behaviour
open CircleOp

set_option linter.unusedSectionVars false

open scoped CircleOp

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

-- LIBRARY: star_def was an exact twin of ShapeDependencies.circ_needs_add_and_mul and is removed.

/-- One Rescorla–Wagner step in units of λ: V ↦ V + a(1 − V) is V ◯₋₁ a. -/
theorem rw_step (a V : R) : V + a * (1 - V) = circK (-1) V a := by unfold circK; constructive_ring

-- LIBRARY: rw_curve (The learning curve after n trials) was an exact twin of CircleOp.wpow_neg_one and is removed.

/-- Two training phases compose by the "or" law. -/
theorem rw_phases (a : R) (m n : Nat) :
    wpow (-1) a (m + n) = circK (-1) (wpow (-1) a m) (wpow (-1) a n) := Moves.wpow_add_copies (-1) a m n

/-- Hyperbolic interest k·D adds over split delays: dial 0. -/
theorem hyperbolic_split (k D₁ D₂ : R) : circK 0 (k * D₁) (k * D₂) = k * (D₁ + D₂) := by
  unfold circK; constructive_ring

/-- **Subadditivity.** Discounting a hyperbolic delay in two pieces raises 1/d by k²D₁D₂. -/
theorem subadditive (k D₁ D₂ : R) :
    (1 + k * D₁) * (1 + k * D₂) - (1 + k * (D₁ + D₂)) = k * k * D₁ * D₂ := by constructive_ring

-- LIBRARY: exponential_split (Exponential interest composes by plain ◯: (1 + u₁)(1 + u₂) = 1 + (u₁ ◯ u₂)) was an exact twin of ChemQuantum.fragments_circ and is removed.

-- `dial_split` (dial-stationary discounting: if 1 + κu multiplies over split delays, u composes by ◯_κ): same statement as
-- `CircleOp.slope_of_circK_equal_product_of_slopes`, kept there (one proof per fact, Dec 26, 2026).

-- `dial_steps` (an integer-step version: n equal pieces of interest u compose to wpow(κ, u, n)): same statement as
-- `CircleOp.slope_of_circK_power_equal_power_of_slope`, kept there (one proof per fact, Dec 26, 2026).

-- LIBRARY: many_eyes (Many eyes: a group of n vigilant animals) was an exact twin of Metabolism.limitation_pow and is removed.

end Ring

section Field
variable {K : Type} [Lean.Grind.Field K]

/-- The hyperbolic discount factor is minus the circle inverse (called mult-add inverse before 1.0) of the interest. -/
theorem hyperbolic_factor (k D : K) (h : 1 + k * D ≠ 0) : 1 / (1 + k * D) = 1 + circInv (k * D) := by
  unfold circInv
  have i := Lean.Grind.Field.inv_mul_cancel h
  simp only [Lean.Grind.Field.div_eq_mul_inv]; constructive_arith

/-- Herrnstein's hyperbola r/(r + rₑ) is −inv(r/rₑ). -/
theorem herrnstein (r re : K) (hre : re ≠ 0) (h : r + re ≠ 0) :
    r / (r + re) = -circInv (r / re) := by
  unfold circInv
  constructive_field

end Field

end Behaviour
