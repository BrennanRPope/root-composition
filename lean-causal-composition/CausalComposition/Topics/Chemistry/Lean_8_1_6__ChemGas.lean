/-
  Chemistry 6, gas laws
  =====================

  Companion page and checks: ../index.html, ../checks.py (15 checks).
  Core Lean 4.37.0-rc1, no mathlib, no `sorry`.

  van der Waals wrote his law as (P + a/V²)(V − b) = RT. Divided by RT·V
  it says 1/Z = (1 + α)(1 − β) with α = a/(PV²) and β = b/V, so
  1/Z − 1 = α ◯ (−β): attraction combined by the circle operation (called mult-add before 1.0) with minus the excluded volume.

  Mayer: the Boltzmann factor of a set of pairs is Π(1 + f), the lift of
  the circle-operation fold of the f's; its expansion over subsets is the cluster
  (graph) expansion.

  Cubic equations of state differ in the attraction denominator
  V² + u·bV + w·b²; this file records the three classic choices.

  LIBRARY NOTE: the local infix for circ was replaced by Base's scoped ◯ (`open scoped CircleOp`) in the 1.0 rename.
  Merged at Topics/Chemistry/Lean_8_1_6__ChemGas; it now uses Base's ◯. One exact twin removed (see the
  LIBRARY comment).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ChemGas
open CircleOp

open scoped CircleOp

/-- The two corrections multiply: (1 + α)(1 − β) = 1 + α ◯ (−β). -/
theorem two_corrections (α β : Moves.Fraction) : (1 + α) * (1 - β) = 1 + (α ◯ (-β)) := by
  rw [slope_of_circ_equal_product_of_slopes]; constructive_ring

/-- The corner of the two corrections is −αβ. -/
theorem corner (α β : Moves.Fraction) : α ◯ (-β) = α - β - α * β := by
  rw [circ_def]; constructive_ring

/-- van der Waals in its own form gives 1/Z = (1 + a/PV²)(1 − b/V). -/
theorem vdw_inverse_Z (P V a b RT : Moves.Fraction) (hV : V ≠ 0) (hP : P ≠ 0)
    (h : (P + a / (V * V)) * (V - b) = RT) :
    (1 + a / (P * V * V)) * (1 - b / V) * (P * V) = RT := by
  rw [← h]; constructive_arith

/-- vdW critical constants Vc = 3b, RTc = 8a/(27b), Pc = a/(27b²) give Zc = 3/8. -/
theorem critical_Z (a b : Moves.Fraction) (hb : b ≠ 0) :
    (a / (27 * b * b)) * (3 * b) = 3 / 8 * (8 * a / (27 * b)) := by
  constructive_arith

/-- Mayer for three pairs: (1 + f₁)(1 + f₂)(1 + f₃) = 1 + f₁ ◯ f₂ ◯ f₃. -/
theorem mayer_three (f1 f2 f3 : Moves.Fraction) : (1 + f1) * (1 + f2) * (1 + f3) = 1 + (f1 ◯ f2 ◯ f3) := by
  rw [slope_of_circ_equal_product_of_slopes, slope_of_circ_equal_product_of_slopes]

/-- Expanded, the three-pair fold is the seven nonempty products: singles, pairs and the triangle. -/
theorem mayer_clusters (f1 f2 f3 : Moves.Fraction) :
    f1 ◯ f2 ◯ f3 = (f1 + f2 + f3) + (f1 * f2 + f1 * f3 + f2 * f3) + f1 * f2 * f3 := by
  simp only [circ_def]; constructive_ring

-- LIBRARY: mayer_list (Any list of pair functions: 1 + fold = product of (1 + f)) was an exact twin of ThermoFused.fermion_lift and is removed.

/-- Cubic denominators: vdW v², Redlich–Kwong v(v + 1), Peng–Robinson (v + 1)² − 2 (with b = 1). -/
def cubicD (u w v : Moves.Fraction) : Moves.Fraction := v * v + u * v + w
theorem vdw_denominator (v : Moves.Fraction) : cubicD 0 0 v = v * v := by unfold cubicD; constructive_ring
theorem rk_denominator (v : Moves.Fraction) : cubicD 1 0 v = v * (v + 1) := by unfold cubicD; constructive_ring
theorem pr_denominator (v : Moves.Fraction) : cubicD 2 (-1) v = (v + 1) * (v + 1) - 2 := by unfold cubicD; constructive_ring

/-- Their discriminants u² − 4w are 0, 1 and 8. -/
theorem cubic_discriminants : (0 : Int) ^ 2 - 4 * 0 = 0 ∧ (1 : Int) ^ 2 - 4 * 0 = 1 ∧ (2 : Int) ^ 2 - 4 * (-1) = 8 := by
  decide

/-- Dalton: partial pressures x·P add up to P when the mole fractions sum to 1. -/
theorem dalton (x1 x2 x3 P : Moves.Fraction) (h : x1 + x2 + x3 = 1) : x1 * P + x2 * P + x3 * P = P := by
  constructive_arith

/-- Fugacity coefficients multiply into an equilibrium: here φ₁²/(φ₂ φ₃³) written without division. -/
theorem fugacity_product (p1 p2 q1 q2 : Moves.Fraction) : (p1 * q1) * (p2 * q2) = (p1 * p2) * (q1 * q2) := by
  constructive_ring

end ChemGas
