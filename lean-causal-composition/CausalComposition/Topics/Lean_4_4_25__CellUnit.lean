/-
  4.4.25 One cell of the log as a unit
  ====================================

  Companion: topics/4__gravity/4_4__time-study/4_4_25__cell-unit/README.md, checks.py and
  figures.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `grind` does the ring
  arithmetic; `decide` does the small integer grid.

  Brennan (Dec 1, 2026): "Should we have a length unit in the law?", then, on testing whether
  one cell of the self-writing log could be that unit: "Agreed. And yes", and "I think the
  length might be a spacetime quantity. Not just a space quantity." What is proved here:

    1. A boost keeps a cell's spacetime size (`patch_kept`): in light-line coordinates u, v the
       size of a patch is u·v, and a boost multiplies u by m and v by w with m·w = 1. So the
       product stays while the shape changes: the cell is a unit of spacetime, not of space.
    2. With two space directions the grid's signal fills a diamond, not a circle. In the integer
       form of the 2-D log (φ = 2^t ψ, φ(t+1) = sum of the 4 neighbours − 4 φ(t−1)) started from
       one disturbed cell, six ticks later the signal has reached (6, 0) (`reach_axis`), six
       cells along an axis, while long-wave light covers only 6/√2 ≈ 4.24; along the diagonal
       it reaches (3, 3) (`reach_diag`), exactly at the light circle, and no further (`stop_diag`).

  What is not proved here: that the 1+1 log is dispersionless (its exact solution is
  `GrownHelix.waves_solve`), the counting in causal diamonds, the speed of each wavelength by
  direction, the black-hole bound and the Planck size (all checked numerically in checks.py).
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CellUnit

open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- A boost keeps a patch's spacetime size: if the boost scales the two light-line extents u and
v by m and w with m·w = 1, the size u·v is unchanged. -/
theorem patch_kept (m w u v : R) (h : m * w = 1) : (m * u) * (w * v) = u * v := by
  have : (m * u) * (w * v) = (m * w) * (u * v) := by constructive_ring
  rw [this, h]; constructive_ring

/-- The integer 2-D log from one disturbed cell: φ(0) = 0, φ(1) = a single 1 at the origin,
φ(t+2) = (sum of the four neighbours of φ(t+1)) − 4·φ(t). This is 2^t times the log at its
stability edge, ψ(t+1) + ψ(t−1) = (sum of the four neighbours of ψ(t))/2. -/
def field : Nat → Int → Int → Int
  | 0, _, _ => 0
  | 1, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | t + 2, i, j =>
      field (t + 1) (i + 1) j + field (t + 1) (i - 1) j + field (t + 1) i (j + 1)
        + field (t + 1) i (j - 1) - 4 * field t i j

set_option maxRecDepth 20000 in
/-- Six ticks after the start the signal is six cells along an axis, √2 times as far as
long-wave light (6/√2 ≈ 4.24 cells). -/
theorem reach_axis : field 7 6 0 = 1 := by decide

set_option maxRecDepth 20000 in
/-- Along the diagonal it reaches (3, 3), at distance 3√2 ≈ 4.24: exactly the light circle. -/
theorem reach_diag : field 7 3 3 = 20 := by decide

set_option maxRecDepth 20000 in
/-- And no further along the diagonal: nothing at (4, 4). -/
theorem stop_diag : field 7 4 4 = 0 := by decide

end CellUnit
