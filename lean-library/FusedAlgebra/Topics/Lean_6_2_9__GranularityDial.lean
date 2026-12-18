/-
  6.2.9 The granularity dial: Navier–Stokes and the graphics fluid as one system
  ================================================================================

  Companion: topics/6__big-problems/6_2_9__granularity-dial/README.md, grain.py, checks.py.
  Core Lean only (no mathlib), no `sorry`. `grind` does the ring arithmetic.

  Brennan (Dec 1, 2026, voice call): "build a bridge between the actual Navier Stokes equations and this
  graphics program abstraction over it and see if there's a way to have a granularity dial over the whole
  system." The graphics fluid read here is Stam's stable fluids (1999). Its one coarse step is reading the old
  field between grid points by linear interpolation. What is proved, over any commutative ring:

    1. `interp_parabola`: reading a parabola f(y) = c y² + d y + e a fraction a of the way between two grid
       points h apart gives the true value plus exactly a(1 − a)h²·c, which is a(1 − a)h²/2 times f″. That
       surplus is the grain's own diffusion: a step of heat flow of size a(1 − a)h²/2.
    2. `interp_line`: on a straight line the read is exact (the grain adds nothing to y = mx + b).
    3. `kernel_mean`, `kernel_spread`: two reads in a row (fractions a, then b) spread a point into the
       kernel ((1 − a)(1 − b), a(1 − b) + (1 − a)b, ab) at offsets 0, 1, 2: its mean is a + b and its spread
       (variance) is a(1 − a) + b(1 − b). Spreads add plainly, the operation at k = 0, so the grain's diffusion
       piles up step after step like a viscosity.
    4. `retention_compose`: what one step keeps of a wave is a fraction 1 − d; two steps keep the product,
       and the lost parts compose by the operation at k = −1: (1 − d₁)(1 − d₂) = 1 − (d₁ ∘₋₁ d₂).

  What is not proved here: that Stam's whole solver is Navier–Stokes at a larger viscosity ν + C·h (checked
  numerically in checks.py on Burgers' equation, against the exact Cole–Hopf solution), the 2D runs, the chart
  births and the reversal test. Those are numerical.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace GranularityDial

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- Reading a parabola between grid points overshoots by exactly a(1 − a)h²c: the grain's diffusion. -/
theorem interp_parabola (c d e x h a : R) :
    (1 - a) * (c * x * x + d * x + e) + a * (c * (x + h) * (x + h) + d * (x + h) + e)
      = c * (x + a * h) * (x + a * h) + d * (x + a * h) + e + a * (1 - a) * (h * h) * c := by
  constructive_ring

/-- On a straight line y = m x + b the read is exact. -/
theorem interp_line (m b x h a : R) :
    (1 - a) * (m * x + b) + a * (m * (x + h) + b) = m * (x + a * h) + b := by
  constructive_ring

/-- Two reads in a row: the weights add to one. -/
theorem kernel_total (a b : R) :
    (1 - a) * (1 - b) + (a * (1 - b) + (1 - a) * b) + a * b = 1 := by
  constructive_ring

/-- Two reads in a row: the kernel's mean offset is a + b. -/
theorem kernel_mean (a b : R) :
    (a * (1 - b) + (1 - a) * b) * 1 + a * b * 2 = a + b := by
  constructive_ring

/-- Two reads in a row: the kernel's spread is a(1 − a) + b(1 − b); spreads add plainly. -/
theorem kernel_spread (a b : R) :
    (a * (1 - b) + (1 - a) * b) * 1 + a * b * 4 - (a + b) * (a + b) = a * (1 - a) + b * (1 - b) := by
  constructive_ring

/-- What survives multiplies; what is lost composes by the operation at k = −1. -/
theorem retention_compose (d₁ d₂ : R) : (1 - d₁) * (1 - d₂) = 1 - circK (-1) d₁ d₂ := by
  unfold circK; constructive_ring

end GranularityDial
