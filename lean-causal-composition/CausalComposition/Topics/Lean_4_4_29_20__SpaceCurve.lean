/-
  4.4.29.20 Does space curve from the axioms alone? The exact pieces
  ===================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_20__does-space-curve/README.md and its
  checks.py. Core Lean only (no mathlib), no `sorry`.

  Everything is in Fourier form (one wave of wave vector k, so a slope ∂ᵢ becomes a factor kᵢ), over any commutative
  ring. Proved:
    1. if the net's lengths change only because its points moved, by u, the change of length is the strain
       hᵢⱼ = kᵢuⱼ + kⱼuᵢ, and its curvature (the linearised Riemann tensor) is zero in every component: moving points
       never curves space (`strain_flat`; Saint-Venant, 1864);
    2. so no displacement gives the stretch general relativity needs, hᵢⱼ = 2U·δᵢⱼ: if a strain had h₀₀ = h₁₁ = 2U and
       h₀₁ = 0, then 2U·(k₀² + k₁²) = 0 (`no_displacement_gives_gr`), while that metric's own curvature is
       −2U·(k₀² + k₁²) (`gr_space_curved`);
    3. the candidate rule, a cell's rest length is the inverse of its clock rate, survives the operation's lift: rates
       that multiply (the lift, axiom 1) carry lengths that multiply, and the product stays 1 (`reciprocal_composes`);
       the length is fixed by the rate (`length_fixed_by_rate`). To first order a rate 1 − U gives a length 1 + U,
       which is PPN γ = 1 (`first_order_stretch`).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SpaceCurve
open Lean.Grind

variable {R : Type} [CommRing R] {ι : Type}

/-- The change of length left by moving the points by u, for one wave k: hᵢⱼ = kᵢuⱼ + kⱼuᵢ. -/
def strain (k u : ι → R) (i j : ι) : R := k i * u j + k j * u i

/-- The linearised Riemann tensor of a small metric change h, for one wave k (up to the overall sign and the 1/2). -/
def riem (k : ι → R) (h : ι → ι → R) (i j m n : ι) : R :=
  k j * k m * h i n + k i * k n * h j m - k i * k m * h j n - k j * k n * h i m

/-- Moving the points never curves space: every component of the strain's curvature is zero. -/
theorem strain_flat (k u : ι → R) (i j m n : ι) : riem k (strain k u) i j m n = 0 := by
  simp only [riem, strain]
  constructive_arith

/-- The stretch general relativity needs, 2U in each direction (here on two axes), is curved:
    its 0101 curvature is −2U·(k₀² + k₁²). -/
theorem gr_space_curved (k0 k1 U : R) :
    k1 * k0 * 0 + k0 * k1 * 0 - k0 * k0 * (2 * U) - k1 * k1 * (2 * U) = -(2 * U * (k0 * k0 + k1 * k1)) := by
  constructive_arith

/-- No displacement gives that stretch: if a strain matched it on two axes, 2U·(k₀² + k₁²) would be zero. -/
theorem no_displacement_gives_gr (k0 k1 u0 u1 U : R)
    (h00 : k0 * u0 + k0 * u0 = 2 * U) (h11 : k1 * u1 + k1 * u1 = 2 * U) (h01 : k0 * u1 + k1 * u0 = 0) :
    2 * U * (k0 * k0 + k1 * k1) = 0 := by
  calc 2 * U * (k0 * k0 + k1 * k1) = k1 * k1 * (2 * U) + k0 * k0 * (2 * U) := by constructive_arith
    _ = k1 * k1 * (k0 * u0 + k0 * u0) + k0 * k0 * (k1 * u1 + k1 * u1) := by rw [h00, h11]
    _ = 2 * (k0 * k1) * (k0 * u1 + k1 * u0) := by constructive_arith
    _ = 0 := by rw [h01]; constructive_arith

/-- The candidate rule survives the lift: if each cell's length is the inverse of its rate, the composed cell's
    length (the product) is the inverse of the composed rate (the product). -/
theorem reciprocal_composes (r1 l1 r2 l2 : R) (h1 : r1 * l1 = 1) (h2 : r2 * l2 = 1) :
    (r1 * r2) * (l1 * l2) = 1 := by
  calc (r1 * r2) * (l1 * l2) = (r1 * l1) * (r2 * l2) := by constructive_arith
    _ = 1 := by rw [h1, h2]; constructive_arith

/-- The rate fixes the length: two lengths that both undo the same rate are equal. -/
theorem length_fixed_by_rate (r l l' : R) (h : r * l = 1) (h' : r * l' = 1) : l = l' := by
  calc l = l * 1 := by constructive_arith
    _ = l * (r * l') := by rw [h']
    _ = (r * l) * l' := by constructive_arith
    _ = l' := by rw [h]; constructive_arith

/-- To first order a rate 1 − U carries a length 1 + U: the product misses 1 only by U², so the stretch equals the
    slowing (PPN γ = 1). -/
theorem first_order_stretch (U : R) : (1 - U) * (1 + U) = 1 - U * U := by
  constructive_arith

end SpaceCurve

