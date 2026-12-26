/-
  4.4.29.16 The net as springs: the exact pieces
  ==============================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_16__slack-and-springs/README.md and its
  checks.py. Core Lean only (no mathlib), no `sorry`. Imports Base only.

    1. Stretches compose by the operation. Stretch a spring by the ratio 1 + k·a, then stretch the result by 1 + k·b: the
       total ratio is 1 + k·(a ∘ b) (`stretches_compose`, which is Base's `slope_of_circK_equal_product_of_slopes` read for springs). So the
       law at k = 1 is how engineering strains combine; its flat coordinate is Hencky's log strain (known, 1928).
    2. A coil spring's stiffness is its wire's twist stiffness: k·R²·L = G·J with L = 2πRn, 32J = πd⁴ and D = 2R
       give 8·D³·n·k = G·d⁴, the textbook coil-spring law, multiplied through by π (`helix_stiffness`). Stretching
       the coil twists the wire.
    3. A cubic net with equal springs to its 6 nearest and 12 face-diagonal neighbours is elastically isotropic:
       C₁₁ − C₁₂ = 2·C₄₄ exactly when the two spring constants are equal (`cubic_net_isotropic`), with
       C₁₁ = k₁ + 2k₂ and C₁₂ = C₄₄ = k₂ (central springs).
    4. The frame-dragging pattern 3(J·r̂)r̂ − J: along the turn's axis it is 2J, at the equator −J
       (`drag_axis`, `drag_equator`). That is the Lense–Thirring pattern, and the spring net's checks match it.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Springs
open CircleOp Lean.Grind

theorem stretches_compose {R : Type} [CommSemiring R] (k a b : R) :
    (1 + k * a) * (1 + k * b) = 1 + k * circK k a b := (slope_of_circK_equal_product_of_slopes k a b).symm

section Ring
variable {R : Type} [CommRing R]

theorem helix_stiffness (G J k Rr L p d n D : R) (hD : D = 2 * Rr) (hL : L = 2 * p * Rr * n)
    (hJ : 32 * J = p * d ^ 4) (hk : k * Rr ^ 2 * L = G * J) :
    p * (8 * D ^ 3 * n * k) = p * (G * d ^ 4) := by
  subst hD hL
  calc p * (8 * (2 * Rr) ^ 3 * n * k) = 32 * (k * Rr ^ 2 * (2 * p * Rr * n)) := by constructive_ring
    _ = 32 * (G * J) := by rw [hk]
    _ = G * (32 * J) := by constructive_ring
    _ = G * (p * d ^ 4) := by rw [hJ]
    _ = p * (G * d ^ 4) := by constructive_ring

theorem cubic_net_isotropic (k1 k2 : R) : (k1 + 2 * k2) - k2 = 2 * k2 ↔ k1 = k2 := by
  constructor
  · intro h; constructive_arith
  · intro h; subst h; constructive_ring

/-- 3(J·r̂)r̂ − J for J along z, as the z component, with z the third component of the unit direction r̂. -/
def dragZ (j z : R) : R := 3 * (j * z) * z - j

theorem drag_axis (j : R) : dragZ j 1 = 2 * j := by unfold dragZ; constructive_ring
theorem drag_equator (j : R) : dragZ j 0 = -j := by unfold dragZ; constructive_ring

end Ring
end Springs
