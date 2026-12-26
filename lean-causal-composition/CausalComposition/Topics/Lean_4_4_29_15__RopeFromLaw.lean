/-
  4.4.29.15 What the operation gives the rope: the exact pieces, proved
  ===============================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_15__rope-from-operation/README.md and its
  checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.

  The suspect rope (4.4.29.13) unproven three pieces: a second coil, a turn on every link, and two stiffness
  values. What is proved here about where the first two come from:

    1. The link turn (the gauge principle, Weyl 1929). The operation composes by multiplying 1 + k·a (`slope_of_circK_equal_product_of_slopes`,
       Base). Let every point re-zero its own turn, multiplying its coil X by its own g. Comparing two
       neighbours then needs a link element L that re-zeros as g_x · L · g_y⁻¹: the comparison L·Y − X just
       picks up the factor g_x (`link_covariant`). Without a link the comparison Y − X is broken
       (`no_link_breaks`, a half turn at one point only).
    2. The second coil (the operation on quaternions, Hamilton 1843). Write a quaternion as a pair of the operation's
       coils, q = z₁ + z₂·j (Cayley–Dickson). A turn applied from the left turns both coils by the same
       amount (`left_turn_shared`): two coils with one shared turn and equal charge, which is the rope's
       structure. From the right, the second coil turns the other way (`right_turn_opposite`), the (1, −1)
       labelling. The width |z₁|² + |z₂|² is kept by a shared turn (`shared_turn_keeps_width`) and by the
       swap q ↦ q·j that exchanges the coils (`right_j_swaps`, `swap_keeps_width`): so a width cost made
       from the quaternion gives both coils the same stiffness. The rope's two different stiffness values are
       therefore not given by the operation; they stay unproven.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace RopeFromLaw

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. The link turn -/

section Gauge
variable {R : Type} [CommRing R]

/-- 1. Re-zeroing each point's turn: the link comparison picks up only the factor at the start. -/
theorem link_covariant (gx gy gyinv L X Y : R) (h : gyinv * gy = 1) :
    (gx * L * gyinv) * (gy * Y) - gx * X = gx * (L * Y - X) := by
  have e : (gx * L * gyinv) * (gy * Y) = gx * L * (gyinv * gy) * Y := by constructive_ring
  rw [e, h]; constructive_ring

end Gauge

/-- 1. Without a link, re-zeroing one point (a half turn, −1) breaks the comparison of two equal coils. -/
theorem no_link_breaks : ((-1 : Int) * 1 - 1 * 1) ≠ 1 * (1 - 1) := by decide

/-! ## 2. The second coil -/

section Quaternion
variable {C : Type} [CommRing C] (conj : C → C)

/-- A quaternion as a pair of coils, q = z₁ + z₂ j; Hamilton's product in Cayley–Dickson form. -/
def qmul (p q : C × C) : C × C := (p.1 * q.1 - p.2 * conj q.2, p.1 * q.2 + p.2 * conj q.1)

/-- The quaternion's width, |z₁|² + |z₂|². -/
def qnorm (q : C × C) : C := q.1 * conj q.1 + q.2 * conj q.2

/-- 2. A turn u from the left turns both coils by u: one shared turn, equal charge. -/
theorem left_turn_shared (u w₁ w₂ : C) : qmul conj (u, 0) (w₁, w₂) = (u * w₁, u * w₂) := by
  show (u * w₁ - 0 * conj w₂, u * w₂ + 0 * conj w₁) = (u * w₁, u * w₂)
  have h1 : u * w₁ - 0 * conj w₂ = u * w₁ := by constructive_ring
  have h2 : u * w₂ + 0 * conj w₁ = u * w₂ := by constructive_ring
  rw [h1, h2]

/-- 2. From the right, the second coil turns the other way: charges (1, −1). -/
theorem right_turn_opposite (z₁ z₂ u : C) (h0 : conj 0 = 0) :
    qmul conj (z₁, z₂) (u, 0) = (z₁ * u, z₂ * conj u) := by
  show (z₁ * u - z₂ * conj 0, z₁ * 0 + z₂ * conj u) = (z₁ * u, z₂ * conj u)
  rw [h0]
  have h1 : z₁ * u - z₂ * 0 = z₁ * u := by constructive_ring
  have h2 : z₁ * 0 + z₂ * conj u = z₂ * conj u := by constructive_ring
  rw [h1, h2]

/-- 2. A shared turn of unit width (u · ū = 1) keeps the quaternion's width. -/
theorem shared_turn_keeps_width (u w₁ w₂ : C) (hm : ∀ a b, conj (a * b) = conj a * conj b)
    (hu : u * conj u = 1) : qnorm conj (u * w₁, u * w₂) = qnorm conj (w₁, w₂) := by
  show u * w₁ * conj (u * w₁) + u * w₂ * conj (u * w₂) = w₁ * conj w₁ + w₂ * conj w₂
  rw [hm, hm]
  have e : u * w₁ * (conj u * conj w₁) + u * w₂ * (conj u * conj w₂)
      = (u * conj u) * (w₁ * conj w₁ + w₂ * conj w₂) := by constructive_ring
  rw [e, hu]; constructive_ring

/-- 2. Multiplying by j from the right swaps the two coils (with a sign). -/
theorem right_j_swaps (z₁ z₂ : C) (h0 : conj 0 = 0) (h1 : conj 1 = 1) :
    qmul conj (z₁, z₂) (0, 1) = (-z₂, z₁) := by
  show (z₁ * 0 - z₂ * conj 1, z₁ * 1 + z₂ * conj 0) = (-z₂, z₁)
  rw [h0, h1]
  have a : z₁ * 0 - z₂ * 1 = -z₂ := by constructive_ring
  have b : z₁ * 1 + z₂ * 0 = z₁ := by constructive_ring
  rw [a, b]

/-- 2. The swap keeps the width: a width cost from the quaternion can't tell the two coils apart. -/
theorem swap_keeps_width (z₁ z₂ : C) (hneg : ∀ a, conj (-a) = -conj a) :
    qnorm conj (-z₂, z₁) = qnorm conj (z₁, z₂) := by
  show -z₂ * conj (-z₂) + z₁ * conj z₁ = z₁ * conj z₁ + z₂ * conj z₂
  rw [hneg]; constructive_ring

end Quaternion

end RopeFromLaw
