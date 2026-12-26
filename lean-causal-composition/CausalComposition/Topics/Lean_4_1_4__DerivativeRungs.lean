/-
  4.1.4 Derivative rungs under a boost
  ====================================

  Companion: topics/4__gravity/4_1_4__derivative-rungs/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports the hyperoperation ladder.

  The conjecture tested here (Dec 1, 2026): under a boost, velocity composes by addition, acceleration by
  multiplication, jerk by the next hyperoperation, and so on up the derivative jet.

  What is proved here:

    1. A bound (`assoc_of_surj_hom`, `no_high_rung`). If boosts compose associatively (they form
       a group) and each boost carries a label, with labels combining by some rule whenever
       boosts compose and every label reached, then that rule is associative. The ladder is
       associative only at rungs 1 and 2 (`HyperLadder.lad_assoc_iff`), so no rung from 3 up
       (power and above) can be how boosts' effects on any derivative combine.
    2. The lab clock's stretch. Write a body's Doppler factor D = e^θ and a boost's B = e^φ.
       Then γ_v (1 + u v) = (B²D² + 1) / (B (D² + 1)), so the stretch w = dt/dt' that every
       lab derivative picks up is B (D² + 1) / (B²D² + 1) (`time_stretch`, denominators
       cleared), and two boosts stretch by the product of their stretches
       (`stretch_cocycle`). Lab acceleration multiplies by w³, jerk by w⁴ plus a shift.

  What is not proved here, and why:
    - That rung n of the lab jet transforms as y ↦ w^(n+1) y + b with b built from lower rungs.
      That needs derivatives of tanh and is checked symbolically to rung 5 in checks.py.
    - That proper-time rungs dⁿθ/dτⁿ (n ≥ 1) do not change under a boost. That is the physics
      premise (proper time and rapidity differences are boost invariant), not redone here.
-/
import FusedAlgebra.Topics.Lean_0_2_1__HyperLadder
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace DerivativeRungs

open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. A group can only carry an associative rule -/

/-- If boosts compose associatively, labels `q` combine by `op` whenever boosts compose, and
    every label is reached, then `op` is associative. -/
theorem assoc_of_surj_hom {G α : Type} (mul : G → G → G) (op : α → α → α) (q : G → α)
    (hmul : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hq : ∀ x y, q (mul x y) = op (q x) (q y))
    (hsurj : ∀ a, ∃ x, q x = a) :
    ∀ a b c, op (op a b) c = op a (op b c) := by
  intro a b c
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  obtain ⟨z, rfl⟩ := hsurj c
  calc op (op (q x) (q y)) (q z) = op (q (mul x y)) (q z) := by rw [hq]
    _ = q (mul (mul x y) z) := (hq _ _).symm
    _ = q (mul x (mul y z)) := by rw [hmul]
    _ = op (q x) (q (mul y z)) := hq _ _
    _ = op (q x) (op (q y) (q z)) := by rw [hq]

/-- No rung of the hyperoperation ladder outside rungs 1 and 2 (so not power, not tetration,
    not anything higher) can be how a group's elements combine through a label that reaches
    every whole number. Boosts form a group, so no derivative rung composes by power or
    above under boosts. -/
theorem no_high_rung (n : Nat) (hn : ¬ (n = 1 ∨ n = 2)) {G : Type} (mul : G → G → G)
    (q : G → Nat) (hmul : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hsurj : ∀ a, ∃ x, q x = a) :
    ¬ (∀ x y, q (mul x y) = CircFound.FusedPeano.lad n (q x) (q y)) := fun hq =>
  hn ((HyperLadder.lad_assoc_iff n).mp
    (assoc_of_surj_hom mul (CircFound.FusedPeano.lad n) q hmul hq hsurj))

/-! ## 2. The lab clock's stretch, in Doppler factors -/

section Stretch
variable {R : Type} [CommRing R]

/-- With u = (D² − 1)/(D² + 1) and v = (B² − 1)/(B² + 1), denominators cleared:
    (D² + 1)(B² + 1) + (D² − 1)(B² − 1) = 2 (B²D² + 1). Since γ_v = (B² + 1)/(2B), this says
    γ_v (1 + u v) = (B²D² + 1)/(B (D² + 1)), so w = dt/dt' = B (D² + 1)/(B²D² + 1). -/
theorem time_stretch (D B : R) :
    (D ^ 2 + 1) * (B ^ 2 + 1) + (D ^ 2 - 1) * (B ^ 2 - 1) = 2 * (B ^ 2 * D ^ 2 + 1) := by
  constructive_ring

/-- Two boosts stretch the lab clock by the product of their stretches:
    w(D, B₁) · w(B₁D, B₂) = w(D, B₁B₂), denominators cleared. -/
theorem stretch_cocycle (D B₁ B₂ : R) :
    (B₁ * (D ^ 2 + 1)) * (B₂ * ((B₁ * D) ^ 2 + 1)) * ((B₁ * B₂) ^ 2 * D ^ 2 + 1)
      = (B₁ * B₂ * (D ^ 2 + 1)) * ((B₁ ^ 2 * D ^ 2 + 1) * (B₂ ^ 2 * (B₁ * D) ^ 2 + 1)) := by
  constructive_ring

end Stretch

end DerivativeRungs
