/-
  4.4.29.21 Can the stretch come free from clock sync? The exact pieces
  ======================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md and its checks.py.
  Core Lean only (no mathlib), no `sorry`. Over any commutative ring. Proved:
    1. syncing rates alone can't see a clock's offset itself: with no shared clock (axiom 2) a rule that must give the
       same answer when every clock is shifted by the same amount can't depend on the offset (`shift_blind`); so it can't
       make a stretch that follows U (first order), only one that follows slopes;
    2. syncing whole frames with the cost that doesn't charge for moving points: its static equation for the rulers
       reads c·(Φ − Ψ) = 0, so the ruler part equals the clock part, γ = 1 (`frame_sync_gamma_one`);
    3. one cheapest-shape cost over the net, a·dΦ² + b·dΨ² + c·dΦ·dΨ, is stationary when 2b·Ψ + c·Φ = 0; with the
       cross term c = −2b (what fairness to moving points sets) that is Ψ = Φ again (`cheapest_ratio`).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SyncStretch
open Lean.Grind

variable {R : Type} [CommRing R]

/-- A rule f(φ) = a + b·φ that gives the same answer when every clock is shifted by the same amount can't depend on the
    clock's offset: b = 0. -/
theorem shift_blind (a b : R) (h : ∀ φ c : R, a + b * (φ + c) = a + b * φ) : b = 0 := by
  have h1 := h 0 1
  calc b = a + b * (0 + 1) - (a + b * 0) := by constructive_arith
    _ = 0 := by rw [h1]; constructive_arith

/-- Frame sync's static ruler equation c·(Φ − Ψ) = 0, with the cost's number c not zero (it has an inverse w), forces the
    ruler part to equal the clock part. -/
theorem frame_sync_gamma_one (c w Φ Ψ : R) (hc : w * c = 1) (h : c * (Φ - Ψ) = 0) : Φ = Ψ := by
  calc Φ = Ψ + 1 * (Φ - Ψ) := by constructive_arith
    _ = Ψ + (w * c) * (Φ - Ψ) := by rw [hc]
    _ = Ψ + w * (c * (Φ - Ψ)) := by constructive_arith
    _ = Ψ := by rw [h]; constructive_arith

/-- The cheapest-shape cost's stationary point, 2b·Ψ + c·Φ = 0, with the cross term c = −2b and 2b invertible, has the
    cell size equal to the clock part. -/
theorem cheapest_ratio (b c w Φ Ψ : R) (hc : c = -(b + b)) (hw : w * (b + b) = 1)
    (h : (b + b) * Ψ + c * Φ = 0) : Ψ = Φ := by
  have h2 : (b + b) * (Ψ - Φ) = 0 := by rw [hc] at h; constructive_arith
  calc Ψ = Φ + 1 * (Ψ - Φ) := by constructive_arith
    _ = Φ + (w * (b + b)) * (Ψ - Φ) := by rw [hw]
    _ = Φ + w * ((b + b) * (Ψ - Φ)) := by constructive_arith
    _ = Φ := by rw [h2]; constructive_arith

end SyncStretch
