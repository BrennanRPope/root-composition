import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
/-
  4.4.29.25 The price of the cell budget, by a second road: Bondi's photon cycle
  ===============================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md, section "Bondi's
  photon cycle (Dec 17, 2026)", and docs/PHYSICS-WITHOUT-TUNING.md. Core Lean only (no mathlib), no `sorry`, no real
  numbers: everything holds in any commutative ring, so for whole numbers and fractions alike.

  Background: C70 reads gravitational redshift as the price of energy at each cell. The physics ledger listed its link
  of energy to clocks as unproven. Bondi (1964), after Einstein (1911), gave a loop argument: send energy up as light,
  turn it into mass, drop it, turn it back; if the loop gained or lost anything it would run forever. This file is that
  loop in the repo's terms.

  Proved, for any light factor r and any drop gain g (falling mass gains g per unit):
    1. the loop returns every energy unchanged exactly when r·(1 + g) = 1 (`cycle_closes_iff`), and that r is the only
       one (`closing_factor_unique`);
    2. otherwise n laps multiply energy by (r·(1 + g))ⁿ, a store that grows or drains forever (`laps_eq`);
    3. stacked drops compose by the operation: light that closes the loop over each of two drops g₁, g₂ closes it over
       the whole drop g₁ ∘₁ g₂ (`stacked_cycle_closes`), which is the lift 1 + (g₁ ∘₁ g₂) = (1 + g₁)(1 + g₂).
  Read with "energy is counted in turns" (light's energy is its turns per tick), the factor r is the ratio of the two
  cells' tick rates: the gravitational redshift, with no coupling chosen to match it.

  Known math: Einstein (1911); Bondi (1964); the textbook "perpetual motion" argument for redshift. Composition of
  shifts by multiplying 1 + z is `GeneralRelativity.redshifts_fuse`. Ours: the loop in core Lean and its tie to the
  operation through stacked drops.
-/
namespace BondiCycle
open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- **One Bondi cycle.** Energy E at the bottom cell goes up as light and arrives as r·E; at the top it becomes mass,
which falls back and gains g per unit on the way down, arriving as r·E·(1 + g). Formally cycle(r, g, E) = r·E·(1 + g). -/
def cycle (r g E : R) : R := r * E * (1 + g)

/-- **Nothing gained or lost round the loop fixes the light's factor.** The cycle returns every energy unchanged
exactly when r·(1 + g) = 1: light climbing a drop that gives falling mass g per unit loses the same share. -/
theorem cycle_closes_iff (r g : R) : (∀ E, cycle r g E = E) ↔ r * (1 + g) = 1 := by
  constructor
  · intro h
    have h1 := h 1
    unfold cycle at h1
    constructive_arith
  · intro h E
    unfold cycle
    have e : r * E * (1 + g) = E * (r * (1 + g)) := by constructive_ring
    rw [e, h]; constructive_ring

/-- **Only one factor closes the loop.** Two light factors that both close the cycle for the same drop are equal. -/
theorem closing_factor_unique (r r' g : R) (h : r * (1 + g) = 1) (h' : r' * (1 + g) = 1) : r = r' := by
  have e : r = r * (r' * (1 + g)) := by rw [h']; constructive_ring
  have e' : r * (r' * (1 + g)) = r' * (r * (1 + g)) := by constructive_ring
  rw [e, e', h]; constructive_ring

/-- The energy after n laps of the cycle, starting from E. -/
def laps (r g E : R) : Nat → R
  | 0 => E
  | n + 1 => cycle r g (laps r g E n)

/-- **A loop that doesn't close runs away.** After n laps the energy is (r·(1 + g))ⁿ·E, so any factor other than 1
makes a store that grows or drains with every lap. -/
theorem laps_eq (r g E : R) (n : Nat) : laps r g E n = (r * (1 + g)) ^ n * E := by
  induction n with
  | zero => simp only [laps]; rw [Lean.Grind.Semiring.pow_zero]; constructive_ring
  | succ n ih =>
    simp only [laps]; rw [ih]
    unfold cycle
    rw [Lean.Grind.Semiring.pow_succ]; constructive_ring

/-- **Stacked drops compose by the operation.** If light closes the cycle over a lower drop g₁ with factor r₁ and over
an upper drop g₂ with factor r₂, then light sent straight up through both, with factor r₁·r₂, closes the cycle over
the whole drop g₁ ∘₁ g₂ = g₁ + g₂ + g₁g₂. -/
theorem stacked_cycle_closes (r₁ r₂ g₁ g₂ : R) (h₁ : r₁ * (1 + g₁) = 1) (h₂ : r₂ * (1 + g₂) = 1) :
    r₁ * r₂ * (1 + (g₁ + g₂ + g₁ * g₂)) = 1 := by
  -- the operation's lift (core result 2.1, `CircleOp.slope_of_circ_equal_product_of_slopes`): 1 + (g₁ ∘ g₂) = (1 + g₁)(1 + g₂)
  have hl : 1 + (g₁ + g₂ + g₁ * g₂) = (1 + g₁) * (1 + g₂) := CircleOp.slope_of_circ_equal_product_of_slopes g₁ g₂
  rw [hl]
  have e : r₁ * r₂ * ((1 + g₁) * (1 + g₂)) = (r₁ * (1 + g₁)) * (r₂ * (1 + g₂)) := by constructive_ring
  rw [e, h₁, h₂]; constructive_ring

end BondiCycle
