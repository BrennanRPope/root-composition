/-
  Lean_9_2_5__PhysicsBridges: the physics pages' own copies of the operation, pointed at the core definition (tree 9.2.5)
  =======================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib).

  The physics half of `Lean_9_2_5__MovesBridges`: some physics pages have a name of their own for the dial operation, and
  each gets one `moves_norm` bridge to the core `CircleOp.circK`, so `view_as_composition_normal_form` brings it into the one
  written form. Each bridge is `rfl` (or `circK_one` first), because the name stands for the core definition. `ChemRates.landNum`
  is the exception: it is the top half of the two-dial formula, written out beside its bottom half `landDen`, and the bridge shows
  that alone it is the operation.

  Left out on purpose: TurnsBuilt.circ (rung one, section Once) is written over a ring that need not commute, so it is
  the non-commutative operation, not a copy of the commutative one.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import CausalComposition.Topics.Lean_3_5_3__Tunnelling
import CausalComposition.Topics.Lean_3_3_3_3_1__AlgebraicJoint
import CausalComposition.Topics.Lean_4_4_29_32_1__ReadingsFromCore
import CausalComposition.Topics.Lean_4_4_29_32_1_1__TurnsBuilt
import CausalComposition.Topics.Lean_4_4_29_32_1_2__NoSharedZero
import CausalComposition.Topics.Lean_4_4_20_1__LeaningHelix
import CausalComposition.Topics.Chemistry.Lean_8_1_9__ChemRates

namespace Moves.Bridges

open CircleOp Lean.Grind

/-! ## Copies over the integers -/

@[moves_norm] theorem tunnelling (k a b : Int) : Tunnelling.circ k a b = circK k a b := rfl
@[moves_norm] theorem noSharedZero (k a b : Int) : NoSharedZero.circK k a b = circK k a b := rfl
@[moves_norm] theorem noSharedZero_one (a b : Int) : NoSharedZero.circ a b = circK 1 a b := by
  rw [circK_one]; rfl
@[moves_norm] theorem turnsBuilt_clock (a b : Int) : TurnsBuilt.Clock.circ a b = circK 1 a b := by
  rw [circK_one]; rfl

/-! ## Copies over fractions -/

@[moves_norm] theorem chemRates (k a b : Moves.Fraction) : ChemRates.landNum k a b = circK k a b := (circK_eq_add_add_mul k a b).symm
@[moves_norm] theorem leaningHelix (k a b : Moves.Fraction) : LeaningHelix.Zigzag.compK k a b = circK k a b := rfl

/-! ## Copies over any commutative ring -/

section
variable {R : Type} [CommRing R]

@[moves_norm] theorem algebraicJoint (k a b : R) : AlgebraicJoint.circ k a b = circK k a b := rfl
@[moves_norm] theorem readingsFromCore (k a b : R) : ReadingsFromCore.circ k a b = circK k a b := rfl
@[moves_norm] theorem turnsBuilt (k a b : R) : TurnsBuilt.circK k a b = circK k a b := rfl

end

end Moves.Bridges
