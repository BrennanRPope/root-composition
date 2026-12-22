/-
  FusedAlgebra.Foundations.Lean_9_2_5__MovesBridges: every local copy of the operation, pointed at the core
  definition (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib).

  Several topic files write the dial operation out again so that they stand alone (some say so in their
  headers). This file leaves them standing alone and adds, for each copy, one `moves_norm` bridge to the core
  `CircleOp.circK`, so `view_as_composition_normal_form` brings any of them into the expression language's one written form
  (Brennan, Dec 9, 2026: "Yes, 100%. I would love to have it have that worked out as part of our offering or
  product"). Each bridge is `rfl`: the copies are the same definition.

  Left out on purpose:
    PathNames.circ (page 9.4.1) and TurnsBuilt.circ (rung one, section Once) are written over a ring that
      need not commute, and the core operator lives on commutative semirings, so no bridge type-checks. They
      are the non-commutative operation, not copies of the commutative one.
    Copies on other carriers (2×2 and 3×3 matrices, number levels, quaternion-like Q, Hopf truncations) are
      different operations built the same way, not copies.
  The rung-one standalone file's two copies are bridged in ProofMoves itself.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Lean_9_3_3__FreshLook
import FusedAlgebra.Topics.Lean_3_1_5__EIPi
import FusedAlgebra.Topics.Lean_3_5_3__Tunnelling
import FusedAlgebra.Topics.Lean_3_3_3_3_1__AlgebraicJoint
import FusedAlgebra.Topics.Lean_4_4_29_32_1__ReadingsFromCore
import FusedAlgebra.Topics.Lean_4_4_29_32_1_1__TurnsBuilt
import FusedAlgebra.Topics.Lean_4_4_29_32_1_2__NoSharedZero

namespace Moves.Bridges

open CircleOp Lean.Grind

/-! ## Copies over the integers -/

@[moves_norm] theorem freshLook (k a b : Int) : FreshLook.circ k a b = circK k a b := rfl
@[moves_norm] theorem eiPi (k a b : Int) : EIPi.circK k a b = circK k a b := rfl
@[moves_norm] theorem tunnelling (k a b : Int) : Tunnelling.circ k a b = circK k a b := rfl
@[moves_norm] theorem noSharedZero (k a b : Int) : NoSharedZero.circK k a b = circK k a b := rfl
@[moves_norm] theorem noSharedZero_one (a b : Int) : NoSharedZero.circ a b = circK 1 a b := by
  rw [circK_one]; rfl
@[moves_norm] theorem turnsBuilt_clock (a b : Int) : TurnsBuilt.Clock.circ a b = circK 1 a b := by
  rw [circK_one]; rfl

/-! ## Copies over any commutative ring -/

section
variable {R : Type} [CommRing R]

@[moves_norm] theorem algebraicJoint (k a b : R) : AlgebraicJoint.circ k a b = circK k a b := rfl
@[moves_norm] theorem readingsFromCore (k a b : R) : ReadingsFromCore.circ k a b = circK k a b := rfl
@[moves_norm] theorem turnsBuilt (k a b : R) : TurnsBuilt.circK k a b = circK k a b := rfl

end

/-! ## The normaliser at work: two copies written in different files meet in one form -/

example (k a b : Int) : FreshLook.circ k a b = EIPi.circK k b a := by
  view_as_composition_normal_form; exact CircleOp.circK_comm k a b

end Moves.Bridges
