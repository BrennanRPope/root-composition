/-
  FusedAlgebra.Foundations.Lean_9_2_5__MovesBridges: every local copy of the operation, pointed at the core
  definition (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib).

  Several topic files write the dial operation out again so that they stand alone (some say so in their
  headers). This file leaves them standing alone and adds, for each copy, one `moves_norm` bridge to the core
  `CircleOp.circK`, so `view_as_composition_normal_form` brings any of them into the expression language's one written form
  (a goal since Dec 9, 2026). Each bridge is `rfl`: the copies are the same definition.

  This file holds the bridges for the math library. The copies written in physics pages have theirs in the physics
  library, `Lean_9_2_5__PhysicsBridges` (Dec 25, 2026), since a math file never imports a physics one.

  Left out on purpose:
    CircleOp.LawNonComm.circN (page 0.4.4) writes the dial in front for values that need not commute. It is the core operation
      wherever the dial slides past the first element, which is a condition and no `rfl`: its bridge is
      `CircleOp.LawNonComm.circN_eq_circK_of_comm`.
    Copies on other carriers (2×2 and 3×3 matrices, number levels, quaternion-like Q, Hopf truncations) are
      different operations built the same way, not copies.
  The rung-one standalone file's two copies are bridged in ProofMoves itself.

  The operation run along a list has no copies: every page reads it as `CircleOp.Chain.aggregate`, the language's one
  word for it, so everything proved about a chain's aggregate (page 9.2.5.9) reads there directly.
  A running sum or a sum along a list that a page defines for itself has its bridge right below the definition, named
  `<name>_eq_aggregate`, so the page's own proofs can use it. Only sums of brackets are bridged here, in section "Sums of
  brackets", because they need the constructive reals.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Lean_9_3_3__FreshLook
import FusedAlgebra.Topics.Lean_3_1_5__EIPi
import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Topics.Lean_1_5_4__FractalDials
import FusedAlgebra.Topics.Lean_7_1_3__GroupsLie
import FusedAlgebra.Topics.Lean_7_2_12__ZerosOnTheCircle

namespace Moves.Bridges

open CircleOp Lean.Grind

/-! ## Copies over the integers -/

@[moves_norm] theorem freshLook (k a b : Int) : FreshLook.circ k a b = circK k a b := rfl
@[moves_norm] theorem eiPi (k a b : Int) : EIPi.circK k a b = circK k a b := rfl

@[moves_norm] theorem groupsLie (p a b : Int) : GroupsLie.N p a b = circK p a b := (circK_eq_add_add_mul p a b).symm
@[moves_norm] theorem fractalDials (a b : Int) : FractalDials.mulAdd a b = circK 1 a b := by
  rw [circK_one]; rfl

/-! ## Copies over any field -/

@[moves_norm] theorem fractionCore {α : Type} [Field α] (k a b : α) : FractionCore.opk k a b = circK k a b := (circK_eq_add_add_mul k a b).symm

/-! ## Sums of brackets

A sum of brackets is only equal up to `≈`, so it is read as an aggregate once it is taken as a constructive real. -/

section BracketSums
open Moves.Limits Moves.Limits.BracketConstructiveReals

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- Page 9.2.5.4.34, a running sum of numbers. -/
theorem gammaStep_bsum (g : Nat → Bracket α) (n : Nat) : BracketConstructiveReal.mk (GammaStepOfNumber.bsum g n)
    = (chain 0 ((List.range n).map fun i => BracketConstructiveReal.mk (g i))).aggregate :=
  running_sum_eq_aggregate (fun i => BracketConstructiveReal.mk (GammaStepOfNumber.bsum g i)) _ rfl (fun _ => rfl) n

/-- Page 7.2.12, an angle taken n times. -/
theorem zerosOnTheCircle_times (X : Bracket α) (n : Nat) : BracketConstructiveReal.mk (ChebyshevCircle.times X n)
    = (chain 0 ((List.range n).map fun _ => BracketConstructiveReal.mk X)).aggregate :=
  running_sum_eq_aggregate (fun i => BracketConstructiveReal.mk (ChebyshevCircle.times X i)) _ rfl (fun _ => rfl) n

end BracketSums

/-! ## The normaliser at work: two copies written in different files meet in one form -/

example (k a b : Int) : FreshLook.circ k a b = EIPi.circK k b a := by
  view_as_composition_normal_form; exact CircleOp.circK_comm k a b

end Moves.Bridges
