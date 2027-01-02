/-
  FusedAlgebra.Foundations.Lean_9_2_5__MovesBridges: every page's own name for the operation, pointed at the core
  definition (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib).

  Several topic files have a name of their own for the dial operation. Since Jan 2, 2027 each such name stands for the core
  definition instead of writing the formula out again. This file adds, for each name, one `moves_norm` bridge to the core
  `CircleOp.circK`, so `view_as_composition_normal_form` brings any of them into the expression language's one written form
  (a goal since Dec 9, 2026). Each bridge is `rfl`, or `circK_one` first.

  This file holds the bridges for the math library. The names used on physics pages have theirs in the physics
  library, `Lean_9_2_5__PhysicsBridges` (Dec 25, 2026), since a math file never imports a physics one.

  Left out on purpose:
    CircleOp.LawNonComm.circN (page 0.4.4) writes the dial in front for values that need not commute. It is the core operation
      wherever the dial slides past the first element, which is a condition and no `rfl`: its bridge is
      `CircleOp.LawNonComm.circN_eq_circK_of_comm`.
    The operation on other things than numbers (matrices, number levels, quaternions, power series cut short) has a cross
      term of its own. Each is a setting of `CircleOp.composeWithCrossTerm` (page 0.1), not of a dial.
  The rung-one file's two names are bridged in ProofMoves itself.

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

/-! ## Names over the integers -/

@[moves_norm] theorem freshLook (k a b : Int) : FreshLook.circ k a b = circK k a b := rfl
@[moves_norm] theorem eiPi (k a b : Int) : EIPi.circK k a b = circK k a b := rfl

@[moves_norm] theorem groupsLie (p a b : Int) : GroupsLie.N p a b = circK p a b := rfl
@[moves_norm] theorem fractalDials (a b : Int) : FractalDials.mulAdd a b = circK 1 a b := by
  rw [circK_one]; rfl

/-! ## Names over any field -/

@[moves_norm] theorem fractionCore {α : Type} [Field α] (k a b : α) : FractionCore.opk k a b = circK k a b := rfl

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

/-! ## The normaliser at work: two names from different files meet in one form -/

example (k a b : Int) : FreshLook.circ k a b = EIPi.circK k b a := by
  view_as_composition_normal_form; exact CircleOp.circK_comm k a b

end Moves.Bridges
