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

  The same is done for the chain. Several topic files write the operation run along a list out again, each under its
  own name; section "Copies of the chain" gives each one a one-line bridge to `CircleOp.Chain.aggregate`, the
  language's one word for it, so everything proved about a chain's aggregate (page 9.2.5.9) reads on every copy.
  A running sum or a sum along a list that a page defines for itself has its bridge right below the definition, named
  `<name>_eq_aggregate`, so the page's own proofs can use it. Only sums of brackets are bridged here, in section "Sums of
  brackets", because they need the constructive reals.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Lean_9_3_3__FreshLook
import FusedAlgebra.Topics.Lean_3_1_5__EIPi
import FusedAlgebra.Topics.Lean_3_5_3__Tunnelling
import FusedAlgebra.Topics.Lean_3_3_3_3_1__AlgebraicJoint
import FusedAlgebra.Topics.Lean_4_4_29_32_1__ReadingsFromCore
import FusedAlgebra.Topics.Lean_4_4_29_32_1_1__TurnsBuilt
import FusedAlgebra.Topics.Lean_4_4_29_32_1_2__NoSharedZero
import FusedAlgebra.Topics.Lean_2_2_10__CubeSimplex
import FusedAlgebra.Topics.Lean_5_2_4__DialPointProcesses
import FusedAlgebra.Topics.Lean_6_1_1__Riemann
import FusedAlgebra.Topics.Lean_6_6__PvsNP
import FusedAlgebra.Topics.Lean_7_2_3__FunctionalAnalysis
import FusedAlgebra.Topics.Lean_7_2_7__MeasureProbability
import FusedAlgebra.Topics.Lean_7_2_8__Statistics
import FusedAlgebra.Topics.Lean_7_5_1__Combinatorics
import FusedAlgebra.Topics.Lean_7_5_3__GameTheory
import FusedAlgebra.Topics.Lean_8_4_1__Finance
import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Topics.Lean_1_5_4__FractalDials
import FusedAlgebra.Topics.Lean_4_4_20_1__LeaningHelix
import FusedAlgebra.Topics.Lean_7_1_3__GroupsLie
import FusedAlgebra.Topics.Lean_7_2_12__ZerosOnTheCircle
import FusedAlgebra.Topics.Chemistry.Lean_8_1_9__ChemRates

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

@[moves_norm] theorem groupsLie (p a b : Int) : GroupsLie.N p a b = circK p a b := rfl
@[moves_norm] theorem fractalDials (a b : Int) : FractalDials.mulAdd a b = circK 1 a b := by
  rw [circK_one]; rfl

/-! ## Copies over fractions -/

@[moves_norm] theorem chemRates (k a b : Moves.Fraction) : ChemRates.landNum k a b = circK k a b := rfl
@[moves_norm] theorem leaningHelix (k a b : Moves.Fraction) : LeaningHelix.Zigzag.compK k a b = circK k a b := rfl

/-! ## Copies over any commutative ring -/

section
variable {R : Type} [CommRing R]

@[moves_norm] theorem fractionCore {α : Type} [Field α] (k a b : α) : FractionCore.opk k a b = circK k a b := rfl
@[moves_norm] theorem algebraicJoint (k a b : R) : AlgebraicJoint.circ k a b = circK k a b := rfl
@[moves_norm] theorem readingsFromCore (k a b : R) : ReadingsFromCore.circ k a b = circK k a b := rfl
@[moves_norm] theorem turnsBuilt (k a b : R) : TurnsBuilt.circK k a b = circK k a b := rfl

end

/-! ## Copies of the chain -/

section ChainCopies

/-- A function on lists that starts at 0 and composes one more link at the front is the aggregate of the chain. -/
theorem eq_aggregate {R : Type} [CommSemiring R] {k : R} (f : List R → R) (empty : f [] = 0)
    (link : ∀ a l, f (a :: l) = circK k a (f l)) (l : List R) : f l = (chain k l).aggregate :=
  (list_fold_eq_aggregate f (fun a => a) empty link l).trans (by rw [List.map_id'])

variable {R : Type} [CommRing R]

/-- Page 2.2.10. -/
theorem cubeSimplex_foldK (k : Moves.Fraction) : ∀ l, CubeSimplex.foldK k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 5.2.4. -/
theorem dialPointProcesses_fold (k : Moves.Fraction) : ∀ l, DialPointProcesses.fold k l = (chain k l).aggregate :=
  eq_aggregate _ rfl fun _ _ => rfl
/-- Page 6.1.1. -/
theorem riemann_cubeFold (k : R) : ∀ l, CircleOp.Riemann.cubeFold k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 6.6. -/
theorem pvsNP_foldW (k : R) : ∀ l, PvsNP.foldW k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.2.3. -/
theorem functionalAnalysis_foldW (k : R) : ∀ l, FunctionalAnalysis.foldW k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.2.7. -/
theorem measureProbability_lam (k : Moves.Fraction) : ∀ l, MeasureProbability.lam k l = (chain k l).aggregate :=
  eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.2.8, the union of a list of chances: dial −1. -/
theorem statistics_unionL : ∀ l, StatFused.unionL l = (chain (-1) l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.2.8. -/
theorem statistics_foldW (k : Moves.Fraction) : ∀ l, StatFused.foldW k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.5.1. -/
theorem combinatorics_wfold (k : R) : ∀ l, Combinatorics.wfold k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 7.5.3. -/
theorem gameTheory_dfold (k : R) : ∀ l, GameTheory.dfold k l = (chain k l).aggregate := eq_aggregate _ rfl fun _ _ => rfl
/-- Page 8.4.1, returns compounded over a list of periods: dial 1. -/
theorem finance_mall : ∀ l, FinanceCircle.mall l = (chain 1 l).aggregate := eq_aggregate _ rfl fun a l => (circK_one a _).symm

end ChainCopies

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
