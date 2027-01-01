/-
  Tests of Lean_9_2_5_9__ChainMoves: which things go together, in each of the relations that composing keeps. That composing
  keeps them is part of each definition, so Lean has checked it. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

open CircleOp Moves

/-- A number on dial 2 goes with its slope, 1 + 2a: composing the numbers multiplies the slopes. -/
private def numberWithSlope : CompositionCompatibleRelation (circK (2 : Int)) 0 (fun a b : Int => a * b) 1 :=
  .ofMap (fun a => 1 + 2 * a) (by decide) fun a b => by unfold circK; constructive_ring

/-- Whole numbers on dial 1 that aren't below 0. -/
private def atLeastZero : CompositionCompatibleRelation (circK (1 : Int)) 0 (fun _ _ : Unit => ()) () :=
  .ofProperty (0 ≤ ·) (by decide) fun a b ha hb =>
    Int.add_nonneg (Int.add_nonneg ha hb) (Int.mul_nonneg (Int.mul_nonneg ha (by decide)) hb)

/-- Has the light gone out? Two lights in a row are dark when either one is out. -/
private def eitherIsOut : CompositionCompatibleRelation (· && ·) true Or False :=
  .ofTest (· = false) (by decide) (by decide)

private instance (a b : Int) : Decidable (numberWithSlope.rel a b) := by
  dsimp only [numberWithSlope, CompositionCompatibleRelation.ofMap]; infer_instance
private instance (a : Int) : Decidable (atLeastZero.rel a ()) := by
  dsimp only [atLeastZero, CompositionCompatibleRelation.ofProperty]; infer_instance
private instance (light : Bool) (p : Prop) [Decidable p] : Decidable (eitherIsOut.rel light p) := by
  dsimp only [eitherIsOut, CompositionCompatibleRelation.ofTest]; infer_instance
private instance (k r : Int) (l : List Int) : Decidable ((aggregateOfList (circK k) 0).rel r l) := by
  dsimp only [aggregateOfList]; infer_instance
private instance (r : Int) (l : List Int) : Decidable ((aggregateOfList (A := Int) (· * ·) 1).rel r l) := by
  dsimp only [aggregateOfList]; infer_instance

-- 3 goes with 1 + 2·3 = 7.
#guard numberWithSlope.rel 3 7
#guard ¬ numberWithSlope.rel 3 6
#guard ¬ numberWithSlope.rel 7 3

#guard atLeastZero.rel 3 ()
#guard ¬ atLeastZero.rel (-1) ()

-- A light that is out goes with "yes", one that is on goes with "no".
#guard eitherIsOut.rel false True
#guard eitherIsOut.rel true False
#guard ¬ eitherIsOut.rel false False
#guard ¬ eitherIsOut.rel true True

-- On dial 2 the aggregate of 3, 4 is 3 + 4 + 24 = 31, and of 2, 3, 5 it is 2 ∘ 38 = 192. With no links it is 0.
#guard (aggregateOfList (circK (2 : Int)) 0).rel 31 [3, 4]
#guard ¬ (aggregateOfList (circK (2 : Int)) 0).rel 7 [3, 4]
#guard (aggregateOfList (circK (0 : Int)) 0).rel 7 [3, 4]
#guard (aggregateOfList (circK (2 : Int)) 0).rel 192 [2, 3, 5]
#guard (aggregateOfList (circK (2 : Int)) 0).rel 0 []

-- For multiplying, the aggregate of 3, 4 is 12, and with no links it is 1.
#guard (aggregateOfList (A := Int) (· * ·) 1).rel 12 [3, 4]
#guard ¬ (aggregateOfList (A := Int) (· * ·) 1).rel 7 [3, 4]
#guard (aggregateOfList (A := Int) (· * ·) 1).rel 1 []
#guard ¬ (aggregateOfList (A := Int) (· * ·) 1).rel 0 []
