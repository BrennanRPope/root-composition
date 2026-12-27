/-
  Tests of Lean_9_2_5_9_1_2__Recomposition: known steps and the start they leave open, and a walk's lengths and faces with its start kept
  beside them. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallCurves
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_2__Recomposition

open CircleOp Moves Moves.Layers Moves.Layers.LayerAggregates Moves.Limits.BracketConstructiveReals SmallCurves

/-! ## Known steps, on dial 2 -/

/-- The steps 1, −1, 3, and then none. -/
private def stepSize (t : Nat) : Int := [1, -1, 3].getD t 0

-- From 4: 1 + 4 + 2·4 = 13, −1 + 13 − 2·13 = −14 and 3 − 14 − 2·42 = −95. From 0: 1, −2 and −11.
#guard [0, 1, 2, 3].map (recomposeFrom 2 stepSize 4) = [4, 13, -14, -95]
#guard [0, 1, 2, 3].map (recomposeFrom 2 stepSize 0) = [0, 1, -2, -11]
-- On dial −1 the first step is the wall, where 1 − x is 0: every start goes to 1 and stays there.
#guard ([0, 1, 2, 3].map (recomposeFrom (-1) stepSize 4), [0, 1, 2, 3].map (recomposeFrom (-1) stepSize 0)) = ([4, 1, 1, 1], [0, 1, 1, 1])

example : IsRecomposition 2 stepSize (fun t => [4, 13, -14, -95, 0].getD t 0) 3 := by unfold IsRecomposition; decide
-- The next step is 0, so the place after −95 would be −95 again, not 0.
example : ¬ IsRecomposition 2 stepSize (fun t => [4, 13, -14, -95, 0].getD t 0) 4 := by unfold IsRecomposition; decide
example : ¬ IsRecomposition 1 stepSize (fun t => [4, 13, -14, -95, 0].getD t 0) 3 := by unfold IsRecomposition; decide

/-! ## A walk with its start

`walkCorner` goes right 2 and up 1, then left 1 and up 3, then right 4 and down 2, from the point 10, 20. Direction 0 is to the right, 1
is up. -/

/-- The whole walk on dial 2, its start kept. -/
private def placedWalk : PlacedAggregates Int Nat := placedThroughCorners 2 walkCorner 3

#guard [0, 1].map placedWalk.start = [10, 20]
#guard [[0], [1], [0, 1], [1, 0]].map placedWalk.layerAggregates.entry = [5, 2, 8, 30]
#guard [0, 1].map placedWalk.stop = [15, 22]
-- From zero, lengths are places, and a face has the rectangle under the start as well: 8 + 2·10·2 and 30 + 2·20·5.
#guard [[0], [1], [0, 1], [1, 0]].map (placedWalk.fromZero 2).entry = [15, 22, 48, 230]
-- On dial −1: −4 − 10·2 and −15 − 20·5.
#guard [[0], [1], [0, 1], [1, 0]].map ((placedThroughCorners (-1) walkCorner 3).fromZero (-1)).entry = [15, 22, -24, -115]

/-- The first two steps, and then the third one, which starts where they stop. -/
private def joinedWalk : PlacedAggregates Int Nat :=
  (placedThroughCorners 2 walkCorner 2).join 2 (placedThroughCorners 2 (fun t => walkCorner (t + 2)) 1)
    (stop_placedThroughCorners 2 walkCorner 2).symm

#guard [0, 1].map joinedWalk.start = [10, 20]
#guard [[0], [1], [0, 1], [1, 0]].map joinedWalk.layerAggregates.entry = [5, 2, 8, 30]

/-! ## What was not kept -/

-- One more direction, from 100, with the steps 1, 2, 3. The others stay.
#guard [0, 1, 2, 3].map (addDirection walkCorner 100 (fun t => (t : Int) + 1) · none) = [100, 101, 103, 106]
#guard [0, 1, 2, 3].map (addDirection walkCorner 100 (fun t => (t : Int) + 1) · (some 1)) = [20, 21, 24, 22]

#guard ([0, 1, 2].map (along 0 (5 : Int)), [0, 1, 2].map (along 1 (5 : Int))) = ([5, 0, 0], [0, 5, 0])
-- 3 to the right, 1 up, 3 back, 1 down. Its lengths are 0 and its faces 2·3 and −2·3.
#guard (rectangleLoop 0 1 (3 : Int)).map (fun step => (step 0, step 1)) = [(3, 0), (0, 1), (-3, 0), (0, -1)]
#guard [[0], [1], [0, 1], [1, 0]].map (layerAggregatesOfSteps 2 (rectangleLoop 0 1 (3 : Int))).entry = [0, 0, 6, -6]

/-! ## Steps in two directions

The height x²·y² + x climbs by (2x + 1)·y² + 1 to the right and by x²·(2y + 1) up. -/

/-- The step to the right. -/
private def stepRight (x y : Nat) : Nat := (2 * x + 1) * (y * y) + 1
/-- The step up. -/
private def stepUp (x y : Nat) : Nat := x * x * (2 * y + 1)

example : IsHeight 0 stepRight stepUp (fun x y => x * x * (y * y) + x) :=
  ⟨fun x y => by simp only [circK, stepRight]; constructive_ring, fun x y => by simp only [circK, stepUp]; constructive_ring⟩
-- With the wrong step to the right, or the wrong one up, it isn't a height.
example : ¬ IsHeight 0 stepUp stepUp (fun x y => x * x * (y * y) + x) := fun h => absurd (h.1 0 0) (by decide)
example : ¬ IsHeight 0 stepRight stepRight (fun x y => x * x * (y * y) + x) := fun h => absurd (h.2 0 0) (by decide)

-- On dial 1 the same steps miss this height: up from 1, 1 they give 3 + 2 + 3·2 = 11, and the height there is 5.
example : ¬ IsHeight 1 stepRight stepUp (fun x y => x * x * (y * y) + x) := fun h => absurd (h.2 1 1) (by decide)

example : ClosesRoundEveryCell 0 stepRight stepUp := fun x y => by simp only [circK, stepRight, stepUp]; constructive_ring
-- On dial 1 the same steps don't close round the first cell: 1 + 1 + 1·1 one way, and 2 + 0 the other. Nor round the cell at 1, 1:
-- 12 + 4 + 12·4 one way, and 13 + 3 + 13·3 the other.
example : ¬ ClosesRoundEveryCell 1 stepRight stepUp := fun h => absurd (h 0 0) (by decide)
example : ¬ ClosesRoundEveryCell 1 stepRight stepUp := fun h => absurd (h 1 1) (by decide)

/-! ## A curve with its start

The part of t² from time 1/2 to time 1, which climbs from 1/4 to 1. -/

/-- That part, its start kept. -/
private def placedPart : PlacedAggregates (BracketConstructiveReal Fraction) Bool :=
  (squareCurve.part (a' := 1 / 2) (b' := 1) (by decide) (by decide) (by decide)).placed

example : placedPart.start true = BracketConstructiveReal.ofQ (1 / 4) := congrArg BracketConstructiveReal.ofQ (by decide)
example : placedPart.start false = BracketConstructiveReal.ofQ (1 / 2) := congrArg BracketConstructiveReal.ofQ (by decide)
example : placedPart.stop true = BracketConstructiveReal.ofQ 1 :=
  (Curve.stop_placed _ true).trans (congrArg BracketConstructiveReal.ofQ (by decide))
