/-
  Unit tests for 9.2.5.9.1.4, what the layer aggregates pin down: steps along one line, a chain read against a direction, corners where a
  walk turns, and steps of nothing left out. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_4__WhatTheLayersPinDown
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

-- Along one line: twice as far, one and a half times as far, or straight back. Not at a corner, nor for a mirrored step.
example : Parallel (stepBy (2 : Int) 1) (stepBy 4 2) := by unfold Parallel; decide
example : Parallel (stepBy (4 : Int) 2) (stepBy 6 3) := by unfold Parallel; decide
example : Parallel (stepBy (2 : Int) 1) (stepBy (-2) (-1)) := by unfold Parallel; decide
example : ¬ Parallel (stepBy (2 : Int) 1) (stepBy 1 2) := by unfold Parallel; decide
example : ¬ Parallel (stepBy (2 : Int) 1) (stepBy 2 (-1)) := by unfold Parallel; decide
-- A step of nothing lies along every line.
example : Parallel (stepBy (2 : Int) 1) (stepBy 0 0) := by unfold Parallel; decide

-- Two steps along one line may change places, also after a first step.
example : ReorderedAlongLines [stepBy (1 : Int) 3, stepBy 2 1, stepBy 4 2] [stepBy 1 3, stepBy 4 2, stepBy 2 1] :=
  .cons _ (.swap _ _ _ (by decide))
-- Round a corner they may not: right 1 then up 1 has the face 1, and up 1 then right 1 has none.
example : ¬ ReorderedAlongLines [stepBy (1 : Int) 0, stepBy 0 1] [stepBy 0 1, stepBy 1 0] :=
  fun h => absurd (h.iteratedSum_eq [0, 1]) (by decide)

-- Steps right 2 and up 1, then left 1 and up 3, read along the right with slope c = 3. The sums at up, right·up and right·right·up are 4, 6
-- and 0, so 4 − 3·6 = −14.
#guard [0, 1, 2, 3].map (readAgainst 0 3 [stepBy (2 : Int) 1, stepBy (-1) 3] [1]) = [0, 4, -14, -14]
-- Along up, from the empty word: 1, 1 − 3·4, and then 3·3·3 more.
#guard [1, 2, 3, 4].map (readAgainst 1 3 [stepBy (2 : Int) 1, stepBy (-1) 3] []) = [1, -11, 16, 16]

-- A turn at every corner, square or not, and corners that run on along their line: the only one, the last or the first.
example : TurnsAtEveryCorner [stepBy (1 : Fraction) 0, stepBy 0 1, stepBy 2 0] := by
  simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide
example : TurnsAtEveryCorner [stepBy (1 : Fraction) 0, stepBy 1 1] := by simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide
example : ¬ TurnsAtEveryCorner [stepBy (1 : Fraction) 0, stepBy 2 0, stepBy 0 1] := by
  simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide
example : ¬ TurnsAtEveryCorner [stepBy (1 : Fraction) 0, stepBy 2 0] := by simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide
example : ¬ TurnsAtEveryCorner [stepBy (1 : Fraction) 0, stepBy 0 1, stepBy 0 (-3)] := by
  simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide
example : TurnsAtEveryCorner [stepBy (1 : Fraction) 0] := by simp only [TurnsAtEveryCorner, List.head?, Parallel]; decide

-- A step of nothing goes nowhere, and only the directions on the list are looked at.
#guard [stepBy (0 : Fraction) 0, stepBy 3 0, stepBy 0 (-2), stepBy 1 (-1)].map (goesSomewhere [0, 1]) = [false, true, true, true]
#guard [stepBy (0 : Fraction) 0, stepBy 3 0, stepBy 0 (-2), stepBy 1 2].map (goesSomewhere [0]) = [false, true, false, true]
-- What is left keeps its order.
#guard (nonzeroSteps [0, 1] [stepBy (0 : Fraction) 0, stepBy 3 0, stepBy 0 0, stepBy 3 0, stepBy 0 (-2)]).map (fun v => (v 0, v 1)) =
  [(3, 0), (3, 0), (0, -2)]
