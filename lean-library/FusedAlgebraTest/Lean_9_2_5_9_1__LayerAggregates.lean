/-
  Tests of Lean_9_2_5_9_1__LayerAggregates: lengths, faces and boxes of a walk, on integers. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerAggregates

open Moves.Layers Moves.Layers.LayerAggregates

/-! ## The product that keeps directions apart -/

/-- A reading of words: 2 for no letter, 3 for the letter 0, 5 for 0 and then 1, and 7 for any other. -/
private def firstReading : List Nat → Int
  | [] => 2 | [0] => 3 | [0, 1] => 5 | _ => 7
/-- Another one: 11 for no letter, 13 for the letter 1, 17 for 0 and then 1, and 19 for any other. -/
private def secondReading : List Nat → Int
  | [] => 11 | [1] => 13 | [0, 1] => 17 | _ => 19

#guard cutSum firstReading secondReading [] = 22
-- One letter goes to the back or to the front: 2·13 + 7·11.
#guard cutSum firstReading secondReading [1] = 103
-- Two letters are cut in three ways: 2·17 + 3·13 + 5·11, and 11·5 + 19·7 + 17·2 with the readings changed over.
#guard cutSum firstReading secondReading [0, 1] = 128
#guard cutSum secondReading firstReading [0, 1] = 222
-- Three letters, 0, 1, 1: 2·19 + 3·19 + 5·13 + 7·11.
#guard cutSum firstReading secondReading [0, 1, 1] = 237

/-! ## A walk of three steps

Right 2 and up 1, then left 1 and up 3, then right 4 and down 2. -/

/-- So much to the right (direction 0) and so much up (direction 1). -/
private def rightAndUp (right up : Int) : Nat → Int
  | 0 => right | 1 => up | _ => 0

/-- The three steps. -/
private def walk : List (Nat → Int) := [rightAndUp 2 1, rightAndUp (-1) 3, rightAndUp 4 (-2)]

-- A step has lengths, and nothing for no letter or for more than one.
#guard [[], [0], [1], [0, 1], [0, 0], [1, 0, 1]].map (step (rightAndUp 2 1)).entry = [0, 2, 1, 0, 0, 0]
#guard [[], [0], [0, 1], [0, 1, 0]].map (rest : LayerAggregates Int Nat).entry = [0, 0, 0, 0]

/-- The first two steps, composed on dial 3. -/
private def twoSteps : LayerAggregates Int Nat := compose 3 (step (rightAndUp 2 1)) (step (rightAndUp (-1) 3))

-- What the two steps make together, before they are added to it: no lengths, and the faces 3·2·3 and 3·1·(−1).
#guard [[], [0], [0, 1], [1, 0]].map (crossTerm 3 (step (rightAndUp 2 1)) (step (rightAndUp (-1) 3))).entry = [0, 0, 18, -3]

-- Lengths add. A face is 3 times a length of the first by one of the second: 2·3 right and then up, 1·(−1) up and then right.
#guard (twoSteps.length 0, twoSteps.length 1) = (1, 4)
#guard (twoSteps.face 0 1, twoSteps.face 1 0, twoSteps.face 0 0) = (18, -3, -6)
#guard twoSteps.box 0 1 0 = 0
-- The third step sweeps the face right and then up along its own 4: 3·18·4. Grouped the other way the box is the same.
#guard (compose 3 twoSteps (step (rightAndUp 4 (-2)))).box 0 1 0 = 216
#guard (compose 3 (step (rightAndUp 2 1)) (compose 3 (step (rightAndUp (-1) 3)) (step (rightAndUp 4 (-2))))).box 0 1 0 = 216
-- The order of the directions counts: right, up, up is 3·18·(−2), and up, up, right is 3·9·4, from the face 3·1·3 of up and up.
#guard (compose 3 twoSteps (step (rightAndUp 4 (-2)))).box 0 1 1 = -108
#guard (compose 3 twoSteps (step (rightAndUp 4 (-2)))).box 1 1 0 = 108
-- Not moving changes nothing, before or after.
#guard [[0], [0, 1], [1, 0]].map (compose 3 rest twoSteps).entry = [1, 18, -3]
#guard [[0], [0, 1], [1, 0]].map (compose 3 twoSteps rest).entry = [1, 18, -3]

-- Choose one step for each letter, in order. For 0 and then 1: 2·3 + 2·(−2) + (−1)·(−2). For 1 and then 0: 1·(−1) + 1·4 + 3·4.
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (iteratedSum walk) = [1, 5, 2, 4, 15, 24]
-- With more letters than steps there is nothing to choose, and with no steps only the empty word counts.
#guard iteratedSum walk [0, 0, 0, 0] = 0
#guard [[], [0]].map (iteratedSum ([] : List (Nat → Int))) = [1, 0]

-- On dial 2 a face is 2 times its iterated sum, and a box 4 times.
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (layerAggregatesOfSteps 2 walk).entry = [0, 5, 2, 8, 30, 96]
-- On dial 0 only the lengths are left.
#guard [[0], [1], [0, 1], [1, 0]].map (layerAggregatesOfSteps 0 walk).entry = [5, 2, 0, 0]
-- On dial −1 a face changes its sign and a box doesn't.
#guard [[0], [0, 1], [1, 0], [0, 1, 0]].map (layerAggregatesOfSteps (-1) walk).entry = [5, -4, -15, 24]
#guard [[], [0], [0, 1]].map (layerAggregatesOfSteps 2 ([] : List (Nat → Int))).entry = [0, 0, 0]

-- One step for one letter, in order. It stops where the letters or the steps do.
#guard [[], [0], [0, 1], [1, 0], [1, 1, 1], [0, 1, 0, 1]].map (productOfSides walk) = [1, 2, 6, -1, -6, 24]

/-! ## Area -/

-- The two faces, 8 and 30, and 2 times the steps' own corners (2·1 − 1·3 − 4·2 = −9) fill 2 times the rectangle of 5 by 2.
example : (fillsRectangle 2 0 1).rel (layerAggregatesOfSteps 2 walk) (-9) := by show (_ : Int) = _; decide
-- On dial −1 the same corners do: −4 − 15 + 9 = −(5·2).
example : (fillsRectangle (-1) 0 1).rel (layerAggregatesOfSteps (-1) walk) (-9) := by show (_ : Int) = _; decide
example : ¬ (fillsRectangle 2 0 1).rel (layerAggregatesOfSteps 2 walk) 9 := by show ¬ (_ : Int) = _; decide

-- One face less the other. It changes its sign with the directions, and a direction with itself has none.
#guard (layerAggregatesOfSteps 2 walk).twiceSignedArea 0 1 = -22
#guard (layerAggregatesOfSteps 2 walk).twiceSignedArea 1 0 = 22
#guard (layerAggregatesOfSteps 2 walk).twiceSignedArea 0 0 = 0

/-- The corners of the same walk, from the point 10, 20. -/
private def corners : Nat → Nat → Int
  | 0 => rightAndUp 10 20 | 1 => rightAndUp 12 21 | 2 => rightAndUp 11 24 | _ => rightAndUp 15 22

#guard [[0], [1], [0, 1], [1, 0], [0, 1, 0]].map (layerAggregatesThroughCorners 2 corners 3).entry = [5, 2, 8, 30, 96]
#guard [[0], [0, 1], [1, 0], [0, 1, 0]].map (layerAggregatesThroughCorners (-1) corners 3).entry = [5, -4, -15, 24]
#guard [[0], [1], [0, 1], [1, 0]].map (layerAggregatesThroughCorners 2 corners 1).entry = [2, 1, 0, 0]
#guard [[0], [0, 1]].map (layerAggregatesThroughCorners 2 corners 0).entry = [0, 0]

/-- Round a rectangle of 3 by 2 and back to its start. -/
private def rectangle : Nat → Nat → Int
  | 1 => rightAndUp 3 0 | 2 => rightAndUp 3 2 | 3 => rightAndUp 0 2 | _ => rightAndUp 0 0

-- Twice 6. The other way round it is −12.
#guard (layerAggregatesThroughCorners 1 rectangle 4).twiceSignedArea 0 1 = 12
#guard (layerAggregatesThroughCorners 1 (fun k => rectangle (4 - k)) 4).twiceSignedArea 0 1 = -12

-- 5 in one direction and nothing in the others.
#guard ([0, 1, 2].map (side 0 5), [0, 1, 2].map (side 1 5)) = ([5, 0, 0], [0, 5, 0])
