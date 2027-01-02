/-
  Tests of Lean_9_2_5_9_1_1__CurveAggregates: running sums, the undo of a walk, and the lengths, faces and boxes of a curve. How tests
  work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebraTest.SmallCurves

open Moves Moves.Limits Moves.Limits.BracketConstructiveReals Moves.Layers Moves.Layers.LayerAggregates SmallBrackets SmallCurves

/-! ## A walk of three steps

`walkCorner` goes right 2 and up 1, then left 1 and up 3, then right 4 and down 2, from the point 10, 20. Direction 0 is to the right, 1
is up. -/

-- The word is read last letter first. So 1, 0 is right and then up: 2·3 + 1·(−2) = 4, and 0, 1 is up and then right:
-- 1·(−1) + 4·4 = 15.
#guard [[], [0], [1], [1, 0], [0, 1], [0, 1, 0]].map (walkSum walkCorner · 3) = [1, 5, 2, 4, 15, 24]
-- After two steps, and after none.
#guard [[], [0], [1, 0], [0, 1]].map (walkSum walkCorner · 2) = [1, 1, 6, -1]
#guard [[], [0], [1, 0]].map (walkSum walkCorner · 0) = [1, 0, 0]

-- 3 before, between and after 1 and 2: 312 + 132 + 123.
#guard insertedSum (fun word => (digits word : Int)) 3 [1, 2] = 567
#guard insertedSum (fun word => (digits word : Int)) 3 [1] = 44
#guard insertedSum (fun word => (digits word : Int)) 3 [] = 3

-- The steps' own corners: 2·1 − 1·3 − 4·2.
#guard insertCorners walkCorner 1 [0] 3 = -9
#guard insertCorners walkCorner 1 [] 3 = 0
-- 1 put into 1, 0, step by step: 0, then (2 + 2·3)·3 = 24, then (−1 + 1·(−2))·(−2) = 6.
#guard insertCorners walkCorner 1 [1, 0] 3 = 30
#guard insertCorners walkCorner 1 [1, 0] 1 = 0
-- 0 put into the same word: 0, then (4 + 2·(−1))·3 = 6, then (5 + 1·4)·(−2) = −18.
#guard insertCorners walkCorner 0 [1, 0] 3 = -12

/-! ## The undo -/

/-- The walk's lengths, faces and boxes on dial 2: 5 and 2, 8 and 30, and 96 for right, up, right. -/
private def wholeWalk : LayerAggregates Int Nat := layerAggregatesThroughCorners 2 walkCorner 3

-- Lengths change their sign. The faces are −8 + 2·5·2 = 12 and −30 + 2·2·5 = −10, and the box is −96 + 2·(5·10 + 8·5) = 84.
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (undo 2 wholeWalk).entry = [0, -5, -2, 12, -10, 84]
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (compose 2 wholeWalk (undo 2 wholeWalk)).entry = [0, 0, 0, 0, 0, 0]
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (compose 2 (undo 2 wholeWalk) wholeWalk).entry = [0, 0, 0, 0, 0, 0]
-- Boxes that read differently backwards. The walk's are −48 and 48, and its face up, up is −10. Up, up is 10 + 2·2·2 = 18, so
-- 48 − 2·(5·18 − 8·2) = −100 and −48 − 2·(−2·10 + 10·5) = −108.
#guard [[0, 1, 1], [1, 1, 0]].map (undo 2 wholeWalk).entry = [-100, -108]
-- On dial −1 the faces are −8 − 5·2 = −18 and −30 − 2·5 = −40, and nothing is left there either.
#guard [[0], [0, 1], [1, 0]].map (undo (-1) wholeWalk).entry = [-5, -18, -40]
#guard [[0], [0, 1], [1, 0], [0, 1, 0], [0, 1, 1]].map (compose (-1) wholeWalk (undo (-1) wholeWalk)).entry = [0, 0, 0, 0, 0]
#guard [[0], [0, 1], [1, 0], [0, 1, 0], [0, 1, 1]].map (compose (-1) (undo (-1) wholeWalk) wholeWalk).entry = [0, 0, 0, 0, 0]
-- On dial 0 every entry only changes its sign.
#guard [[0], [0, 1], [0, 1, 0]].map (undo 0 wholeWalk).entry = [-5, -8, -96]
-- Worked out for words of up to so many letters. With fewer than the word has, it isn't there yet.
#guard [0, 1, 2, 3].map (undoUpTo 2 wholeWalk · [0, 1]) = [0, -8, 12, 12]
-- For three letters: −96, then −96 + 2·(5·30 + 8·5), and then the box.
#guard [0, 1, 2, 3, 4].map (undoUpTo 2 wholeWalk · [0, 1, 0]) = [0, -96, 284, 84, 84]

/-! ## Times -/

#guard [0, 1, 2, 3, 5].map (clamp (1 : Fraction) 3) = [1, 1, 2, 3, 3]
#guard [0, 3 / 2, 3, 5].map (clamp (2 : Fraction) 4) = [2, 2, 3, 4]
#guard [1, 2, 3].map (clamp (2 : Fraction) 2) = [2, 2, 2]
#guard [0, 1, 2, 3, 4].map (stopAt (fun t => 10 * (t : Fraction)) 2 25) = [0, 10, 20, 25, 25]
#guard [0, 1, 2, 3, 4].map (joinCuts (fun t => (t : Fraction)) 2 (fun t => 100 + (t : Fraction))) = [0, 1, 2, 101, 102]

-- 0, 1/2, 2 is a cut from 0 to 2 with steps of at most 3/2, and not one with steps of at most 1.
example : IsCut (fun | 0 => 0 | 1 => 1 / 2 | _ => 2 : Nat → Fraction) 2 0 2 (3 / 2) := ⟨rfl, rfl, by decide, by decide⟩
example : ¬ IsCut (fun | 0 => 0 | 1 => 1 / 2 | _ => 2 : Nat → Fraction) 2 0 2 1 := fun h => absurd (h.narrow 1 (by decide)) (by decide)
-- A time may stand still, and what comes after the end doesn't count.
example : IsCut (fun | 0 => 0 | 1 => 0 | 2 => 2 | _ => 9 : Nat → Fraction) 2 0 2 2 := ⟨rfl, rfl, by decide, by decide⟩
example : IsCut (fun | 0 => 0 | 1 => 0 | 2 => 2 | _ => -9 : Nat → Fraction) 2 0 2 2 := ⟨rfl, rfl, by decide, by decide⟩

/-! ## A curve

`squareCurve` is the height t² over the times from 0 to 2: `true` is up and `false` is across. -/

#guard [0, 1 / 2, 2].map (squareCurve.place true) = [0, 1 / 4, 4]
#guard [0, 1 / 2, 2].map (squareCurve.place false) = [0, 1 / 2, 2]
#guard squareCurve.speed = 5
#guard squareCurve.reach = 10

#guard ([1 / 2, 1].map (middlePart.place true), middlePart.speed, middlePart.reach) = ([1 / 4, 1], 5, 5 / 2)

-- The bounds grow by a letter at a time: 10 for each; 5 times the size before; (0 + 2·5)·10, then (100 + 2·50)·10.
#guard [[], [true], [true, false], [true, true, false]].map squareCurve.size = [1, 10, 100, 1000]
#guard [[], [true], [true, false], [true, true, false]].map squareCurve.lastStep = [0, 5, 50, 500]
#guard [[], [true], [true, false], [true, true, false]].map squareCurve.spread = [0, 0, 100, 2000]
-- (0 + 1·5)·10, then (50 + 10·5)·10.
#guard [[], [true], [true, false]].map squareCurve.cornerSize = [0, 50, 1000]

/-- The times 0, 1/2 and 2. -/
private def unevenCut : Nat → Fraction
  | 0 => 0 | 1 => 1 / 2 | _ => 2

#guard [0, 1, 2].map (squareCurve.corners unevenCut · true) = [0, 1 / 4, 4]
#guard [0, 1, 2].map (squareCurve.corners unevenCut · false) = [0, 1 / 2, 2]
-- Its stairs: across and later up is 1/2·15/4, and up and later across 1/4·3/2.
#guard [[true], [false], [false, true], [true, false]].map (squareCurve.stairs unevenCut 2).entry = [4, 2, 15 / 8, 3 / 8]
#guard [[true], [false], [false, true]].map (squareCurve.stairs unevenCut 1).entry = [1 / 4, 1 / 2, 0]

-- The area under t² as a bracket, the word read last letter first. One box gives 0, two give 1, and four give
-- 1/2·(0 + 1/4 + 1 + 9/4). The distance to each side is 2·100 times the width of a box.
#guard firstThree (squareCurve.entryBracket [false, true]) = [(-400, 400), (-199, 201), (7 / 4 - 100, 7 / 4 + 100)]
-- Across and then up: two boxes give 1·3.
#guard (firstThree (squareCurve.entryBracket [true, false])).take 2 = [(-400, 400), (-197, 203)]
-- A length is exact from the start.
#guard firstThree (squareCurve.entryBracket [true]) = [(4, 4), (4, 4), (4, 4)]

-- The part from 1/2 to 1: two boxes give 1/4·(9/16 − 1/4), give or take 2·25 times the width of a box.
#guard (firstThree (middlePart.entryBracket [false, true])).take 2 = [(-25, 25), (5 / 64 - 25 / 2, 5 / 64 + 25 / 2)]
-- A box, across twice after up: four boxes give 1/2·(1/8 + 5/8), give or take 2·2000 times the width of a box.
#guard firstThree (squareCurve.entryBracket [false, false, true]) = [(-8000, 8000), (-4000, 4000), (3 / 8 - 2000, 3 / 8 + 2000)]

-- The curve's own lengths, and its faces as the numbers of these brackets. For no letter there is nothing.
example : squareCurve.layerAggregates.entry [] = 0 := rfl
example : squareCurve.layerAggregates.length true = BracketConstructiveReal.ofQ 4 :=
  (squareCurve.length_layerAggregates true).trans (congrArg BracketConstructiveReal.ofQ (by decide))
example : squareCurve.layerAggregates.length false = BracketConstructiveReal.ofQ 2 :=
  (squareCurve.length_layerAggregates false).trans (congrArg BracketConstructiveReal.ofQ (by decide))
example : squareCurve.layerAggregates.face true false = BracketConstructiveReal.mk (squareCurve.entryBracket [false, true]) := rfl

/-! ## What fractions close in on -/

-- 4, 3/2, 2, 2, … closes in on 2, inside the bracket 1 to 4, 3/2 to 3, 2. A 2 at every step doesn't close in on 5.
example : ClosesOn (BracketConstructiveReal.mk two) (fun | 0 => 4 | 1 => 3 / 2 | _ => 2) :=
  ⟨two, rfl, fun | 0 => ⟨by decide, by decide⟩
                 | 1 => ⟨by decide, by decide⟩
                 | _ + 2 => (by decide : (2 : Fraction) ≤ 2 ∧ (2 : Fraction) ≤ 2)⟩
example : ¬ ClosesOn (BracketConstructiveReal.ofQ 5) (fun _ => (2 : Fraction)) := fun ⟨X, isFive, holdsTwo⟩ => by
  obtain ⟨m, narrow⟩ := X.narrows 1 (by decide)
  have aboveFive : 5 ≤ X.hi m := (BracketConstructiveReal.exact isFive).2 m
  have belowTwo : X.lo m ≤ 2 := (holdsTwo m).1
  constructive_linarith

/-! ## The undo, one layer at a time -/

-- Lengths 2 across (false) and 3 up (true), 5 for across and then up, and nothing else. On dial 1 the lengths undo to −2 and −3. Each pair then needs
-- what the lengths make: across and then up −5 − 2·(−3) = 1, the other way round −3·(−2) = 6, across twice −2·(−2) = 4. Three letters,
-- across, up, across: −(2·6 + 5·(−2)) = −2.
private def smallWalk : LayerAggregates Int Bool where
  entry | [false] => 2 | [true] => 3 | [false, true] => 5 | _ => 0
  empty := rfl
private def smallWalkUndone : LayerAggregates Int Bool := (smallWalk.invertible 1).inverse
#guard [[], [false], [true], [false, true], [true, false], [false, false], [false, true, false]].map smallWalkUndone.entry = [0, -2, -3, 1, 6, 4, -2]
-- From both sides, and on dial 2 across and then up is −5 − 2·2·(−3) = 7.
#guard [[false, true], [true, false], [false, true, false]].map (compose 1 smallWalkUndone smallWalk).entry = [0, 0, 0]
#guard (smallWalk.invertible 2).inverse.entry [false, true] = 7
