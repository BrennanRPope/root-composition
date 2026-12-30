/-
  Tests of Lean_4_1_7_10__TicksRoundALoop: a carried place, a leg's triangle, areas gone round and swept, roads run back, and counts that read the same both ways.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_10__TicksRoundALoop

open TicksRoundALoop Moves CircleOp

/-- The three readings of a place, to compare. -/
def readingsOfPlace (place : Place) : List Fraction := [place.across, place.up, place.along]

/-- The turn of the 3-4-5 triangle: cosine 3/5, sine 4/5. -/
def leaning : UnitCircle Fraction := ⟨⟨3 / 5, 4 / 5⟩, by decide +kernel⟩

-- (5, 0) goes to (3, 4), and (0, 5) to (-4, 3). The reading along the axis stays.
#guard readingsOfPlace (carriedBySpin leaning ⟨5, 0, 7⟩) = [3, 4, 7] ∧ readingsOfPlace (carriedBySpin leaning ⟨0, 5, 7⟩) = [-4, 3, 7]
-- 3, 4 and 12 across, up and along make 13.
#guard distanceSquare ⟨1, 1, 1⟩ ⟨4, 5, 13⟩ = 169

-- From (5, 0) to (0, 5) the triangle is 25/2, so twice it is 25. Going back it is less than nought.
#guard areaTwiceSwept ⟨5, 0, 0⟩ ⟨0, 5, 9⟩ = 25 ∧ areaTwiceSwept ⟨0, 5, 9⟩ ⟨5, 0, 0⟩ = -25 ∧ areaTwiceSwept ⟨5, 0, 0⟩ ⟨8, 0, 0⟩ = 0
-- On the ground 50. The goal is carried to (-4, 3), so the length squared is 81 + 9 = 90. That is 50 + 0 + 2·(4/5)·25, and going back it is 50 - 40.
#guard distanceSquare ⟨5, 0, 0⟩ (carriedBySpin leaning ⟨0, 5, 0⟩) = 90 ∧ distanceSquare ⟨0, 5, 0⟩ (carriedBySpin leaning ⟨5, 0, 0⟩) = 10 ∧ sameBothWays leaning ⟨5, 0, 0⟩ ⟨0, 5, 0⟩ = 50
-- Going straight out, from (5, 0) to (10, 0), the part that is the same both ways is 25 + 2·(2/5)·50.
#guard sameBothWays leaning ⟨5, 0, 0⟩ ⟨10, 0, 0⟩ = 65

/-- A leg with these ticks. The time and the turn aren't read below. -/
def legTo (stop : Place) (forth back : Nat) : RoadLeg := ⟨stop, 1, 1, forth, back⟩
/-- Three sides of a box, 4 wide and 3 high, from the axis. -/
def threeSides : List RoadLeg := [legTo ⟨4, 0, 0⟩ 5 7, legTo ⟨4, 3, 0⟩ 6 9, legTo ⟨0, 3, 0⟩ 2 2]
/-- The whole box. -/
def box : List RoadLeg := threeSides ++ [legTo ⟨0, 0, 0⟩ 1 4]
/-- A figure of eight: the unit box to the right and up, and then the one to the left and up, the other way round. -/
def twoLoops : List RoadLeg := [legTo ⟨1, 0, 0⟩ 1 1, legTo ⟨1, 1, 0⟩ 1 1, legTo ⟨0, 1, 0⟩ 1 1, legTo ⟨0, 0, 0⟩ 1 1, legTo ⟨-1, 0, 0⟩ 1 1, legTo ⟨-1, 1, 0⟩ 1 1, legTo ⟨0, 1, 0⟩ 1 1, legTo ⟨0, 0, 0⟩ 1 1]

#guard ticksForth box = 14 ∧ ticksBack box = 22 ∧ wayRoundPart box = 4 ∧ wayRoundPart [] = 0
#guard readingsOfPlace (endOfRoad ⟨0, 0, 0⟩ threeSides) = [0, 3, 0] ∧ readingsOfPlace (endOfRoad ⟨8, 8, 8⟩ []) = [8, 8, 8]
-- The box's area is 12, wherever the axis is, though more is swept from an axis outside it: from (0, 0) moved to (0, 10) the sides sweep -20, 6, 26 and 0.
#guard areaRound ⟨0, 0, 0⟩ box = 12 ∧ areaSwept ⟨0, 0, 0⟩ box = 12
#guard areaRound (shifted ⟨0, 10, 0⟩ ⟨0, 0, 0⟩) (shiftedRoad ⟨0, 10, 0⟩ box) = 12 ∧ areaSwept (shifted ⟨0, 10, 0⟩ ⟨0, 0, 0⟩) (shiftedRoad ⟨0, 10, 0⟩ box) = 52
-- One loop with the spin and one against it: nothing gone round, and two swept.
#guard areaRound ⟨0, 0, 0⟩ twoLoops = 0 ∧ areaSwept ⟨0, 0, 0⟩ twoLoops = 2

-- Run backwards, the road starts at (0, 3), ends at the axis, and its ticks change places.
#guard readingsOfPlace (endOfRoad ⟨0, 3, 0⟩ (runBackwards ⟨0, 0, 0⟩ threeSides)) = [0, 0, 0] ∧ ticksForth (runBackwards ⟨0, 0, 0⟩ threeSides) = 18 ∧ ticksBack (runBackwards ⟨0, 0, 0⟩ threeSides) = 13
-- Three sides, and home along the fourth: the box again. Its way-round part is 5/2 less that of the road straight up, 1.
#guard areaRound ⟨0, 0, 0⟩ (loopOfTwoRoads ⟨0, 0, 0⟩ threeSides [legTo ⟨0, 3, 0⟩ 3 5]) = 12 ∧ wayRoundPart (loopOfTwoRoads ⟨0, 0, 0⟩ threeSides [legTo ⟨0, 3, 0⟩ 3 5]) = 3 / 2

-- Slowness 1/10 on an area of 12, and unevenness 1/100 + 1/10 · 11/10 on 12 swept, times 2·1·5: 10·(6/5 + 36/25).
#guard leftover 1 5 (11 / 10) (1 / 100) (1 / 10) ⟨0, 0, 0⟩ box = 132 / 5
-- 20 of time for 18 ticks both ways: 40/18 lies within 1/9 of 10/9 · 2, and within nothing of 20/9 · 1.
instance (timeOfTick spread time : Fraction) (forth back : Nat) : Decidable (EvenPace timeOfTick spread time forth back) := inferInstanceAs (Decidable (_ ∧ _))
#guard EvenPace (20 / 9) 0 20 8 10 ∧ EvenPace 2 (2 / 9) 20 8 10 ∧ ¬ EvenPace 2 (1 / 9) 20 8 10

-- A hill that is as high as `up`: the sides of the box are at 0, 3/2, 3 and 3/2 on the way, for a time of 1 each. Read back, the same.
#guard countThereBy (hill Place.up) ⟨0, 0, 0⟩ box = 6 ∧ countBackBy (hill Place.up) ⟨0, 0, 0⟩ box = 6
-- A rule that hears the way: the triangle itself.
#guard countThereBy (fun start stop _ => areaTwiceSwept start stop) ⟨0, 0, 0⟩ box = 24 ∧ countBackBy (fun start stop _ => areaTwiceSwept start stop) ⟨0, 0, 0⟩ box = -24
#guard squareByOwnSpeed (1 / 4) ⟨0, 0, 0⟩ ⟨3, 4, 0⟩ 5 = 75 / 4
