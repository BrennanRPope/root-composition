/-
  Tests of Lean_3_3_3_4_22__HiddenOrderAndAverages: the pull of an average against the average of the pulls, over the runs that two far readings leave.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_22__HiddenOrderAndAverages

open CircleOp Moves OwnZeroTick HiddenOrderGivesThePull HiddenOrderAndAverages

/-- The product of the two gaps: a bent pull. -/
def gapProduct (gaps : Int × Int) : Int := gaps.1 * gaps.2

/-- The straight pull toward both neighbours. -/
def gapSum (gaps : Int × Int) : Int := gaps.1 + gaps.2

-- What 2.11 adds up: the pull of each run's average. Rest 0, steps of 1. The flat reading leaves the corners, and the products 1, −1, −1, 1 total 0.
#guard sumOver gapProduct (pairReadings 0 0 1 1 pairFrameFlat) = 0
-- The joined one leaves two runs at the middle and two corners: 0 + 0 − 1 − 1. The far reading shows.
#guard sumOver gapProduct (pairReadings 0 0 1 1 pairFrameJoined) = -2
-- The straight pull totals 0 both ways.
#guard (sumOver gapSum (pairReadings 0 0 1 1 pairFrameFlat), sumOver gapSum (pairReadings 0 0 1 1 pairFrameJoined)) = (0, 0)

-- The average of the pulls, in half steps: the two tied runs average the products 1 and 1, so 2 half steps each, and nothing shows.
#guard pairFrameJoined.map (averageOfPullsInHalfSteps gapProduct 0 0 1 1) = [2, 2, -2, -2]
#guard pairFrameFlat.map (averageOfPullsInHalfSteps gapProduct 0 0 1 1) = [2, -2, -2, 2]

-- The spread of the left gap around rest 5 with steps of 3: nothing in a definite run, 9 in the two tied ones.
#guard pairFrameFlat.map (varianceOfLeftGap 5 3) = [0, 0, 0, 0]
#guard pairFrameJoined.map (varianceOfLeftGap 5 3) = [9, 9, 0, 0]
-- The edge: a neighbour that doesn't move has no spread, however the far cell is read.
#guard pairFrameJoined.map (varianceOfLeftGap 5 0) = [0, 0, 0, 0]

-- Between the steps: even gaps pull by themselves, and odd ones by one too many, below zero too.
#guard [pullBetweenSteps 0 2 0, pullBetweenSteps 0 1 0, pullBetweenSteps 0 (-1) 0, pullBetweenSteps 0 (-2) 0] = [2, 2, 0, -2]

-- The squared gap: 3 steps ahead and 3 behind pull alike.
#guard (squaredGap 1 4 0, squaredGap 4 1 0) = (9, 9)

/-- Three clocks, one in each run, that go from 0 to 0, from 0 to 3 and from 0 to 6, with their neighbours level. -/
def threeRuns : List (Read → Int) := [fun _ => 0, fun i => if i matches .before then 0 else 3, fun i => if i matches .before then 0 else 6]

-- Their average goes from 0 to 3, and so on to 6; the three go on to 0, 6 and 12, which average to 6.
example : IsAverageOfRuns intSteps threeRuns (fun i => if i matches .before then 0 else 3) := fun i => by cases i <;> decide
#guard threeRuns.map (tick intSteps fun _ _ _ => 0) = [0, 6, 12]
#guard tick intSteps (fun _ _ _ => 0) (fun i => if i matches .before then 0 else 3) = 6

/-- Dial 1 with step 1: the counts 0, 1, 2 stand at the values 0, 1, 3. -/
def dialOne := valuesWithCountsOnDial (InvertibleOnDial.ofSlopeNeZero (1 : Fraction) 1 (by decide))

-- Averages are of counts: the runs at the counts 0 and 2 hold the values 0 and 3. Their average is the count 1, the value 1, and not the values' own average of one and a half.
#guard [dialOne.ofSteps 0, dialOne.ofSteps 1, dialOne.ofSteps 2].map (fun reading => reading.value) = [0, 1, 3]
example : IsAverageOfRuns dialOne [fun _ : Read => dialOne.ofSteps 0, fun _ => dialOne.ofSteps 2] (fun _ => dialOne.ofSteps 1) := fun _ => by simp only [List.map_cons, List.map_nil, dialOne.to_of]; rfl

-- The edge: no runs at all. Anything is an average of nothing, and nothing is asked of the rule.
example : IsAverageOfRuns intSteps [] (fun _ : Read => (7 : Int)) := fun i => by cases i <;> decide
