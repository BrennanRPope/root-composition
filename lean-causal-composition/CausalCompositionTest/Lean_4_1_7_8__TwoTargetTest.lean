/-
  Tests of Lean_4_1_7_8__TwoTargetTest: rounding away from nought, the gap on a level leg, the neutron's number, the window's edges, and the rigged counts.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_8__TwoTargetTest

open TwoTargetTest Moves

-- Away from nought on both sides; a whole number stays.
#guard ([7 / 2, -7 / 2, 3, 0, 1 / 10] : List Fraction).map wholeNumberAwayFromNought = [4, -4, 3, 0, 1]

/-- A small experiment: light speed 1, things fall at one eighth, roads at 0 and 2, a leg of time 5 and place 3 (four ticks), and ten and a half hundredths for a tick. -/
def smallExperiment : Experiment where
  speedOfLight := 1
  lightScale := 1
  light := by decide +kernel
  fallRate := 1 / 8
  lowRoad := 0
  highRoad := 2
  levelLeg := ⟨5, 3⟩
  legTicks := 4
  whole := by decide +kernel
  hundredthsOfRadianForOneTick := 21 / 2

-- At height 2 a tick counts 1 + 2/8, so the leg's four ticks count 5 up high and 4 below. The gap is 1, and 10.5 is rounded up to 11.
#guard countWithGainTypedIn smallExperiment 1 2 ⟨5, 3⟩ = 5 ∧ gapOfLevelLeg smallExperiment (countWithGainTypedIn smallExperiment 1) = 1
#guard ([1, 2, -1, 0] : List Fraction).map (fun share => neutronNumber smallExperiment (countWithGainTypedIn smallExperiment share)) = [11, 21, -11, 0]
-- Starting at two: the same gain on top of 2.
#guard countThatStartsAtTwo smallExperiment 2 SpeedRuler.tick = 9 / 4
-- Right on a wait, and on the leg the observer's time at any height.
#guard countRightOnWaitAndBlindOnLeg smallExperiment 2 SpeedRuler.tick = 5 / 4 ∧ countRightOnWaitAndBlindOnLeg smallExperiment 2 ⟨5, 3⟩ = 5 ∧ countRightOnWaitAndBlindOnLeg smallExperiment 0 ⟨5, 3⟩ = 5

-- The window's edges are in, and one step past them is out.
#guard [22124, 22125, 22398, 22399].map (fun number => decide (MeetsNeutronTarget number)) = [false, true, true, false]
-- A tenth of a metre at 2104.72 metres a second is 4.7512 times 10 to the minus five seconds, so about 4.7512 times 10 to the nineteen ticks.
#guard 47512 * 10 ^ 15 ≤ ticksOfLevelLeg ∧ ticksOfLevelLeg ≤ 47513 * 10 ^ 15
