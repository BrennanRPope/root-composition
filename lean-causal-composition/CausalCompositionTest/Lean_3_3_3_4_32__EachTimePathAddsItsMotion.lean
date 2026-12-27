/-
  Tests of Lean_3_3_3_4_32__EachTimePathAddsItsMotion: how far a clock moved, the clock whose paths are kept, crowds built on a dial, and the clock whose crowd doubles.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_32__EachTimePathAddsItsMotion

open EachTimePathAddsItsMotion TurnForEachTwoTimePaths OwnZeroTick

-- From 3 to 7 is 4 marks on, and from 7 to 3 is 4 back.
#guard moved intSteps 3 7 = 4 ∧ moved intSteps 7 3 = -4

-- The clock whose paths are kept went from 2 to 5. With no gaps it goes on to 8, with its left neighbour one mark ahead to 9, and with gaps of 2 and 1 behind to 5.
#guard pulledByBothGaps 2 5 5 5 = 8 ∧ pulledByBothGaps 2 5 6 5 = 9 ∧ pulledByBothGaps 2 5 3 4 = 5
-- With 3 paths there: nobody moves, one comes, and all three leave. The last asks for three to run through, and the others for none.
#guard [(5, 5), (6, 5), (3, 4)].map (fun (left, right) => crowdFollowsGaps 3 5 left right) = [3, 4, 0]
#guard [(5, 5), (6, 5), (3, 4)].map (fun (left, right) => leavingByGaps 5 left right) = [0, 0, 3]
-- A ring shows 5, 7 and 4, with 3, 6 and 2 paths. The gaps add up to 1, -5 and 4, so 4, 1 and 6 are there next: eleven, as before.
#guard (crowdFollowsGaps 3 5 7 4, crowdFollowsGaps 6 7 5 4, crowdFollowsGaps 2 4 7 5) = (4, 1, 6)

-- Crowds built in five steps. Dial 0: one comes each time. Dial 1: 0, 1, 3, 7, 15. Dial 2: 0, 1, 4, 13, 40.
#guard [0, 1, 2, 3, 4].map (crowdOnDial 0) = [0, 1, 2, 3, 4]
#guard [0, 1, 2, 3, 4].map (crowdOnDial 1) = [0, 1, 3, 7, 15]
#guard [0, 1, 2, 3, 4].map (crowdOnDial 2) = [0, 1, 4, 13, 40]

-- The clock went from 2 to 5. With no gap of one it goes on to 8, and with its left neighbour at 6 it goes to 9.
#guard pulledByOne 2 5 5 5 = 8 ∧ pulledByOne 2 5 6 5 = 9 ∧ pulledByOne 2 5 7 5 = 8 ∧ pulledByOne 2 5 5 6 = 8
-- At that gap 3 paths become 7, and at any other they stay 3.
#guard crowdDoubles 3 5 6 5 = 7 ∧ crowdDoubles 3 5 5 5 = 3 ∧ crowdDoubles 0 0 1 0 = 1
-- Its rate with nought to eight paths: how often the crowd doubled. The marks add the rates up: 0, 0, 1, 2, 4, 6.
#guard [0, 1, 2, 3, 4, 5, 6, 7, 8].map (rateAt marksOfDoublings) = [0, 1, 1, 2, 2, 2, 2, 3, 3]
#guard [0, 1, 2, 3, 4, 5].map marksOfDoublings = [0, 0, 1, 2, 4, 6]
-- It moved 2 with 3 paths, and next it moves 3 with 7. The second and the third path don't both add to the rate.
#guard moved intSteps 5 (pulledByOne 3 5 6 5) = rateAt marksOfDoublings (crowdDoubles 3 5 6 5)
