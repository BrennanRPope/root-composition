/-
  Tests of Lean_3_3_3_4_32__StrandsAreMotion: how far a clock moved, crowds built on a dial, and the clock whose crowd doubles.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_32__StrandsAreMotion

open StrandsAreMotion TurnForEachTwoStrands OwnZeroTick

-- From 3 to 7 is 4 marks on, and from 7 to 3 is 4 back.
#guard moved intSteps 3 7 = 4 ∧ moved intSteps 7 3 = -4

-- Crowds built in five steps. Dial 0: one comes each time. Dial 1: 0, 1, 3, 7, 15. Dial 2: 0, 1, 4, 13, 40.
#guard [0, 1, 2, 3, 4].map (crowdOnDial 0) = [0, 1, 2, 3, 4]
#guard [0, 1, 2, 3, 4].map (crowdOnDial 1) = [0, 1, 3, 7, 15]
#guard [0, 1, 2, 3, 4].map (crowdOnDial 2) = [0, 1, 4, 13, 40]

-- The clock went from 2 to 5. With no gap of one it goes on to 8, and with its left neighbour at 6 it goes to 9.
#guard pulledByOne 2 5 5 5 = 8 ∧ pulledByOne 2 5 6 5 = 9 ∧ pulledByOne 2 5 7 5 = 8 ∧ pulledByOne 2 5 5 6 = 8
-- At that gap 3 strands become 7, and at any other they stay 3.
#guard crowdDoubles 3 5 6 5 = 7 ∧ crowdDoubles 3 5 5 5 = 3 ∧ crowdDoubles 0 0 1 0 = 1
-- Its rate with nought to eight strands: how often the crowd doubled. The marks add the rates up: 0, 0, 1, 2, 4, 6.
#guard [0, 1, 2, 3, 4, 5, 6, 7, 8].map (rateAt marksOfDoublings) = [0, 1, 1, 2, 2, 2, 2, 3, 3]
#guard [0, 1, 2, 3, 4, 5].map marksOfDoublings = [0, 0, 1, 2, 4, 6]
-- It moved 2 with 3 strands, and next it moves 3 with 7. The second and the third strand don't both add to the rate.
#guard moved intSteps 5 (pulledByOne 3 5 6 5) = rateAt marksOfDoublings (crowdDoubles 3 5 6 5)
