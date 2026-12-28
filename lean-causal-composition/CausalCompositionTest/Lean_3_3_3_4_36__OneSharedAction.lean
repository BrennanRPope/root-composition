/-
  Worked values for 3.3.3.4.36: what two things share in one action, and the table it gives two clocks. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_36__OneSharedAction

open OneSharedAction HiddenOrderGivesThePull OwnZeroTick

-- An action that isn't by the gap: ten times the place here, plus the product of the two places. From (1, 2) to (4, 7): 10 + 2 = 12, 47 with here moved it is 40 + 8 = 48,
-- with there moved 10 + 7 = 17, with both 40 + 28 = 68. So own parts 36 and 5, and 68 - 12 - 36 - 5 = 15 shared.
def mixed (x y : Int) : Int := 10 * x + x * y
#guard sharedStep mixed 1 4 2 7 == 15
-- Nobody moves, or only one side moves: nothing is shared. Going back shares the opposite.
#guard sharedStep mixed 1 1 2 7 == 0
#guard sharedStep mixed 1 4 2 2 == 0
#guard sharedStep mixed 4 1 2 7 == -15
#guard placeOnceMoved 1 4 false == 1 && placeOnceMoved 1 4 true == 4
#guard mixed (placeOnceMoved 1 4 true) (placeOnceMoved 2 7 true) == 12 + 36 + 5 + 15

-- By the gap: only x - y counts. The square of the gap shares even steps, the triangle numbers share a single step.
#guard byGap (fun d => d * d) 9 4 == 25 && byGap (fun d => d * d) 109 104 == 25
#guard sharedStep (byGap fun d => d * d) 0 1 0 1 == -2
#guard sharedStep (byGap fun d => d * d) 3 8 1 2 == -10
#guard sharedStep (byGap fun d => d * (d + 1) / 2) 0 1 0 1 == -1
-- A straight action shares nothing.
#guard sharedStep (byGap fun d => 7 * d + 3) 3 8 1 2 == 0

-- The table: 5 of its own here, 6 there, and the square of a gap of 4 - 1.
#guard actionTable intSteps (byGap fun d => d * d) (fun _ : Read => 5) (fun _ : Read => 6) (fun near => if near = .left then 4 else 0) (fun _ => 1) .left .now == 20
#guard actionTable intSteps (byGap fun d => d * d) (fun _ : Read => 5) (fun _ : Read => 6) (fun near => if near = .left then 4 else 0) (fun _ => 1) .right .now == 12
