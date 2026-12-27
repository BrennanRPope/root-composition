/-
  Worked values for 3.3.3.4.34: the log of two clocks, one tied step, and the bent step on arrows. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_34__OneTiedStep

open OneTiedStep HiddenOrderGivesThePull HiddenOrderAndAverages OwnZeroTick OneHiddenOrder

-- The clock here read 0, 0 and its neighbours 2, 1; the clock there 0, 1 and 1, 2. The picture's numbers.
def readHere : Read → Int
  | .before => 0 | .now => 0 | .left => 2 | .right => 1
def readThere : Read → Int
  | .before => 0 | .now => 1 | .left => 1 | .right => 2
def squareTick : (Read → Int) → Int := tick intSteps squaredGap

-- A tick waits for all four readings: with one missing it writes nothing, with all it writes 2·0 − 0 + 2² = 4.
#guard tickOnceRead squareTick (fun i => some (readHere i)) == some 4
#guard tickOnceRead squareTick (fun i => if i = .right then none else some (readHere i)) == none
-- In the log a reading is there from the start, and a tick isn't. The clock there would write 2·1 − 0 + 0² = 2.
#guard writeOwn squareTick squareTick readHere readThere (.inr (some .now)) (fun _ => none) == some 1
#guard writeOwn squareTick squareTick readHere readThere (.inr none) (fun _ => none) == none
#guard ownRecord squareTick squareTick readHere readThere (.inl none) == 4
#guard ownRecord squareTick squareTick readHere readThere (.inr none) == 2
#guard readingsFirst.length == 8

-- The table with one tied step: here left, there before is 2 + 0 + 1; every other entry is the plain sum.
def tied : Read → Read → Int := oneTiedStep intSteps readHere readThere .left .before
#guard tied .left .before == 3
#guard tied .left .now == 3
#guard tied .right .before == 1
#guard tied .right .right == 3
-- The bent pull shows its order there, 1 one way and 3 the other. Untied it writes 4 + 2 both ways.
#guard squareTick (fun far => squareTick fun near => tied near far) == 1
#guard squareTick (fun near => squareTick (tied near)) == 3
#guard squareTick (fun far => squareTick fun near => readHere near + readThere far) == 6
#guard squareTick (fun near => squareTick fun far => readHere near + readThere far) == 6

-- Keep the first part if the second is nought.
#guard firstIfAlone (fun second => if second then 0 else 5) == 5
#guard firstIfAlone (fun second => if second then 2 else 5) == 0
