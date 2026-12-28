/-
  Worked values for 3.3.3.4.35: a small log of events, one view, and two clocks read since they last met. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_35__LogOfEvents

open LogOfEvents HiddenOrderGivesThePull HiddenOrderAndAverages OwnZeroTick OneHiddenOrder

-- Three events: 0 has clock false in it, 1 has clock true, 2 has both and reads the other two. An event writes one more than the sum of what it reads.
def small : EventLog Bool Nat Int where
  takesPart e i := if e == 2 then true else (e == 1) == i
  parents e := if e == 2 then [0, 1] else []
  rule _ values := values.sum + 1

#guard small.write 0 (fun _ => none) == some 1
-- The shared event waits until both parents are written, and then writes 1 + 5 + 1.
#guard small.write 2 (fun e => if e = 0 then some 1 else none) == none
#guard small.write 2 (fun e => if e = 0 then some 1 else if e = 1 then some 5 else none) == some 7
-- Views, with the latest birth first in the list: whichever of the first two came first, each clock went through its own and then the shared one.
#guard small.view false [2, 1, 0] == [0, 2]
#guard small.view false [2, 0, 1] == [0, 2]
#guard small.view true [2, 1, 0] == [1, 2]

-- The picture's clocks, in steps of two ticks and with the one that stayed as the far one: 0 and 0, 4 and 5, 9 and 9.
def here : Meeting → Int
  | .first => 0 | .second => 4 | .third => 9
def there : Meeting → Int
  | .first => 0 | .second => 5 | .third => 9
-- The left neighbour here at 10 against the far clock at 11 before and 12 now. Since the second meeting: 6 and 6, so level. Since the third: 1 and 3. Since the first: 10 and 11.
def shared (near far : Read) : Int := readingsAfterLastMeeting intSteps (fun _ => 10) (fun j => if j = .now then 12 else 11) here there (lastMeeting .left) near far
#guard shared .left .before == 0
#guard shared .left .now == -2
#guard shared .left .right == -1
#guard shared .right .before == -1
-- So only (left, before) is a step off the plain difference 10 - 11.
#guard behindThere .second .now
#guard !behindThere .third .before

-- The far tick turns the signs, ticks, and turns them back: for the pull by the square of the left gap at 0, 0, 3, 0 it is -9 where the tick gives 9.
def gap : Read → Int
  | .left => 3 | _ => 0
#guard tick intSteps squaredGap gap == 9
#guard farTick intSteps squaredGap gap == -9

-- An event behind both is counted once: three events with 2, 3 and 5 steps of action, the first behind here, the last behind there, the middle one behind both. 2 + 3 + 5, not 13.
def steps : Nat → Int
  | 0 => 2 | 1 => 3 | _ => 5
#guard (countIf true : Int) == 1 && (countIf false : Int) == 0
#guard actionOf [0, 1, 2] steps (· < 2) == 5
#guard actionOf [0, 1, 2] steps (0 < ·) == 8
#guard actionOf [0, 1, 2] steps (fun _ => false) == 0
#guard jointAction [0, 1, 2] steps (fun e (_ : Unit) => e < 2) (fun e (_ : Unit) => 0 < e) () () == 10
#guard jointAction [] steps (fun e (_ : Unit) => e < 2) (fun e (_ : Unit) => 0 < e) () () == 0

-- The small log for readings 7 here before, 9 now, 4 left, 0 right, and 1, 6, 2, 3 there, tied at left: one step more at (left, before) and nowhere else in that row or column.
def readingHere : Read → Int
  | .before => 7 | .now => 9 | .left => 4 | .right => 0
def readingThere : Read → Int
  | .before => 1 | .now => 6 | .left => 2 | .right => 3
def sharedAction (near far : Read) : Int := jointAction smallLog (smallAction readingHere readingThere) (pastHere .left) pastThere near far
#guard sharedAction .left .before == 4 + 1 + 1
#guard sharedAction .left .now == 4 + 6
#guard sharedAction .left .right == 4 + 3
#guard sharedAction .now .before == 9 + 1
#guard sharedAction .now .now == 9 + 6
-- What lies behind a clock's reading now is its reading before as well, and not the other way round.
#guard ownPast .before .now && !ownPast .now .before && !ownPast .left .now
#guard pastHere .left .earlier .left && !pastHere .left .earlier .now
#guard pastThere .earlier .before && pastThere .earlier .now && !pastThere .later .before
