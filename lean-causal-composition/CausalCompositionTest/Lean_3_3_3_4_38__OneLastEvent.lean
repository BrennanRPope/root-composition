/-
  Worked values for 3.3.3.4.38: paths through a log, their arrows, what an event sends on, little squares. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_38__OneLastEvent

open OneLastEvent

-- Two events, 2 written after 1: no event, 1 alone, 2 alone, both.
#guard pathsThrough [2, 1] == [[], [1], [2], [2, 1]]
#guard pathsThrough ([] : List Nat) == [[]]

-- Event 1 weighs 2 and event 2 weighs 3. News from 1 to 2 comes five times as strong, news of 1 to the reading seven times, and 1 is what comes straight.
def eventWeight (e : Nat) : Int := e + 1
def newsBetween (d e : Nat) : Int := if d = 1 ∧ e = 2 then 5 else 0
def newsAtReading (e : Nat) : Int := if e = 1 then 7 else 1
-- Path by path: 1, 7 · 2, 1 · 3, 1 · 3 · 5 · 2.
#guard (pathsThrough [2, 1]).map (arrowOfPath (fun _ => 1) eventWeight newsBetween 1 newsAtReading) == [1, 14, 3, 30]
#guard arrowsAdded (fun _ => 1) eventWeight newsBetween [2, 1] 1 newsAtReading == 48
-- Event 1 sends on 2 · 1, and event 2 sends on 3 · (1 + 5 · 2) = 33: 1 + 7 · 2 + 1 · 33 = 48.
#guard sentOn (fun _ => 1) eventWeight newsBetween [2, 1] 1 == 2 && sentOn (fun _ => 1) eventWeight newsBetween [2, 1] 2 == 33
-- In the wrong order the path through both is lost: 1 + 14 + 3.
#guard arrowsAdded (fun _ => 1) eventWeight newsBetween [1, 2] 1 newsAtReading == 18

-- An event is behind the far corner of its own square, and not behind the corners beside it or the near one.
#guard squareBehind (0, 0) (1, 1) && !squareBehind (0, 0) (1, 0) && !squareBehind (0, 0) (0, 1) && !squareBehind (0, 0) (0, 0)

-- An even log, two steps by two. It is written in order; read the other way round it isn't.
def evenLog : List (Int × Int) := [(1, 1), (1, 0), (0, 1), (0, 0)]
#guard decide (evenLog.Pairwise fun later earlier => squareBehind later earlier = false) && !decide (evenLog.reverse.Pairwise fun later earlier => squareBehind later earlier = false)
-- The same log, row after row, and one that isn't square: three steps by two. Weight 3 there: 1 + 6 · 3 + 3 · 9 = 46, and six events heard of.
#guard squaresInRows 2 2 == evenLog && squaresInRows 3 2 == [(2, 1), (2, 0), (1, 1), (1, 0), (0, 1), (0, 0)] && squaresInRows 0 2 == [] && squaresInRows 2 0 == []
#guard arrowAtCorner (fun _ => (3 : Int)) (squaresInRows 3 2) (3, 2) == 46 && TurnsMakeTheTick.overZigzags 3 2 (fun turns => (3 : Int) ^ turns) == 46
#guard LogOfEvents.actionOf (squaresInRows 3 2) (fun _ => (1 : Int)) (squareBehind · (3, 2)) == 6
-- Weight 3: nothing, four single events, and one path through (0, 0) and (1, 1): 1 + 12 + 9. The zigzags of two steps each way give the same.
#guard arrowAtCorner (fun _ => (3 : Int)) evenLog (2, 2) == 22 && TurnsMakeTheTick.overZigzags 2 2 (fun turns => (3 : Int) ^ turns) == 22
-- Four events heard of after two ticks.
#guard LogOfEvents.actionOf evenLog (fun _ => (1 : Int)) (squareBehind · (2, 2)) == 4
-- With the first event missing: 1 + 9, and nothing is left over round its square.
#guard arrowAtCorner (fun _ => (3 : Int)) (evenLog.take 3) (2, 2) == 10 && [(1, 1), (0, 0), (0, 1), (1, 0)].map (arrowAtCorner (fun _ => (3 : Int)) (evenLog.take 3)) == [1, 1, 1, 1]
