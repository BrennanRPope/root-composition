/-
  Tests of Lean_4_1_7_1__BentPaths: paths, their ticks, their ends, what a turn costs under each rival, and the area under a path.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_1__BentPaths

open BentPaths TicksAlongAPath Moves CircleOp

/-- Out for four ticks at three fifths of light speed, and back for four. -/
def outAndBack : List Leg := [⟨⟨5, 3⟩, 4⟩, ⟨⟨5, -3⟩, 4⟩]

/-- One wave of the page's picture, fourteen legs of one tick each. The speeds go 4/5, 3/5, 5/13, 0 and down the other side, then the same below. -/
def wave : List Leg :=
  let hump (side : Fraction) : List Leg := ([(5 / 3, 4 / 3), (5 / 4, 3 / 4), (13 / 12, 5 / 12), (1, 0), (13 / 12, -5 / 12), (5 / 4, -3 / 4), (5 / 3, -4 / 3)] : List (Fraction × Fraction)).map fun way => ⟨⟨way.1, side * way.2⟩, 1⟩
  hump 1 ++ hump (-1)

/-- A clock that reads one for each tick: the whole root of the product of the light readings. -/
def plainClock (step : SpeedRuler.V) : Fraction := ruleOfOneMark 1 1 (· + ·) 0 1 step

-- Ten units of time and eight ticks. The wave takes eighteen units of time, comes home, and has fourteen ticks, one to each leg.
#guard ticksOfLegs outAndBack = 8 ∧ (endOfPath ⟨0, 0⟩ outAndBack).x = 10 ∧ (endOfPath ⟨0, 0⟩ outAndBack).y = 0
#guard ticksOfLegs wave = 14 ∧ (endOfPath ⟨0, 0⟩ wave).x = 18 ∧ (endOfPath ⟨0, 0⟩ wave).y = 0
#guard wave.all fun leg => decide (WholeTicks 1 leg.step leg.ticks)
-- Half way along, after one hump, the wave is back on the line. Starting elsewhere moves the end by as much.
#guard (endOfPath ⟨2, 7⟩ (wave.take 7)).x = 11 ∧ (endOfPath ⟨2, 7⟩ (wave.take 7)).y = 7
-- Waiting: three ticks, one at a time. No ticks is no path.
#guard ticksOfLegs (waitFor 3) = 3 ∧ (endOfPath ⟨1, 2⟩ (waitFor 3)).x = 4 ∧ (waitFor 0).length = 0

-- With free turns the clock reads 8 and 14. No path reads nothing.
#guard countAlong plainClock (fun _ _ _ => 0) ⟨0, 0⟩ outAndBack = 8 ∧ countAlong plainClock (fun _ _ _ => 0) ⟨0, 0⟩ wave = 14 ∧ countAlong plainClock (fun _ _ _ => 5) ⟨0, 0⟩ [] = 0
-- At one tick a corner the wave has twelve corners, since the two legs in the middle go the same way: 26, more than the 18 of the clock at home.
#guard countAlong plainClock costAtEachCorner ⟨0, 0⟩ wave = 26 ∧ countAlong plainClock costAtEachCorner ⟨0, 0⟩ (waitFor 18) = 18
-- A turn may cost by where it is: here the time on the observer's clock, 5 at the turn.
#guard countAlong plainClock (fun here _ _ => here.x) ⟨0, 0⟩ outAndBack = 13
-- It is told the leg before and then the leg after: 3 and -3 to the side here, so 8 and 3, or 8 and -3.
#guard countAlong plainClock (fun _ before _ => before.y) ⟨0, 0⟩ outAndBack = 11 ∧ countAlong plainClock (fun _ _ after => after.y) ⟨0, 0⟩ outAndBack = 5

-- (5, 3) to (5, -3) spans 5·(-3) - 3·5 = -30. Straight on spans nothing.
#guard signedArea ⟨5, 3⟩ ⟨5, -3⟩ = -30 ∧ signedArea ⟨5, 3⟩ ⟨10, 6⟩ = 0
-- By sharpness: 900 over 16·16. A turn from rest to (5, 3) costs 9 over 16.
#guard costBySharpness ⟨0, 0⟩ ⟨5, 3⟩ ⟨5, -3⟩ = 225 / 64 ∧ costBySharpness ⟨0, 0⟩ ⟨1, 0⟩ ⟨5, 3⟩ = 9 / 16
#guard areaAtCorner ⟨0, 0⟩ ⟨5, 3⟩ ⟨5, -3⟩ = -15 ∧ areaAtCorner ⟨0, 0⟩ ⟨5, -3⟩ ⟨5, 3⟩ = 15
-- Out and back encloses a triangle of area 15 with the straight line. The two humps of the wave cancel.
#guard areaUnderPath ⟨0, 0⟩ outAndBack = -30 ∧ areaUnderPath ⟨0, 0⟩ wave = 0
#guard (turnByArea outAndBack).1.im = -1 ∧ (turnByArea wave).1.re = 1
