/-
  Tests of Lean_4_1_7_6__NetIsKept: the area between arrows, what comes in and what is sent on, the net, and the area swept across a moment.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_6__NetIsKept

open NetIsKept Moves CircleOp NumberJobs

/-- An arrow's two parts, to compare. -/
def twoParts (z : ComplexNumber Fraction) : Fraction × Fraction := (z.re, z.im)

-- From right to up is a quarter turn forward, and back it counts less than nought. An arrow has no area with itself, longer or turned round.
#guard areaBetween (⟨2, 0⟩ : ComplexNumber Fraction) ⟨0, 3⟩ = 6 ∧ areaBetween (⟨0, 3⟩ : ComplexNumber Fraction) ⟨2, 0⟩ = -6 ∧ areaBetween (⟨1, 2⟩ : ComplexNumber Fraction) (scaledBy (-3) ⟨1, 2⟩) = 0 ∧ twoParts (scaledBy (-3) ⟨1, 2⟩) = (-3, -6)

/-- Three events: 0 can reach 1 and 2 by light, and 1 and 2 are far apart. -/
def firstReading : Nat → Fraction := fun event => [0, 1, 3].getD event 0
/-- Their second light reading. -/
def secondReading : Nat → Fraction := fun event => [0, 4, 2].getD event 0
/-- 0 and 1 get an arrow from the start, 2 gets none. -/
def startsWith : Nat → ComplexNumber Fraction := fun event => [⟨1, 0⟩, ⟨0, 1⟩].getD event ⟨0, 0⟩
/-- Hops by light, and every stop weighs minus two. -/
def threeSent : Nat → ComplexNumber Fraction := sentInOrder (lightHop firstReading secondReading) startsWith fun _ => -2

#guard [(0, 1), (0, 2), (1, 2), (2, 1), (1, 0), (0, 0)].map (fun (a, b) => (lightHop firstReading secondReading a b : Fraction)) = [1, 1, 0, 0, 0, 0]
-- 0 sends (1, 0). At 1 that comes in, so it sends (0, 1) less twice (1, 0). At 2 it comes in too, and is sent on turned round and doubled.
#guard twoParts (threeSent 0) = (1, 0) ∧ twoParts (threeSent 1) = (-2, 1) ∧ twoParts (threeSent 2) = (-2, 0) ∧ twoParts (arrowAt [0, 1, 2] (lightHop firstReading secondReading) threeSent 2) = (1, 0)
-- The net: nought with 0 alone, then 1 from the start's arrow at 1, and the stop at 2 adds nothing.
#guard [[0], [0, 1], [0, 2], [0, 1, 2], [2, 1, 0]].map (fun already => netAmong already (lightHop firstReading secondReading) threeSent) = [0, 1, 0, 1, 1]

-- Right and then up and home: half a square of side one, so twice its area is 1. The other way round it is less than nought.
#guard twiceAreaOfWalk ([⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩] : List (ComplexNumber Fraction)) = 1 ∧ twiceAreaOfWalk ([⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩] : List (ComplexNumber Fraction)) = -1 ∧ twiceAreaOfWalk ([] : List (ComplexNumber Fraction)) = 0

/-- The light lines of all three, late: the left-going ones (0, 2, 1 by the second reading) are far to the left of the right-going ones (2, 1, 0). -/
def lateLines : List (Bool × ComplexNumber Fraction) := [(true, threeSent 0), (true, threeSent 2), (true, threeSent 1), (false, -threeSent 2), (false, -threeSent 1), (false, -threeSent 0)]
/-- The same lines, some not yet crossed. -/
def earlyLines : List (Bool × ComplexNumber Fraction) := [(true, threeSent 0), (false, -threeSent 2), (true, threeSent 2), (false, -threeSent 1), (true, threeSent 1), (false, -threeSent 0)]

-- What is swept is twice the net, crossed or not. Going left: (1, 0), (-2, 0), (-2, 1) sweeps 1·1 - 2·1 = -1. Going right: (2, 0), (2, -1), (-1, 0) sweeps -2 - 1 = -3. The difference is 2.
#guard areaSweptAcross 0 lateLines = 2 ∧ areaSweptAcross 0 earlyLines = 2 ∧ twiceAreaOfWalk (jumpsOneWay true lateLines) = -1 ∧ twiceAreaOfWalk (jumpsOneWay false lateLines) = -3
