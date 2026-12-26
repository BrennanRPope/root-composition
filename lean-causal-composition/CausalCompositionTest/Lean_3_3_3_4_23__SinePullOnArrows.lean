/-
  Tests of Lean_3_3_3_4_23__SinePullOnArrows: arrows in whole numbers and fractions, ticks and their two orders.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_23__SinePullOnArrows

open CircleOp Moves HiddenOrderGivesThePull SinePullOnArrows

/-- What a step with a left and a right neighbour reads. -/
def readings {X : Type} (before now left right : X) : Reading Bool → X
  | .before => before
  | .now => now
  | .beside false => left
  | .beside true => right

/-- The value a rule writes far away first and then here, and the value it writes here first and then far away. -/
def eitherOrder {ι X : Type} (f : (ι → X) → X) (T : ι → ι → X) : X × X := (f fun near => f (T near), f fun far => f fun near => T near far)

/-- The straight tick in whole numbers with the same strength toward both neighbours. -/
def straightTick (strength : Int) : (Reading Bool → ComplexNumber Int) → ComplexNumber Int := arrowTick (ComplexNumber.ofReal (2 - 2 * strength)) (fun _ => ComplexNumber.ofReal strength) [false, true]

-- The gap from 1 to i is a quarter turn: cosine 0, sine 1. Back again, the sine is −1.
#guard gap (1 : ComplexNumber Int) ComplexNumber.imaginaryUnit = ⟨0, 1⟩
#guard gap (ComplexNumber.imaginaryUnit : ComplexNumber Int) 1 = ⟨0, -1⟩

-- At rest with a neighbour a quarter turn ahead on the left and level on the right: 0·1 − 1 + (i + 1) = i. The sideways part is 1, one sine.
#guard straightTick 1 (readings 1 1 ComplexNumber.imaginaryUnit 1) = ⟨0, 1⟩
-- Both a quarter turn ahead: −1 + 2i, two sines, and the length is no longer one.
#guard straightTick 1 (readings 1 1 ComplexNumber.imaginaryUnit ComplexNumber.imaginaryUnit) = ⟨-1, 2⟩
-- A quarter turn ahead and a quarter turn behind: the sines cancel, and the arrow comes out turned about.
#guard straightTick 1 (readings 1 1 ComplexNumber.imaginaryUnit ⟨0, -1⟩) = ⟨-1, 0⟩
-- The edge: strength zero coasts. From 1 to i the next value is 2i − 1, straight on and not round.
#guard straightTick 0 (readings 1 ComplexNumber.imaginaryUnit 1 1) = ⟨-1, 2⟩

/-- Nothing here has moved; the left neighbour is tied to a far arrow that goes from 1 to i, the right one to 1. -/
def quarterTurnFarAway : Reading Bool → Reading Bool → ComplexNumber Int
  | .beside false => readings 1 ComplexNumber.imaginaryUnit ComplexNumber.imaginaryUnit ComplexNumber.imaginaryUnit
  | _ => fun _ => 1

-- Far first, the far arrow goes from 1 to i and on to i + i − 1, and here the straight tick is that plus 1 less 1. Here first, the ticks are 1, i, i and i, and the tick of those is i + i − 1.
#guard eitherOrder (straightTick 1) quarterTurnFarAway = (⟨-1, 2⟩, ⟨-1, 2⟩)
#guard eitherOrder (straightTick 2) quarterTurnFarAway = (⟨-3, 4⟩, ⟨-3, 4⟩)

/-- The arrow three fifths along and four fifths up: a clock in fractions. -/
def threeFourFive : Clock Fraction := ⟨⟨3 / 5, 4 / 5⟩, by decide⟩

-- Half a turn less the gap has the same sine, 4/5, and the other cosine.
#guard ((UnitCircle.quarterTurn : Clock Fraction) * UnitCircle.quarterTurn * threeFourFive⁻¹).1 = ⟨-3 / 5, 4 / 5⟩

/-- A pull that reads only the sine: a quarter turn for a sine of 4/5 on the left, else nothing. -/
def pullAtOneSine (gaps : Bool → Clock Fraction) : Clock Fraction := if (gaps false).1.im = 4 / 5 then UnitCircle.quarterTurn else 1

/-- Nothing here has moved; the left neighbour is tied to a far clock that goes from no turn to a quarter turn. -/
def clockFarAway (first second : Clock Fraction) : Reading Bool → Reading Bool → Clock Fraction
  | .beside false => readings first second second second
  | _ => fun _ => 1

-- From 3/5 + 4i/5 to the quarter turn, coasting on to −3/5 + 4i/5. Far first: the gap has sine 4/5, so i. Here first: the pulls are i, 1, 1, 1, and the tick of those is 1·1·(−i). The order shows.
#guard ((eitherOrder (clockTick pullAtOneSine) (clockFarAway threeFourFive UnitCircle.quarterTurn)).1.1, (eitherOrder (clockTick pullAtOneSine) (clockFarAway threeFourFive UnitCircle.quarterTurn)).2.1) = (⟨0, 1⟩, ⟨0, -1⟩)
-- The edge: no pull, and the two orders agree.
#guard ((eitherOrder (clockTick fun _ => 1) (clockFarAway threeFourFive UnitCircle.quarterTurn)).1.1, (eitherOrder (clockTick fun _ => 1) (clockFarAway threeFourFive UnitCircle.quarterTurn)).2.1) = (1, 1)

-- Squared distance from 1 to 3/5 + 4i/5: 4/25 + 16/25 = 4/5, which is 2·(1 − 3/5).
#guard ComplexNumber.squaredNorm ((1 : ComplexNumber Fraction) - threeFourFive.1) = 4 / 5

-- The table of the pushed tick: the left neighbour stands at a gap from a clock at rest, and the right one is level.
#guard [Reading.before, .now, .beside false, .beside true].map (fun i => (gapBesideClockAtRest (fun side => !side) threeFourFive i).1) = [1, 1, ⟨3 / 5, 4 / 5⟩, 1]
-- And a clock that went from no turn to 3/5 + 4i/5 with both neighbours level with it.
#guard [Reading.before, .now, .beside false, .beside true].map (fun i => (clockTurnedWithEachNeighbor threeFourFive i : Clock Fraction).1) = [1, ⟨3 / 5, 4 / 5⟩, ⟨3 / 5, 4 / 5⟩, ⟨3 / 5, 4 / 5⟩]
-- The straight tick at strength 1/2 toward the left neighbour alone, on that table: ⟨3/2 − 1 + 3/10, 2/5⟩. Its sine is half of 4/5, and a push along the arrow, which adds only to the first part, leaves that.
#guard arrowTick (ComplexNumber.ofReal (3 / 2)) (fun side => if side then 0 else ComplexNumber.ofReal (1 / 2)) [false, true] (fun i => (gapBesideClockAtRest (fun side => !side) threeFourFive i).1) = (⟨4 / 5, 2 / 5⟩ : ComplexNumber Fraction)
