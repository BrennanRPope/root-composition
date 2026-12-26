/-
  Tests of Lean_3_3_3_4_21__HiddenOrderGivesThePull: the tick of a pull on two dials, and tables that hide or show the order.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_21__HiddenOrderGivesThePull

open CircleOp Moves OwnZeroTick HiddenOrderGivesThePull

/-- What a step reads, from four values: before, now, left, right. -/
def reads {X : Type} (before now left right : X) : Read → X
  | .before => before
  | .now => now
  | .left => left
  | .right => right

/-- The value a rule writes far away first and then here, and the value it writes here first and then far away. -/
def bothOrders {ι X : Type} (f : (ι → X) → X) (T : ι → ι → X) : X × X := (f fun near => f (T near), f fun far => f fun near => T near far)

/-- The straight pull toward both neighbours, on whole numbers. -/
def pullOfLeftAndRight (x l r : Int) : Int := (l - x) + (r - x)

/-- The product of the two gaps: a bent pull. -/
def productOfGaps (x l r : Int) : Int := (l - x) * (r - x)

/-- The one table of the proof: nothing here has moved, and the left neighbour is tied to a far clock that goes from u to z, the right one to a clock that goes from v to y. -/
def farClocksMoving (u z v y : Int) (near : Read) : Read → Int :=
  match near with
  | .before | .now => fun _ => 0
  | .left => reads u z z z
  | .right => reads v y y y

-- Before 2, now 5, left 4, right 9: the clock goes on to 8, and the gaps −1 and 4 pull it by 3.
#guard tick intSteps pullOfLeftAndRight (reads 2 5 4 9) = 11

-- No pull at all: the clock coasts from 2 through 5 to 8, whatever the neighbours say.
#guard tick intSteps (fun _ _ _ => 0) (reads 2 5 100 (-100)) = 8

-- Dial 1, step 1. A clock that coasts from 1 (one step) through 3 (two steps) goes on to 7 (three steps), not to 5.
#guard (let D := valuesWithCountsOnDial (InvertibleOnDial.ofSlopeNeZero (1 : Fraction) 1 (by decide)); (tick D (fun _ _ _ => D.zero) (reads (D.ofSteps 1) (D.ofSteps 2) D.zero D.zero)).value) = 7

-- The same dial, whose values are 0, 1, 3, 7, 15. Here nothing has moved, and the left neighbour is tied to a far clock that goes 0, 1. Pull by the gap to it, ⊖x ∘ l: the far clock coasts on to two steps, so 3 one way; the pull of one step coasts on to two, so 3 the other.
#guard (let D := valuesWithCountsOnDial (InvertibleOnDial.ofSlopeNeZero (1 : Fraction) 1 (by decide)); let both := bothOrders (tick D fun x l _ => D.op (D.undo x) l) (fun near => (farClocksMoving 0 1 0 0 near · |> D.ofSteps)); (both.1.value, both.2.value)) = (3, 3)

-- Bend it: pull by the gap's steps times themselves. Two steps pull by four, so 15 one way; one step pulls by one and coasts on to two, so 3 the other. The order shows on this dial too.
#guard (let D := valuesWithCountsOnDial (InvertibleOnDial.ofSlopeNeZero (1 : Fraction) 1 (by decide)); let both := bothOrders (tick D fun x l _ => D.ofSteps ((D.toSteps l - D.toSteps x) * (D.toSteps l - D.toSteps x))) (fun near => (farClocksMoving 0 1 0 0 near · |> D.ofSteps)); (both.1.value, both.2.value)) = (15, 3)

-- Gaps −1 and 4 pull by 3 toward both neighbours, and by −4 as a product.
#guard pullInSteps intSteps pullOfLeftAndRight (-1, 4) = 3
#guard pullInSteps intSteps productOfGaps (-1, 4) = -4

-- The far clocks go 0, 1 and 0, 1, and coast on to 2 and 2. The straight pull: 2·2 − 0 = 4 one way and 2 + 2 = 4 the other.
#guard bothOrders (tick intSteps pullOfLeftAndRight) (farClocksMoving 0 1 0 1) = (4, 4)

-- The same table with the product of the gaps: 2·2 = 4 one way, 2·1 − 0 = 2 the other. The order shows.
#guard bothOrders (tick intSteps productOfGaps) (farClocksMoving 0 1 0 1) = (4, 2)

-- Odd or even: 2 is even, so 0 one way, and 2·1 − 0 = 2 the other. A clock that coasts shows it.
#guard bothOrders (tick intSteps oddOrEven) (farClocksMoving 0 1 0 1) = (0, 2)

-- The edge: far clocks that don't move, u = z, never show anything, even for a bent pull: 3·2 = 6 both ways.
#guard bothOrders (tick intSteps productOfGaps) (farClocksMoving 3 3 2 2) = (6, 6)
