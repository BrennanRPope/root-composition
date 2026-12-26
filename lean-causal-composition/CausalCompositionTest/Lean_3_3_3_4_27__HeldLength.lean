/-
  Tests of Lean_3_3_3_4_27__HeldLength: two hands, one new arrow, and a ring of three cells.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_27__HeldLength

open HeldLength SinePullOnArrows EvenHere TheTickMixesArrows HandsOnALine FarStepAndRest HiddenOrderForcesAdding TotalOfClocks

/-- Two hands: the first, then the second, each by its two parts. -/
def twoHands (x y u v : Int) : Fin 2 × Bool → Int := fun p => [[x, y], [u, v]].getD p.1.val [] |>.getD (if p.2 then 1 else 0) 0

/-- Read the first hand, turn it by (3, 4) and stretch it five times: 3x − 4y, 4x + 3y. -/
def turnFirst (w : Fin 2 × Bool → Int) : Bool → Int := fun b => if b then 4 * w (0, false) + 3 * w (0, true) else 3 * w (0, false) - 4 * w (0, true)

/-- Add the two hands. -/
def addHands (w : Fin 2 × Bool → Int) : Bool → Int := fun b => w (0, b) + w (1, b)

-- The place-by-place total: 1·3 + 2·4 = 11.
#guard crossTotal (fun b : Bool => if b then 2 else 1) (fun b => if b then 4 else 3) = 11

-- One hand read: (5, 0) goes to (15, 20) and (3, 4) to (−7, 24). Both have squares 625, and the second hand doesn't matter.
#guard [turnFirst (twoHands 5 0 0 5) false, turnFirst (twoHands 5 0 0 5) true] = [15, 20]
#guard [turnFirst (twoHands 3 4 4 3) false, turnFirst (twoHands 3 4 4 3) true] = [-7, 24]
#guard crossTotal (turnFirst (twoHands 5 0 0 5)) (turnFirst (twoHands 5 0 0 5)) = 625
#guard crossTotal (turnFirst (twoHands 3 4 4 3)) (turnFirst (twoHands 3 4 4 3)) = 625

-- Two hands read: added at right angles they give squares 50, added the same way 100.
#guard crossTotal (addHands (twoHands 5 0 0 5)) (addHands (twoHands 5 0 0 5)) = 50
#guard crossTotal (addHands (twoHands 5 0 5 0)) (addHands (twoHands 5 0 5 0)) = 100

-- The table of `turnFirst`, with no rest, passes the condition, and so it holds the length: the conditions can be met.
def turnFirstShare (b : Bool) (x : Fin 2 × Bool) : Int := if x.1 = 0 then (if b then (if x.2 then 3 else 4) else (if x.2 then -4 else 3)) else 0
#guard [false, true].map (restAndShares (fun _ => 0) turnFirstShare (twoHands 3 4 4 3)) = [-7, 24]
example : LengthHeld (restAndShares (fun _ => 0) turnFirstShare) := (length_held_if_and_only_if_columns_at_right_angles _ _).2 ⟨fun (i, b) => by revert i b; decide, fun (i, b) (j, c) => by revert i b j c; decide, by decide⟩

-- With a rest of (1, 0) the squares are 256 + 400 = 656 on one page and 36 + 576 = 612 on another: no longer held.
#guard crossTotal (restAndShares (fun b => if b then 0 else 1) turnFirstShare (twoHands 5 0 0 5)) (restAndShares (fun b => if b then 0 else 1) turnFirstShare (twoHands 5 0 0 5)) = 656
#guard crossTotal (restAndShares (fun b => if b then 0 else 1) turnFirstShare (twoHands 3 4 4 3)) (restAndShares (fun b => if b then 0 else 1) turnFirstShare (twoHands 3 4 4 3)) = 612

-- Put another hand in: only the second place changes.
#guard [((0 : Fin 2), false), (0, true), (1, false), (1, true)].map (withHand (twoHands 5 0 0 5) 1 fun b => if b then 4 else 3) = [5, 0, 3, 4]

/-- One neighbour, strength one: (neighbour − now). -/
def pullOfOne (w : Reading (Fin 1) × Bool → Int) : Bool → Int := fun b => w (.beside 0, b) - w (.now, b)

/-- Before, now and the neighbour. -/
def threeReadings (before now beside : Bool → Int) : Reading (Fin 1) × Bool → Int
  | (.before, b) => before b
  | (.now, b) => now b
  | (.beside _, b) => beside b

-- A clock at rest at (5, 0) with a neighbour at (0, 5): next = (5, 0) + (−5, 5) = (0, 5), squares 25. With the neighbour at (−5, 0): (−5, 0), squares 25.
-- From (3, 4) to (5, 0), the neighbour at (5, 0): (7, −4), squares 65.
#guard [false, true].map (pulledHand 1 pullOfOne (threeReadings (handAlong false) (handAlong false) (handAlong true))) = [0, 5]
#guard [false, true].map (pulledHand 1 pullOfOne (threeReadings (fun b => if b then 4 else 3) (handAlong false) (handAlong false))) = [7, -4]

-- The pull meets what the theorem asks: a zero of its own, and no look at what was shown before.
example : ∀ (shift : Bool → Int) w, pullOfOne (fun x => shift x.2 + w x) = pullOfOne w := fun shift w => funext fun b => by show shift b + w (.beside 0, b) - (shift b + w (.now, b)) = w (.beside 0, b) - w (.now, b); constructive_ring
example : DoesNotRead pullOfOne .before := fun w w' same => funext fun b => by show w _ - w _ = w' _ - w' _; rw [same (.beside 0, b) (fun h => nomatch h), same (.now, b) (fun h => nomatch h)]

-- A dial of six marks: the pull 2 + 3·gap trades places with a coasting clock with nothing over.
example : ∀ u z : Int, ∃ rounds, (2 + 3 * (2 * z - u)) - (2 * (2 + 3 * z) - (2 + 3 * u)) = 6 * rounds := fun u z => ⟨0, by constructive_ring⟩
