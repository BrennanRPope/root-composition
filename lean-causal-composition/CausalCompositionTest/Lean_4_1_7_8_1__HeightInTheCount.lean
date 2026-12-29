/-
  Tests of Lean_4_1_7_8_1__HeightInTheCount: a leg slid and made longer, room for ticks, the dilation by falling, the search for a turn, and the count that fits the falls.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_8_1__HeightInTheCount

open HeightInTheCount TwoTargetTest Moves

instance (c : Fraction) (step : SpeedRuler.V) (ticks : Nat) : Decidable (HasRoomFor c step ticks) := inferInstanceAs (Decidable (_ ∧ _))
instance {c : Fraction} (share : Fraction) (road : RoadWithDescent c) : Decidable (SpeedsUpByFalling share road) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

-- Three times (5, 3) and two more units of time. Only the time moves with `later`.
#guard ([(3, 2), (3, -2), (1, 0)] : List (Nat × Fraction)).map (fun (times, later) => let leg := longerLeg times later ⟨5, 3⟩; (leg.x, leg.y)) = [(17, 9), (13, 9), (5, 3)]
-- (5, 3) reads 8 and 2, so there is room for up to four ticks. Backward in time there is none, not even for nought.
#guard [0, 3, 4, 5].map (fun ticks => decide (HasRoomFor 1 ⟨5, 3⟩ ticks)) = [true, true, true, false] ∧ ¬ HasRoomFor 1 ⟨-5, 3⟩ 0

/-- At rest above, and (5, 3) below: four ticks in a time of five. -/
def fromRest : RoadWithDescent 1 := ⟨⟨1, 0⟩, 1, by decide +kernel, ⟨5, 3⟩, 4, by decide +kernel⟩
/-- Running above as well: (5, 4), three ticks in a time of five. -/
def slowerBelow : RoadWithDescent 1 := ⟨⟨5, 4⟩, 3, by decide +kernel, ⟨5, 3⟩, 4, by decide +kernel⟩

-- 5/4 over 1, and 5/4 over 5/3.
#guard dilationByFalling fromRest = 5 / 4 ∧ dilationByFalling slowerBelow = 3 / 4
-- A share of 1/4 is hit. For 1/10 the rest is 3/20, more than the 2/100 allowed. Slowing down never counts as speeding up.
#guard SpeedsUpByFalling (1 / 4) fromRest ∧ ¬ SpeedsUpByFalling (1 / 10) fromRest ∧ ¬ SpeedsUpByFalling (-1 / 4) slowerBelow

#guard ([1, 2, 3] : List Fraction).map dilationOfTurn = [1, 5 / 4, 5 / 3]
-- From 1 by halves: 3/2 gives 1/12, 2 gives 1/4 and stops. With one step allowed it stays at 3/2, with none at 1.
#guard [10, 1, 0].map (fun steps => searchTurn (1 / 4) (1 / 2) steps 1) = [2, 3 / 2, 1]
-- For a share of 1/2 the steps are halves: 5/2 gives 9/20, too little, so it goes on to 3.
#guard turnForShare (1 / 2) = 3 ∧ ([1 / 2, 0, -1 / 2] : List Fraction).map rateAtShare = [5 / 3, 1, 3 / 5]

/-- Light speed 1 and things that fall at one eighth. -/
def smallFalls : Experiment := ⟨1, 1, by decide +kernel, 1 / 8, 0, 2, ⟨5, 3⟩, 4, by decide +kernel, 1⟩

-- At heights 4, 0 and -4 the shares are 1/2, 0 and -1/2, and (5, 3) is four ticks.
#guard ([4, 0, -4] : List Fraction).map (fun height => countThatFitsTheFalls smallFalls height ⟨5, 3⟩) = [20 / 3, 4, 12 / 5]
