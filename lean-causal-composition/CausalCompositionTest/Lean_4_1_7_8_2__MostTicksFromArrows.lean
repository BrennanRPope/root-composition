/-
  Tests of Lean_4_1_7_8_2__MostTicksFromArrows: arrows added over the roads down a ramp, a crowd that is alike for whoever goes along, a small turn, and a balanced road.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_8_2__MostTicksFromArrows

open MostTicksFromArrows HeightInTheCount Moves

instance {c : Fraction} (count : Fraction → SpeedRuler.V → Fraction) (high low : Fraction) (road : RoadWithDescent c) : Decidable (Balanced count high low road) := inferInstanceAs (Decidable (_ = _))

-- Above, three times the moment. A road of one unit brings 27, doubled; a road of four brings 18, turned round. 54 - 18.
#guard addedDownTheRamp (fun moment => 3 * moment) (10 : Fraction) [(1, 2), (4, -1)] = (36 : Fraction) ∧ addedDownTheRamp (fun moment => 3 * moment) (10 : Fraction) [] = (0 : Fraction)

/-- The arrow's second part, for a crowd that runs along (5, 3), four ticks, and counts two for a tick. -/
def turnedAt (event : SpeedRuler.V) : Fraction := (crowdInStep 1 smallTurn 2 ⟨5, 3⟩ 4 event).tangent
-- At (5, 3) four ticks have gone by, so 8. At (3, 5) the runner's clock still reads nought: 15 - 15. At (2, 1) it is 2(10 - 3)/4. A post at rest sees 5/2 for each unit of time.
#guard ([⟨5, 3⟩, ⟨3, 5⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩] : List SpeedRuler.V).map turnedAt = [8, 0, 7 / 2, 5 / 2, 5]

-- A third of a tick and then a sixth is half a tick.
#guard (smallTurn (1 / 3) * smallTurn (1 / 6)).value = 1 ∧ (smallTurn (1 / 3) * smallTurn (1 / 6)).tangent = 1 / 2

/-- At rest above, and (5, 3) below: a tick there takes 5/4. -/
def restThenRun : RoadWithDescent 1 := ⟨⟨1, 0⟩, 1, by decide +kernel, ⟨5, 3⟩, 4, by decide +kernel⟩
-- Balanced when the high clock counts 5/4 to the low one's 1, and not when they count alike.
#guard Balanced (fun height _ => if height = 1 then 5 / 4 else 1) 1 0 restThenRun ∧ ¬ Balanced (fun _ _ => 1) 1 0 restThenRun
