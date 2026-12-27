/-
  Tests of Lean_3_3_3_4_25__GapsCarryArrows: a ring of three clocks, at strength one half (k = m = 1) and one fifth (k = 2, m = 1).
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_25__GapsCarryArrows

open HandsOnALine SquaresHere EvenHere TwoMirrors GapsCarryArrows

/-- The motions and gaps, cell by cell. -/
def shown (r : Readings (Fin 3)) : List Int × List Int := ((List.finRange 3).map r.motion, (List.finRange 3).map r.gap)

/-- The arrow's parts along and across, cell by cell. -/
def arrowShown (v : Fin 3 × Bool → Int) : List Int × List Int := ((List.finRange 3).map fun j => v (j, false), (List.finRange 3).map fun j => v (j, true))

/-- The clock at cell 0 has just moved by one. All stood at the same value before. -/
def oneMoved : Readings (Fin 3) := readingsOf (ring 2) (fun _ => 0) fun j => if j = 0 then 1 else 0

-- One step round the ring of three: from 2 on to 0, and from 0 back to 2.
#guard (List.finRange 3).map (ring 2).next = [1, 2, 0]
#guard (List.finRange 3).map (ring 2).back = [2, 0, 1]

-- Values 5, 7, 4: ahead of the one before by 5 − 4, 7 − 5, 4 − 7. The total is nought.
#guard shown (readingsOf (ring 2) (fun j => [5, 7, 4].getD j.val 0) fun _ => 0) = ([-5, -7, -4], [1, 2, -3])

-- It moved, and there is no gap yet.
#guard shown oneMoved = ([1, 0, 0], [0, 0, 0])

-- One tick, everything grown by 2. The new gaps are 1, −1, 0, so 2, −2, 0. The pull on cell 0 is −1 − 1 = −2, so 2·1 − 2 = 0; on cell 1 it is 0 + 1 = 1; on cell 2 it is 1 − 0 = 1.
#guard shown (tickReadings (ring 2) 1 1 oneMoved) = ([0, 1, 1], [2, -2, 0])

-- The arrow: along is 2·motion + gap, across is the gap. Along 2, 0, 2 and across 2, −2, 0.
#guard arrowShown (arrowOf 1 1 1 (tickReadings (ring 2) 1 1 oneMoved)) = ([2, 0, 2], [2, -2, 0])

-- The same by the log's own table, from the arrow 2 along at cell 0.
#guard arrowShown (onArrows (lineTable (ring 2) 1 1) (arrowOf 1 1 1 oneMoved)) = ([2, 0, 2], [2, -2, 0])

-- Someone looks, and what follows the path is at cell 0. The gaps left are 2, 0, 0. They total 2, and no three values have such gaps.
#guard shown (lookReadings (fun j => decide (j = 0)) (tickReadings (ring 2) 1 1 oneMoved)) = ([0, 0, 0], [2, 0, 0])

-- A tick after that look. New gaps 2, 0, 0; pulls −2, 0, 2; so motions −2, 0, 2 and gaps 4, 0, 0. The gaps' total has grown by 2, as everything does, and by nothing else.
#guard shown (tickReadings (ring 2) 1 1 (lookReadings (fun j => decide (j = 0)) (tickReadings (ring 2) 1 1 oneMoved))) = ([-2, 0, 2], [4, 0, 0])

-- One tick at k = 2, m = 1, so a = 1, b = 4 and everything grows by 5. The new gaps are 1, −1, 0, so 5, −5, 0. The pull on cell 0 is −1 − 1 = −2, so 5·1 − 2 = 3; on cell 1 it is 0 + 1 = 1; on cell 2 it is 1 − 0 = 1. With a and b the other way round cell 0 would show 5 − 8 = −3.
#guard shown (tickReadings (ring 2) 1 4 oneMoved) = ([3, 1, 1], [5, -5, 0])

-- Its arrow: along is 5·motion + gap, across is 2·gap. Along 20, 0, 5 and across 10, −10, 0. The squares total 400 + 25 + 100 + 100 = 625, which is 5² · 5² from the arrow 5 along at cell 0.
#guard arrowShown (arrowOf 1 4 2 (tickReadings (ring 2) 1 4 oneMoved)) = ([20, 0, 5], [10, -10, 0])
#guard arrowShown (onArrows (lineTable (ring 2) 2 1) (arrowOf 1 4 2 oneMoved)) = ([20, 0, 5], [10, -10, 0])

-- The links along one direction of weight 2 on the ring of three: 2² = 4 to each of the two others, none to itself. On a ring of two both ways lead to the same clock, so 4 + 4 = 8.
#guard (List.finRange 3).map (strengthAlong (fun _ => 2) (fun _ => ring 2) 1 0) = [0, 4, 4]
#guard (List.finRange 2).map (strengthAlong (fun _ => 2) (fun _ => ring 1) 1 0) = [0, 8]

-- With a second direction of weight 3 on the same ring: 4 + 9 = 13. With no direction there is no link.
#guard (List.finRange 3).map (strengthAlong (fun n => if n = 0 then 2 else 3) (fun _ => ring 2) 2 0) = [0, 13, 13]
#guard (List.finRange 3).map (strengthAlong (fun _ => 2) (fun _ => ring 2) 0 0) = [0, 0, 0]

-- The ring of three meets every condition of the no for recipes: one direction, some stays (1), some goes (1), and two steps on from cell 0 is cell 2.
example (recipe : RecipeFromValues 1 (fun _ => 1) (fun _ => ring 2) 1) :=
  no_recipe_from_values_makes_both_looks (n := 0) (by decide) (ring_joined 2 (by decide)) (by decide) (by decide) () (0 : Fin 3) (by decide)
    ⟨by decide, fun _ small other => absurd (Nat.lt_one_iff.1 small) other⟩ (fun _ small => absurd small (Nat.not_lt_zero _)) recipe
