/-
  Tests of Lean_3_3_3_4_25__GapsCarryArrows: a ring of three clocks, strength one half (k = m = 1).
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_25__GapsCarryArrows

open HandsOnALine SquaresHere EvenHere GapsCarryArrows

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

-- Someone looks, and the strand is at cell 0. The gaps left are 2, 0, 0. They total 2, and no three values have such gaps.
#guard shown (lookReadings (fun j => decide (j = 0)) (tickReadings (ring 2) 1 1 oneMoved)) = ([0, 0, 0], [2, 0, 0])

-- A tick after that look. New gaps 2, 0, 0; pulls −2, 0, 2; so motions −2, 0, 2 and gaps 4, 0, 0. The gaps' total has grown by 2, as everything does, and by nothing else.
#guard shown (tickReadings (ring 2) 1 1 (lookReadings (fun j => decide (j = 0)) (tickReadings (ring 2) 1 1 oneMoved))) = ([-2, 0, 2], [4, 0, 0])
