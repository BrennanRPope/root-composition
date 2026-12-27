/-
  Tests of Lean_3_3_3_4_17__TheTickMixesArrows: one tick of two neighbours, their arrows, and the tick as a turn of the record.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_17__TheTickMixesArrows

open EvenHere OnlyTheRecordCounts TheTickMixesArrows

/-! ## The tick and the arrows -/

-- Weights 1 and 3, before 1, now 5, the neighbour 7: 4·(10 − 1) + 1·(2 + 2) = 40, so next is 10.
example : Ticks (1 : Int) 3 1 5 7 10 := by unfold Ticks; decide
example : ¬ Ticks (1 : Int) 3 1 5 7 9 := by unfold Ticks; decide
-- The weights the other way round: 4·9 + 3·4 = 48, so 12.
example : Ticks (3 : Int) 1 1 5 7 12 := by unfold Ticks; decide
-- 4·5 − (3·1 + 1·7), and 2·(1 − 7).
#guard ahead (1 : Int) 3 1 7 5 = 10
#guard off (2 : Int) 1 7 = -12

/-! ## The tick as a table -/

/-- The four parts, here first and along first. -/
private def fourParts : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- A table on the parts, row by row. -/
private def rowsOn (table : Tab Place.Ways Place.Ways) : List (List Int) := fourParts.map fun x => fourParts.map (table x)

#guard [false, true].map (fun x => [false, true].map (byHand 3 4 x)) = [[3, -4], [4, 3]]
-- With 2 and 1: what stays is turned by 4 and 2, and what crosses by 1 and −2.
#guard rowsOn (mixing 2 1) = [[4, -2, 1, 2], [2, 4, -2, 1], [1, 2, 4, -2], [-2, 1, 2, 4]]
-- A thing that stood here: the first column. The scale is (1 + 4)², and so are the squares: 16 + 4 + 1 + 4.
#guard fourParts.map (ticked 2 1 (by decide)).record = [4, 2, 1, -2]
#guard ((ticked 2 1 (by decide)).scale, (ticked 2 1 (by decide)).squares) = (25, 25)

/-! ## Three plain turns -/

#guard rowsOn ownQuarter = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
-- By 2 + i, both cells alike; and by 2 to 1, here and there, both parts alike.
#guard rowsOn (together 2 1) = [[2, -1, 0, 0], [1, 2, 0, 0], [0, 0, 2, -1], [0, 0, 1, 2]]
#guard rowsOn (plain 2 1) = [[2, 0, -1, 0], [0, 2, 0, -1], [1, 0, 2, 0], [0, 1, 0, 2]]
