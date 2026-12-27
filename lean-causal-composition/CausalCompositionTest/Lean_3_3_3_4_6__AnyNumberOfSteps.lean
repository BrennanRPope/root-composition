/-
  Tests of Lean_3_3_3_4_6__AnyNumberOfSteps: one entry of a choice changed, a step on one path, and a list of steps.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_6__AnyNumberOfSteps

open AnyNumberOfSteps

-- 1 at place 2 of 0 to 3, and 0 elsewhere.
#guard (List.finRange 4).map (unit 2) = [0, 0, 1, 0]
-- Entry 1 of (5, 6, 7) becomes 9.
#guard (List.finRange 3).map (put 1 9 fun p => [5, 6, 7].getD p.val 0) = [5, 9, 7]

/-- The choice of an entry on each of two paths. -/
private def choice (i j : Fin 2) : Fin 2 → Fin 2 := fun p => if p = 0 then i else j

/-- The joint table of two paths with these rows: the first path's entry picks the row. -/
private def joint (rows : List (List Int)) : Joint (Fin 2) (Fin 2) := fun x => (rows.getD (x 0).val []).getD (x 1).val 0

/-- Its rows. -/
private def rows (table : Joint (Fin 2) (Fin 2)) : List (List Int) := [0, 1].map fun i => [0, 1].map fun j => table (choice i j)

/-- (a, b) becomes (2a + b, a − 3b). -/
private def mixTwo (arrow : Fin 2 → Int) : Fin 2 → Int := fun i => if i = 0 then 2 * arrow 0 + arrow 1 else arrow 0 - 3 * arrow 1

/-- (a, b) becomes (a·b, a). -/
private def multiply (arrow : Fin 2 → Int) : Fin 2 → Int := fun i => if i = 0 then arrow 0 * arrow 1 else arrow 0

-- On the first path the columns (1, 3) and (2, 5) become (5, −8) and (9, −13). On the second the rows (1, 2) and (3, 5) become
-- (4, −5) and (11, −12).
#guard rows (stepOn 0 mixTwo (joint [[1, 2], [3, 5]])) = [[5, 9], [-8, -13]]
#guard rows (stepOn 1 mixTwo (joint [[1, 2], [3, 5]])) = [[4, -5], [11, -12]]

/-- Step false mixes on the first path, and step true multiplies on the second. -/
private def afterSteps (steps : List Bool) : List (List Int) :=
  rows (written (fun step => if step then 1 else 0) (fun step => if step then multiply else mixTwo) (joint [[1, 2], [3, 5]]) steps)

-- Nothing, one step, and both in either order. The mix first: rows (5, 9) and (−8, −13) become (45, 5) and (104, −8).
-- The product first: rows (2, 1) and (15, 3), whose columns (2, 15) and (1, 3) become (19, −43) and (5, −8).
#guard [[], [false], [true]].map afterSteps = [[[1, 2], [3, 5]], [[5, 9], [-8, -13]], [[2, 1], [15, 3]]]
#guard afterSteps [false, true] = [[45, 5], [104, -8]]
#guard afterSteps [true, false] = [[19, 5], [-43, -8]]
