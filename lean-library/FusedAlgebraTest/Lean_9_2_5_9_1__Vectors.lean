/-
  Tests of Lean_9_2_5_9_1__Vectors: a walk drawn larger, its entries times the dial, and its 3 by 3 matrix. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1__Vectors

open Moves.Layers Moves.Layers.LayerAggregates

/-- A walk's reading with a different number at each word the examples read: lengths 2 and 3, faces 5 and 7, a box of 11. -/
private def reading : LayerAggregates Int Nat where
  entry | [] => 0 | [0] => 2 | [1] => 3 | [0, 1] => 5 | [1, 0] => 7 | [0, 1, 0] => 11 | _ => 13
  empty := rfl

-- Three times as large: lengths 3 times, faces 9 times, boxes 27 times.
#guard [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]].map (reading.stretch 3).entry = [0, 6, 9, 45, 63, 297]
-- Drawn through the middle point, lengths turn round and faces don't.
#guard [[0], [0, 1], [0, 1, 0]].map (reading.stretch (-1)).entry = [-2, 5, -11]
#guard [[0], [0, 1]].map (reading.stretch 0).entry = [0, 0]

-- Every entry the same 3 times, or with its sign changed.
#guard [[], [0], [0, 1], [0, 1, 0]].map (timesDial 3 reading).entry = [0, 6, 15, 33]
#guard [[], [0], [0, 1], [0, 1, 0]].map (timesDial (-1) reading).entry = [0, -2, -5, -11]

/-- A 3 by 3 matrix, row by row. -/
private def rows (matrix : Fin 3 → Fin 3 → Int) : List (List Int) := [0, 1, 2].map fun row => [0, 1, 2].map (matrix row)

#guard rows (upperTriangular 4 reading 0 1) = [[1, 8, 5], [0, 1, 3], [0, 0, 1]]
#guard rows (upperTriangular 4 reading 1 0) = [[1, 12, 7], [0, 1, 2], [0, 0, 1]]
-- On dial −1 the first length changes its sign, and on dial 0 it drops out.
#guard rows (upperTriangular (-1) reading 0 1) = [[1, -2, 5], [0, 1, 3], [0, 0, 1]]
#guard rows (upperTriangular 0 reading 0 1) = [[1, 0, 5], [0, 1, 3], [0, 0, 1]]
