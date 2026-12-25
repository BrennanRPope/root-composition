/-
  Tests of Lean_9_2_5_9_1_5__FullStructure: the pieces that a log builds, and the snapshot after its first few entries.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_5__FullStructure

open Moves.Layers

-- An empty log builds nothing, and one step builds one line.
#guard (fullStructure ([] : List Nat)).length = 0
#guard (fullStructure [7]).map Piece.sides = [[7]]

-- The snapshot after two of three entries is the first 2² − 1 = 3 pieces: the lines 2 and 3, and the rectangle 2 by 3.
#guard ((fullStructure [2, 3, 5]).take 3).map Piece.sides = [[2], [3], [2, 3]]

-- Order counts: 3 and then 2 builds the rectangle 3 by 2.
#guard ((fullStructure [3, 2]).map Piece.sides) = [[3], [2], [3, 2]]

-- A line has dimension 1, a rectangle 2 and a box 3.
#guard (fullStructure [2, 3, 5]).map Piece.dimension = [1, 1, 2, 1, 2, 2, 3]
