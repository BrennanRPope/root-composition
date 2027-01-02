/-
  Tests of Lean_7_1_2__SquareTables: the operation on square tables of any size.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_2__SquareTables

open LinearAlgebraCirc.SquareTables

private def firstTable : Table Int := fun i j => 2 * i + j + 1          -- [[1, 2], [3, 4]]
private def secondTable : Table Int := fun i j => 2 * i + j + 5         -- [[5, 6], [7, 8]]

-- The product is [[19, 22], [43, 50]], three times that on dial 3, and the two tables make [[6, 8], [10, 12]].
#guard [(0, 0), (0, 1), (1, 0), (1, 1)].map (fun place => circTable 2 3 firstTable secondTable place.1 place.2) = [63, 74, 139, 162]
