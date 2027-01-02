/-
  Tests of Lean_0_4_4_4__Monopole: the operation on a table with three parts.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_4_4__Monopole

open Monopole

-- The cross product of the first two directions is the third, which the table leaves alone. Three of it on dial 3.
#guard circ3 (t3 (R := Int)) 3 (1, 0, 0) (0, 1, 0) = (1, 1, 3)
