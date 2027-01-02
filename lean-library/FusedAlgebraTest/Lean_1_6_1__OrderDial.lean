/-
  Tests of Lean_1_6_1__OrderDial: the operation with both orders in its cross term.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_1_6_1__OrderDial

open OrderDial

-- [[0, 1], [0, 0]] times [[0, 0], [1, 0]] is [[1, 0], [0, 0]], and the other way round [[0, 0], [0, 1]]. Two of one, three of the other.
#guard mutAdd 2 3 E12 E21 = ⟨2, 1, 1, 3⟩
