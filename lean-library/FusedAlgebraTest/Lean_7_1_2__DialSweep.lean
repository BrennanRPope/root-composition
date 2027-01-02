/-
  Tests of Lean_7_1_2__DialSweep: the operation with a matrix on the dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_2__DialSweep

open DialSweep

-- Between [[0, 1], [0, 0]] and [[0, 0], [1, 0]] the dial [[2, 0], [0, 3]] is met at its lower corner, 3.
#guard kcirc (⟨2, 0, 0, 3⟩ : CircleOp.TwoByTwoMatrix Int) ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨3, 1, 1, 0⟩
