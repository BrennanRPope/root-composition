/-
  Tests of Lean_7_3_1__HopfInvariantOne: the operation on series αx + βx² cut off after x².
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Topology.Lean_7_3_1__HopfInvariantOne

open CircleOp.HopfOne

-- (2x + 3x²)(4x + 5x²) keeps only 8x², and the two series make 6x + 8x².
#guard circ ⟨2, 3⟩ ⟨4, 5⟩ = ⟨6, 16⟩
