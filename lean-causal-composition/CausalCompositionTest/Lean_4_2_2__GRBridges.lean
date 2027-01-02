/-
  Tests of Lean_4_2_2__GRBridges: the operation with a matrix dial, between the two elements and in front of them.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_2_2__GRBridges

open GRBridges

-- Dial [[2, 0], [0, 3]], with [[0, 1], [0, 0]] and [[0, 0], [1, 0]]. Between them it is met at 3, in front of them at 2.
#guard sand ⟨2, 0, 0, 3⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨3, 1, 1, 0⟩
#guard front ⟨2, 0, 0, 3⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨2, 1, 1, 0⟩
