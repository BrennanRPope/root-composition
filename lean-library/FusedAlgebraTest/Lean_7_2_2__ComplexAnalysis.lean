/-
  Tests of Lean_7_2_2__ComplexAnalysis: a step of the operation as a Möbius map, by its matrix.
  Every value is worked out by hand from b ↦ (a + b + p·a·b)/(1 − q·a·b) at a = N/D, which is
  [[D + p·N, N], [−q·N, D]]. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis

open CircleOp ComplexAnalysis

-- p = 1, q = 0, a = 2 is the operation on dial 1: b ↦ 3b + 2. The step 0 does nothing.
#guard trans (1 : Int) 0 2 1 = ⟨3, 2, 0, 1⟩
#guard trans (1 : Int) 0 0 1 = .one

-- p = 0, q = 1 adds tangents: b ↦ (b + 2)/(1 − 2b).
#guard trans (0 : Int) 1 2 1 = ⟨1, 2, -2, 1⟩

-- By 2/3 with p = 5 and q = 7: 3 + 5·2 = 13 and −7·2 = −14.
#guard trans (5 : Int) 7 2 3 = ⟨13, 2, -14, 3⟩
