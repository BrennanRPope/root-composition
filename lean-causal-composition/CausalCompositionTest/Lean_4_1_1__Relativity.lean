/-
  Tests of Lean_4_1_1__Relativity: the boost as a matrix.
  Every value is worked out by hand from [[1, u], [u, 1]]. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_1__Relativity

open CircleOp Relativity

-- Speed 1/2 mixes time and place by a half; speed 0 does nothing.
#guard boost (1 / 2) = ⟨1, 1 / 2, 1 / 2, 1⟩
#guard boost 0 = .one

-- Two boosts of 1/2: 1 + 1/4 on the diagonal and 1/2 + 1/2 off it, so the speed is 1 / (5/4) = 4/5.
#guard (boost (1 / 2)).mul (boost (1 / 2)) = ⟨5 / 4, 1, 1, 5 / 4⟩
