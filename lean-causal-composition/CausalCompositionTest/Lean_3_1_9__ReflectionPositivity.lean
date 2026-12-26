/-
  Tests of Lean_3_1_9__ReflectionPositivity: a complex number times an energy, as a real 2×2 matrix.
  Every value is worked out by hand from a + i·b ↦ [[a, −b], [b, a]]. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_1_9__ReflectionPositivity

open CircleOp ReflectionPositivity

-- At z = 1 the energy 2 only stretches. At z = −i it turns: −2i is [[0, 2], [−2, 0]], and its square is −4.
#guard realForm (1, 0) 2 = ⟨2, 0, 0, 2⟩
#guard realForm (0, -1) 2 = ⟨0, 2, -2, 0⟩
#guard (realForm (0, -1) 2).mul (realForm (0, -1) 2) = ⟨-4, 0, 0, -4⟩
