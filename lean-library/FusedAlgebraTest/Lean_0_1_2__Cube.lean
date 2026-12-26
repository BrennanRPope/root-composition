/-
  Tests of Lean_0_1_2__Cube: how many corners of a cube have a given number of switches on. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_1_2__Cube

open CircleOp.Cube

-- The 16 corners of the 4-cube by switches on: 1, 4, 6, 4, 1. There is no fifth layer.
#guard (List.range 6).map (layer 4) = [1, 4, 6, 4, 1, 0]

-- A cube with no switches is one corner, with none on.
#guard layer 0 0 = 1
#guard layer 0 1 = 0

-- 5·4·3·2·1 = 120, and 0 factors give 1.
#guard fact 5 = 120
#guard fact 0 = 1

-- Why the lemma about middle layers asks for a prime: 5 divides every middle layer of the 5-cube (5, 10, 10, 5), but 4 doesn't
-- divide the middle layer of the 4-cube (6).
#guard [1, 2, 3, 4].map (layer 5) = [5, 10, 10, 5]
#guard layer 4 2 % 4 = 2
