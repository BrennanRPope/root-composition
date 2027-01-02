/-
  Tests of Lean_7_2_4__DiffGeometry: turns of the conic t² + Kx² = 1.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_4__DiffGeometry

open DiffGeometry

-- (3, 2) and (4, 5) give 12 − 10K and 2·4 + 3·5: a circle at K = 1, a hyperbola at −1, and a plain shear at 0.
#guard rmul 1 (3, 2) (4, 5) = (2, 23)
#guard rmul (-1) (3, 2) (4, 5) = (22, 23)
#guard rmul 0 (3, 2) (4, 5) = (12, 23)
-- 9 + 4K.
#guard form 1 (3, 2) = 13
