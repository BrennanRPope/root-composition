/-
  Tests of Lean_0_4_4_1__NumberJobs: the operation on a plane of numbers x + y·u, and on octonions.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs

open NumberJobs

-- u² = u + 2, dial 3. (1 + 2u)(3 + 4u) = 3 + 10u + 8u² = 19 + 18u, three times that is 57 + 54u, and the two values make 4 + 6u.
#guard (let composed := pcirc (1 : Int) 2 3 ⟨1, 2⟩ ⟨3, 4⟩; (composed.x, composed.y)) = (61, 60)

-- An octonion unit with itself: twice the unit, and its square −1.
#guard ocirc e1 e1 = ((-1, 2, 0, 0), (0, 0, 0, 0))
