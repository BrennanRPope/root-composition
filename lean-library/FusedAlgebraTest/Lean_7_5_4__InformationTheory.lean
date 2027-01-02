/-
  Tests of Lean_7_5_4__InformationTheory: velocities added as top and bottom.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_5_4__InformationTheory

open InfoFused Moves

-- Half the speed of light twice: 1/2 and 1/2 make 4/5. The speed of light and one half make 3/3, the speed of light again.
#guard vadd ((1 : Fraction), 2) (1, 2) = (4, 5)
#guard vadd ((1 : Fraction), 1) (1, 2) = (3, 3)
#guard vadd ((0 : Fraction), 1) (1, 2) = (1, 2)
