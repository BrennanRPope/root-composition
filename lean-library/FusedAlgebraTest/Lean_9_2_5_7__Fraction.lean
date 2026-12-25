/-
  Tests of Lean_9_2_5_7__Fraction: the fractions the other tests count with. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves

-- Equal fractions are equal however they are written, and different ones are told apart. Every other test leans on this.
#guard (2 : Fraction) / 4 = 1 / 2
#guard (1 : Fraction) / 2 ≠ 1 / 3
#guard (1 : Fraction) / 3 < 1 / 2

-- 1/2 + 1/3 = 5/6, 1/2 − 1/3 = 1/6, 1/2 · 2/3 = 1/3, and −3 upside down is −1/3.
#guard (1 : Fraction) / 2 + 1 / 3 = 5 / 6
#guard (1 : Fraction) / 2 - 1 / 3 = 1 / 6
#guard (1 : Fraction) / 2 * (2 / 3) = 1 / 3
#guard (-3 : Fraction)⁻¹ = -1 / 3

-- The edge: dividing by 0 gives 0, by convention.
#guard (5 : Fraction) / 0 = 0
