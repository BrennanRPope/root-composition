/-
  Tests of Lean_9_2_5_3_7__GolfBezout: a fraction in lowest terms. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_7__GolfBezout

open Moves

-- Lowest terms: 6/4 is 3/2.
example : ∃ m n x y : Int, Fraction.ofInt n * (6 / 4) = Fraction.ofInt m ∧ x * m + y * n = 1 := ⟨3, 2, 1, -1, by decide, by decide⟩
