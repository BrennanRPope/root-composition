/-
  Tests of Lean_9_2_5_4_39__GammaHalfSquare: a number above every area under the bell. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_39__GammaHalfSquare

open Moves Moves.Limits.GammaHalfSquare

-- The area from 0 to 1 is first 1 with 17/6 to each side, and past 1 at most 2·2 is missing.
#guard bellTop (α := Fraction) = 1 + 17 / 6 + 4
