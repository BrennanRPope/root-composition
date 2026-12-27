/-
  Tests of Lean_9_2_5_4_15__IntegralRules: a sum over boxes of one width. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_15__IntegralRules

open Moves Moves.Limits.IntegralRules

-- t² from 2 on, in boxes 1/2 wide: heights 4, 25/4 and 9. Three boxes make 77/8, two make 41/8, one makes 2, and none make 0.
#guard [0, 1, 2, 3].map (boxSum (fun t : Fraction => t * t) 2 (1 / 2)) = [0, 2, 41 / 8, 77 / 8]
