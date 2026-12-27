/-
  Tests of Lean_9_2_5_4_43__StirlingConstant: the share that the middle takes of 2^(2n) choices, and a ratio that closes in on π.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_43__StirlingConstant

open Moves Moves.Limits.StirlingConstant

-- 16/2!², 16²·2!⁴ over 2·4!², and 16³·3!⁴ over 3·6!².
#guard [1, 2, 3].map (centralBinomialRatio (α := Fraction)) = [4, 32 / 9, 256 / 75]
-- 1, 2 of 4, 6 of 16 and 20 of 64.
#guard [0, 1, 2, 3].map (middleShare (α := Fraction)) = [1, 1 / 2, 3 / 8, 5 / 16]
