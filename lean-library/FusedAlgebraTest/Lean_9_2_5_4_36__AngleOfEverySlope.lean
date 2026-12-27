/-
  Tests of Lean_9_2_5_4_36__AngleOfEverySlope: a slope turned back by the angle of another. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AngleOfEverySlope

open Moves Moves.Limits.AngleOfEverySlope

-- 1/7, nothing left, and past the start: −1/7. Slope 1 turned back by 1/2 is 1/3.
#guard (turnedBack (2 : Fraction) 3, turnedBack (2 : Fraction) 2, turnedBack (3 : Fraction) 2) = (1 / 7, 0, -1 / 7)
#guard turnedBack (1 / 2 : Fraction) 1 = 1 / 3
-- Turned back by a slope below 0, so turned further: (3 + 2)/(1 − 6).
#guard turnedBack (-2 : Fraction) 3 = -1
