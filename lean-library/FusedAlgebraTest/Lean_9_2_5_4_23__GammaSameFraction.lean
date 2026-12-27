/-
  Tests of Lean_9_2_5_4_23__GammaSameFraction: antiderivatives term by term, and matching far ends. The second number given is one
  less than q. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_23__GammaSameFraction

open Moves Moves.Limits Moves.Limits.GammaSameFraction

-- For u·e^(−u²) at u = 2: 4/2, less 16/4, 1/2 of 64/6 more, and less 1/6 of 256/8.
#guard [0, 1, 2, 3, 4].map (fun terms => seriesPrim 1 1 terms (2 : Fraction)) = [0, 2, -2, 10 / 3, -2]
-- For u³·e^(−u³): 16/4, less 128/7, and 1/2 of 1024/10.
#guard [1, 2, 3].map (fun terms => seriesPrim 3 2 terms (2 : Fraction)) = [4, -100 / 7, 1292 / 35]
-- For e^(−u) at u = −1: −1, less 1/2, and 1/2 of −1/3 more.
#guard [1, 2, 3].map (fun terms => seriesPrim 0 0 terms (-1 : Fraction)) = [-1, -3 / 2, -5 / 3]

-- One less than 3², than 2³ and than 4.
#guard (scaledEnd 1 2, scaledEnd 2 1, scaledEnd 0 3) = (8, 7, 3)
