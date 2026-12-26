/-
  Tests of Lean_9_2_5_6__Motion: the tick, which gives the next reading from the last two and a pull.
  `tick k y u' f` takes the last reading y, the undo u' of the one before it, and the pull f. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_6__Motion
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Motion

-- Dial 0, from 3 to 5: with no pull it goes on to 7, and with a pull of 1 to 8.
#guard tick (0 : Int) 5 (-3) 0 = 7
#guard tick (0 : Int) 5 (-3) 1 = 8

-- At rest at 4 with no pull, it stays at 4.
#guard tick (0 : Int) 4 (-4) 0 = 4

-- Dial 1, from 1 to 3: the undo of 1 is −1/2. With no pull it goes on to 7 (each reading's 1 + a doubles), and with a pull of 1 to 15.
#guard tick (1 : Fraction) 3 (-1 / 2) 0 = 7
#guard tick (1 : Fraction) 3 (-1 / 2) 1 = 15

-- Dial 0 run backwards, from 8 to 5 with the same pull of 1: back to 3.
#guard tick (0 : Int) 5 (-8) 1 = 3
