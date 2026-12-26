/-
  Tests of Lean_0_4_3__RungOneSemiring: the pair "or" and "and" that behaves as adding and multiplying do. The "or" is
  a + b + 1/k, the "and" is the operation, a + b + k·a·b. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_4_3__RungOneSemiring
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open RungOne Moves

/-! ## Dial 1 -/

-- 2 + 4 + 1 = 7, where multiplying gives 8. Nothing or nothing is 1. The number that changes nothing is −1, not 0.
#guard sadd (2 : Nat) 4 = 7
#guard sadd (0 : Nat) 0 = 1
#guard sadd (5 : Int) (-1) = 5

-- 3 + 4 + 12 = 19. For the "and", 0 changes nothing and −1 is the wall.
#guard circ (3 : Nat) 4 = 19
#guard circ (5 : Int) 0 = 5
#guard circ (5 : Int) (-1) = -1

-- What the pair is for: 2 and (3 or 5) is (2 and 3) or (2 and 5). 3 or 5 is 9, and 2 ∘ 9 = 29; 11 or 17 is 29.
#guard circ (2 : Int) (sadd 3 5) = 29
#guard sadd (circ (2 : Int) 3) (circ 2 5) = 29

/-! ## Any dial -/

-- 3 + 4 = 7, and then 1/k on top: 1/2, 2 and −1. Dividing by 0 gives 0 by convention, so dial 0 only adds.
#guard pseudoAdd (2 : Fraction) 3 4 = 15 / 2
#guard pseudoAdd (1 / 2 : Fraction) 3 4 = 9
#guard pseudoAdd (-1 : Fraction) 3 4 = 6
#guard pseudoAdd (0 : Fraction) 3 4 = 7
-- The number that changes nothing is the wall, −1/2 on dial 2.
#guard pseudoAdd (2 : Fraction) 7 (-1 / 2) = 7

-- 3 + 4 = 7, and then k times 12 on top.
#guard RungOne.circK (2 : Fraction) 3 4 = 31
#guard RungOne.circK (-1 : Fraction) 3 4 = -5
#guard RungOne.circK (0 : Fraction) 3 4 = 7
#guard RungOne.circK (2 : Fraction) 5 0 = 5
#guard RungOne.circK (2 : Fraction) 7 (-1 / 2) = -1 / 2
