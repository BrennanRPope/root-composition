/-
  Tests of Lean_0_3_1__E: sums, ordered picks, and the two runs of fractions that close in on e. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_3_1__E

open Moves CircleOp.E

-- The sum over 4 places runs from place 0 to place 3: 1 + 2 + 5 + 10. Over no places it is 0.
#guard [0, 1, 2, 3, 4].map (rsum fun k => (k * k + 1 : Int)) = [0, 1, 3, 8, 18]

-- Ordered picks out of 5: 5, then 5·4, 5·4·3 and so on. A sixth pick has nothing left.
#guard [0, 1, 2, 3, 4, 5, 6].map (fall 5) = [1, 5, 20, 60, 120, 120, 0]
-- Pairs among k: four have 0 + 1 + 2 + 3.
#guard [0, 1, 2, 3, 4].map tri = [0, 0, 1, 3, 6]

-- 2, then (3/2)² and (4/3)³.
#guard [1, 2, 3].map (stair (α := Fraction)) = [2, 9 / 4, 64 / 27]
-- The layers of the 3-cube are 1, 3, 3, 1, each switch weighing 1/3. They add up to 64/27.
#guard [0, 1, 2, 3].map (wt (α := Fraction) 3) = [1, 1, 1 / 3, 1 / 27]
-- 1, then 1/1! = 1, 1/2! and 1/3! added, and above it 1/(1·1), 1/(2·2) and 1/(6·3) more.
#guard [0, 1, 2, 3].map (s (α := Fraction)) = [1, 2, 5 / 2, 8 / 3]
#guard [1, 2, 3].map (u (α := Fraction)) = [3, 11 / 4, 49 / 18]
