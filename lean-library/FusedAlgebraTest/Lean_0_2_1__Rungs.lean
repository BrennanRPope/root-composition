/-
  Tests of Lean_0_2_1__Rungs: the rungs above and below the operation, each one the plain rung seen through x ↦ 1 + x.
  So a fused rung on a and b is the plain rung on a + 1 and b + 1, less 1. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_2_1__Rungs

open CircleOp

-- Adding, fused: 3 + 5 = 8, less 1. The next rung up, multiplying, would give 2·4 = 8. With nothing on either side, 1 + 1 less 1.
#guard sadd 2 4 = 7
#guard sadd 0 0 = 1

-- Powers, fused, in both orders: 2 to the 3 is 8 and 3 to the 2 is 9, each less 1.
#guard fexp 1 2 = 7
#guard fexp 2 1 = 8
-- With 0 on either side: 1 to the 4 is 1, less 1; 4 to the 1 is 4, less 1.
#guard fexp 0 3 = 0
#guard fexp 3 0 = 3

-- Towers are built from the top down: four 2s are 2 to the (2 to the 4) = 65536, where bottom up they would give 256. Two 3s
-- are 3 to the 3 = 27. No storeys give 1.
#guard tet 2 4 = 65536
#guard tet 3 2 = 27
#guard tet 2 0 = 1

-- Towers, fused, in both orders.
#guard ftet 1 2 = 15
#guard ftet 2 1 = 26
-- With 0 on either side: a tower of 1s is 1, less 1; a tower of one 4 is 4, less 1.
#guard ftet 0 3 = 0
#guard ftet 3 0 = 3

-- Towers of towers on 2: 1, then 2, then a tower of two 2s = 4, then a tower of four 2s = 65536.
#guard (List.range 4).map (pent 2) = [1, 2, 4, 65536]

-- Fused, in both orders: 65536 less 1, and a tower of three 3s, 3 to the 27, less 1.
#guard fpent 1 2 = 65535
#guard fpent 2 1 = 7625597484986
-- With 0 on either side: towers of 1s are 1, less 1; a single 3 is 3, less 1.
#guard fpent 0 2 = 0
#guard fpent 2 0 = 2
