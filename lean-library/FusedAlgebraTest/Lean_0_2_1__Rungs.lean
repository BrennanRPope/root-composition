/-
  Tests of Lean_0_2_1__Rungs: the rungs above and below the operation, each one the plain rung seen through x ↦ 1 + x.
  So a fused rung on a and b is the plain rung on a + 1 and b + 1, less 1. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_2_1__Rungs

open CircleOp

-- Adding, fused: 3 + 4 = 7, less 1.
#guard sadd 2 3 = 6

-- Powers, fused, in both orders: 2 to the 3 is 8 and 3 to the 2 is 9, each less 1.
#guard fexp 1 2 = 7
#guard fexp 2 1 = 8

-- Towers: three 2s are 2 to the (2 to the 2) = 16, and two 3s are 3 to the 3 = 27. No storeys give 1.
#guard tet 2 3 = 16
#guard tet 3 2 = 27
#guard tet 2 0 = 1

-- Towers, fused, in both orders.
#guard ftet 1 2 = 15
#guard ftet 2 1 = 26

-- Towers of towers on 2: 1, then 2, then a tower of two 2s = 4, then a tower of four 2s = 65536.
#guard (List.range 4).map (pent 2) = [1, 2, 4, 65536]

-- Fused, in both orders: 65536 less 1, and one 3 less 1.
#guard fpent 1 2 = 65535
#guard fpent 2 0 = 2
