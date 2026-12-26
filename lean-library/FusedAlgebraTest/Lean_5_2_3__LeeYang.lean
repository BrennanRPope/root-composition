/-
  Tests of Lean_5_2_3__LeeYang: the transfer matrix of a ring of sites.
  Every value is worked out by hand from [[1, z], [1, k·z]]. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_5_2_3__LeeYang

open CircleOp LeeYang

#guard ringT (2 : Int) 3 = ⟨1, 3, 1, 6⟩

-- Dial 1, z = 1: three free sites, each empty or taken, so 2·2·2 = 8 ways. Dial 0: neighbours exclude each other, so none or one of three, 4 ways.
#guard ((ringT (1 : Int) 1).pow 3).trace = 8
#guard ((ringT (0 : Int) 1).pow 3).trace = 4

-- On the wall z = −1/k (k = −1, z = 1) every ring with an odd number of sites sums to 0.
#guard [1, 3, 5].map (fun n => ((ringT (-1 : Int) 1).pow n).trace) = [0, 0, 0]
