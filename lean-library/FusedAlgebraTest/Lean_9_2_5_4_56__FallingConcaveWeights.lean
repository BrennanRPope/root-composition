/-
  Unit tests for 9.2.5.4.56, falling concave weights: the two stacks, the excess of two boxes and the fall increments, worked
  by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_56__FallingConcaveWeights

open Moves.Limits.FallingConvexWeights Moves.Limits.FallingConcaveWeights CircleOp CircleOp.E

/-- An arrow of length 2, not turned. -/
private def doubling : ComplexNumber Int := ⟨2, 0⟩
/-- A quarter turn that also grows: 1 + i. -/
private def growingTurn : ComplexNumber Int := ⟨1, 1⟩

-- Two boxes of heights 1 and 1 are the weights 1, 2: 1 + 2·2 = 5, and in reverse 2 + 1·2 = 4.
#guard (boxStack doubling (fun _ => 1) 2).re = 5
#guard (reversedBoxStack doubling (fun _ => 1) 2).re = 4
-- No boxes, nothing.
#guard ((boxStack doubling (fun _ => 1) 0).re, (reversedBoxStack doubling (fun _ => 1) 0).re) = (0, 0)
-- Heights 1, 0, 3 on 1 + i are the weights 1, 1, 4: 1 + (1 + i) + 4·2i = 2 + 9i, and in reverse 4 + (1 + i) + 2i = 5 + 3i.
#guard let d := fun k : Nat => if k = 0 then (1 : Int) else if k = 2 then 3 else 0
  ((boxStack growingTurn d 3).re, (boxStack growingTurn d 3).im) = (2, 9)
    && ((reversedBoxStack growingTurn d 3).re, (reversedBoxStack growingTurn d 3).im) = (5, 3)
-- 1·(4 − 1) + 1·(4 − 1) = 6 for two boxes of one arrow; a box of no arrows has no excess: 0·(4² − 1) + 9·(1 − 1) = 0.
#guard (boxExcess doubling 1 1, boxExcess doubling 0 2) = (6, 0)
-- |S 2|² = |2 + i|² = 5 and |S 1|² = 1 with |1 + i|² = 2: 5·(2 − 1) + 1·(4 − 1) = 8.
#guard boxExcess growingTurn 2 1 = 8
-- Weights 9, 8, 5, 0 fall by 1, 3, 5: increments 1, 2, 2, and they add back to the fall 5.
#guard [0, 1, 2].map (fallIncrement fun j => 9 - (j : Int) * j) = [1, 2, 2]
#guard rsum (fallIncrement fun j => 9 - (j : Int) * j) 3 = 5
-- The margin at w = 2, v = 1/2, r = 2 over fractions, weights 3, 2, 0: the total is 3 + 2·(2 + 1/2) = 8, and with w − 1 = 1 the
-- bound is (2 − 1)·3·2·(1 − 1/4) = 9/2.
#guard let w : ComplexNumber Rat := ⟨2, 0⟩
  let v : ComplexNumber Rat := ⟨1 / 2, 0⟩
  let h : Nat → Rat := fun j => if j = 0 then 3 else if j = 1 then 2 else 0
  let total := ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) 2
  total.re = 8 ∧ (2 - 1) * h 0 * (2 * (1 - (1 / 2) ^ 2)) = 9 / 2 ∧ (9 / 2 : Rat) ≤ total.re
