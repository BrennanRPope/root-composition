/-
  Tests of Lean_0_1_1__Independence: the number systems that each break one axiom of the operation and keep the others.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_1__Independence

open CircFound.Independence
open CircleOp (TwoByTwoMatrix)

/-! ## Whole numbers with a chosen operation and wall -/

-- Adding, turning the sign and 0 are the ordinary ones. The operation and the wall are the ones handed in.
#guard (intOps (fun a b => a - 2 * b) 7).zero = 0
#guard (intOps (fun a b => a - 2 * b) 7).add 3 4 = 7
#guard (intOps (fun a b => a - 2 * b) 7).neg 3 = -3
#guard (intOps (fun a b => a - 2 * b) 7).circ 3 4 = -5
#guard (intOps (fun a b => a - 2 * b) 7).wall = 7

/-! ## Two-by-two matrices, where order matters -/

#guard TwoByTwoMatrix.add (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨5, 6, 7, 9⟩ = ⟨6, 8, 10, 13⟩
#guard TwoByTwoMatrix.neg (⟨1, -2, 3, -4⟩ : TwoByTwoMatrix Int) = ⟨-1, 2, -3, 4⟩
-- Rows times columns: 1·5 + 2·7 = 19, 1·6 + 2·8 = 22, 3·5 + 4·7 = 43, 3·6 + 4·8 = 50. The other order gives another matrix.
#guard TwoByTwoMatrix.mul (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨5, 6, 7, 8⟩ = ⟨19, 22, 43, 50⟩
#guard TwoByTwoMatrix.mul (⟨5, 6, 7, 8⟩ : TwoByTwoMatrix Int) ⟨1, 2, 3, 4⟩ = ⟨23, 34, 31, 46⟩

-- The operation is A + B + A·B, so it depends on the order too. The zero matrix changes nothing, and the wall takes everything.
#guard matOps.circ ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 8⟩ = ⟨25, 30, 53, 62⟩
#guard matOps.circ ⟨5, 6, 7, 8⟩ ⟨1, 2, 3, 4⟩ = ⟨29, 42, 41, 58⟩
#guard matOps.circ ⟨1, 2, 3, 4⟩ matOps.zero = ⟨1, 2, 3, 4⟩
#guard matOps.circ ⟨1, 2, 3, 4⟩ matOps.wall = matOps.wall
#guard matOps.zero = ⟨0, 0, 0, 0⟩
#guard matOps.wall = ⟨-1, 0, 0, -1⟩
#guard matOps.add ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 9⟩ = ⟨6, 8, 10, 13⟩
#guard matOps.neg ⟨1, -2, 3, -4⟩ = ⟨-1, 2, -3, 4⟩

/-! ## Numbers p + q·x + r·y, where grouping matters -/

#guard Tri.add ⟨2, 3, 4⟩ ⟨5, 6, 8⟩ = ⟨7, 9, 12⟩
#guard Tri.neg ⟨2, -3, 4⟩ = ⟨-2, 3, -4⟩
-- What defines them: x·x = y, y·y = x and x·y = 0, in either order.
#guard Tri.mul ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩
#guard Tri.mul ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ = ⟨0, 1, 0⟩
#guard Tri.mul ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = ⟨0, 0, 0⟩
#guard Tri.mul ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 0⟩
-- Multiplied out: 2·5 = 10; 2·6 + 3·5 + 4·7 = 55 for x; 2·7 + 4·5 + 3·6 = 52 for y.
#guard Tri.mul ⟨2, 3, 4⟩ ⟨5, 6, 7⟩ = ⟨10, 55, 52⟩
-- Why grouping matters: (x·x)·y = y·y = x, but x·(x·y) = x·0 = 0.
#guard Tri.mul (Tri.mul ⟨0, 1, 0⟩ ⟨0, 1, 0⟩) ⟨0, 0, 1⟩ = ⟨0, 1, 0⟩
#guard Tri.mul ⟨0, 1, 0⟩ (Tri.mul ⟨0, 1, 0⟩ ⟨0, 0, 1⟩) = ⟨0, 0, 0⟩

-- The operation is u + v + u·v again.
#guard triOps.circ ⟨2, 3, 4⟩ ⟨5, 6, 7⟩ = ⟨17, 64, 63⟩
#guard triOps.circ ⟨2, 3, 4⟩ triOps.zero = ⟨2, 3, 4⟩
#guard triOps.circ ⟨2, 3, 4⟩ triOps.wall = triOps.wall
#guard triOps.zero = ⟨0, 0, 0⟩
#guard triOps.wall = ⟨-1, 0, 0⟩
#guard triOps.add ⟨2, 3, 4⟩ ⟨5, 6, 8⟩ = ⟨7, 9, 12⟩
#guard triOps.neg ⟨2, -3, 4⟩ = ⟨-2, 3, -4⟩
