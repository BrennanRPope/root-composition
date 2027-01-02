/-
  Tests of Lean_0_4_4__LawNonComm: the operation with its dial written in front, on whole-number matrices worked out by hand.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_4__LawNonComm
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix

open CircleOp CircleOp.LawNonComm

private abbrev Table := TwoByTwoMatrix Int
private def lowerCorner : Table := ⟨0, 0, 1, 0⟩
private def upperCorner : Table := ⟨0, 1, 0, 0⟩

-- On the number dial 2, in front or between is the same: [[0,1],[0,0]] · [[0,0],[1,0]] = [[1,0],[0,0]], twice that is the corner.
#guard circN (TwoByTwoMatrix.scalar 2) upperCorner lowerCorner = ⟨2, 1, 1, 0⟩
#guard circK (TwoByTwoMatrix.scalar 2) upperCorner lowerCorner = ⟨2, 1, 1, 0⟩
-- The other way round the corner is at the other end, and the gap is 2 · (ab − ba).
#guard circN (TwoByTwoMatrix.scalar 2) lowerCorner upperCorner = ⟨0, 1, 1, 2⟩

-- A dial that is itself a matrix, upperCorner, doesn't slide past lowerCorner. With a = b = lowerCorner, whose
-- square is 0, the corner k·a·b in front is 0, and the corner a·k·b between is lowerCorner once more.
#guard circN upperCorner lowerCorner lowerCorner = ⟨0, 0, 2, 0⟩
#guard circK upperCorner lowerCorner lowerCorner = ⟨0, 0, 3, 0⟩
-- With b = upperCorner it is the other way: k·a·b is upperCorner, a·k·b is 0.
#guard circN upperCorner lowerCorner upperCorner = ⟨0, 2, 1, 0⟩
#guard circK upperCorner lowerCorner upperCorner = ⟨0, 1, 1, 0⟩
-- Between it groups, in front it doesn't.
#guard circK upperCorner (circK upperCorner lowerCorner upperCorner) lowerCorner = circK upperCorner lowerCorner (circK upperCorner upperCorner lowerCorner)
#guard ¬ circN upperCorner (circN upperCorner lowerCorner 1) 1 = circN upperCorner lowerCorner (circN upperCorner 1 1)

-- Quaternions: i and j side by side, and their corner i·j = k. The other way round the corner is −k.
#guard Quat.circ qi qj = ⟨0, 1, 1, 1⟩
#guard Quat.circ qj qi = ⟨0, 1, 1, -1⟩
