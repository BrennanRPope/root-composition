/-
  Tests of Lean_7_1_4__Clifford: the operation on multivectors of the plane, with a multivector on the dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_4__Clifford

open CliffordW

-- Two directions that square to 1. Their product is the unit area, once on dial 1 and twice on dial 2.
#guard G4.star 1 1 .one ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 1, 1, 1⟩
#guard G4.star 1 1 ⟨2, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 1, 1, 2⟩
-- The other way round the area is turned over.
#guard G4.star 1 1 .one ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 1, 1, -1⟩
