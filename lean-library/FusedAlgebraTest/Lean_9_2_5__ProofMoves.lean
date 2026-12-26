/-
  Tests of Lean_9_2_5__ProofMoves: a number seen as its line, and a line applied over and over. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

open SlopeIntercept Moves

/-- A line as the pair (slope, intercept), so that two can be compared. -/
private def slopeAndIntercept (f : Aff Int) : Int × Int := (f.slope, f.b)

-- 2 on dial 1 is the line y = 3x + 2, and on dial 0 it is y = x + 2. 1 on dial −1 is at the wall: y = 1, a flat line.
#guard slopeAndIntercept (view_as_affine_map 1 2) = (3, 2)
#guard slopeAndIntercept (view_as_affine_map 0 2) = (1, 2)
#guard slopeAndIntercept (view_as_affine_map (-1) 1) = (0, 1)

-- y = 2x + 3 twice is 2(2x + 3) + 3 = 4x + 9, and three times 2(4x + 9) + 3 = 8x + 21. Not at all, it is y = x.
#guard slopeAndIntercept (Aff.iter ⟨2, 3⟩ 0) = (1, 0)
#guard slopeAndIntercept (Aff.iter ⟨2, 3⟩ 1) = (2, 3)
#guard slopeAndIntercept (Aff.iter ⟨2, 3⟩ 2) = (4, 9)
#guard slopeAndIntercept (Aff.iter ⟨2, 3⟩ 3) = (8, 21)
