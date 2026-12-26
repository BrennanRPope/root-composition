/-
  Tests of Lean_9_2_5_4_8__I: the quarter turn, the powers of i, and exp at i·t, on fractions. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_8__I
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Limits.QuarterTurn Moves.Limits.QuarterTurn.Pt

/-- Three along and two up. -/
private def corner : Pt Fraction := ⟨3, 2⟩

#guard corner.neg = ⟨-3, -2⟩
#guard ofRat (3 / 2 : Fraction) = ⟨3 / 2, 0⟩
#guard [0, 1 / 2, -2].map (scale · corner) = [⟨0, 0⟩, ⟨3 / 2, 1⟩, ⟨-6, -4⟩]

-- Three along becomes three up, and two up becomes two to the left. Four turns come back.
#guard corner.turn = ⟨-2, 3⟩
#guard corner.turn.turn = ⟨-3, -2⟩
#guard corner.turn.turn.turn.turn = corner

-- 1, i, −1, −i, and round again.
#guard [0, 1, 2, 3, 4, 5].map (ipow (α := Fraction)) = [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩]

-- The terms of exp 2 are 1, 2, 2, 4/3 and 2/3, each turned once more than the last.
#guard [0, 1, 2, 3, 4].map (expITerm (2 : Fraction)) = [⟨1, 0⟩, ⟨0, 2⟩, ⟨-2, 0⟩, ⟨0, -4 / 3⟩, ⟨2 / 3, 0⟩]
-- At −2 the terms to the side change their sign.
#guard [0, 1, 2, 3].map (expITerm (-2 : Fraction)) = [⟨1, 0⟩, ⟨0, -2⟩, ⟨-2, 0⟩, ⟨0, 4 / 3⟩]
-- Added up, the terms along are the first of cos 2, and the terms to the side the first of sin 2.
#guard [0, 1, 2, 3, 4, 5].map (expISum (2 : Fraction)) = [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 2⟩, ⟨-1, 2⟩, ⟨-1, 2 / 3⟩, ⟨-1 / 3, 2 / 3⟩]
#guard [0, 1, 4].map (expISum (0 : Fraction)) = [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]
