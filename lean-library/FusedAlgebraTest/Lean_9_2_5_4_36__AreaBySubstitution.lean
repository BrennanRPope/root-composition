/-
  Tests of Lean_9_2_5_4_36__AreaBySubstitution: sums over boxes of different widths, and a slope turned by an angle. How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution

open Moves Moves.Limits Moves.Limits.AreaBySubstitution

/-- Edges at 2, 3, 5 and 9: boxes 1, 2 and 4 wide. -/
private def edge (j : Nat) : Fraction := [2, 3, 5, 9].getD j 9

-- t² over those boxes: 4·1, 9·2 and 25·4.
#guard [0, 1, 2, 3].map (unevenSum (fun t => t * t) edge) = [0, 4, 22, 122]
-- 3 times half of 1, 4 and 16.
#guard [0, 1, 2, 3].map (unevenErr 3 edge) = [0, 3 / 2, 15 / 2, 63 / 2]

/-! ## A turned slope

Slope 1/3 turned by the angle of slope 1/2 is slope 1, since 1/2 + 1/3 = 5/6 and 1 − 1/6 = 5/6. -/

#guard turnedSlope (1 / 2 : Fraction) (1 / 3) = 1
#guard turnedSlope (-1 / 2 : Fraction) (1 / 3) = -1 / 7
-- With 1/4 in place of 1/3: (5/4)/(49/64), as a rate and as a bound on the stretch.
#guard turnedSlopeRate (1 / 2 : Fraction) (1 / 4) = 80 / 49
#guard turnStretch (1 / 2 : Fraction) (1 / 4) = 80 / 49
-- (1/2)·(5/4)/(343/512).
#guard turnBend (1 / 2 : Fraction) (1 / 4) = 320 / 343

/-! ## The angle as an area -/

/-- The area under 1/(1 + t²) from 0 to 2, whose heights move no faster than 1. -/
private def areaToTwo : Bracket Fraction := angleArea 2 (by decide)

-- One box of height 1 is 2, with half of 2·2 of room on either side. Two of heights 1 and 1/2 are 3/2, with half the room.
-- Four, half as wide again, are half of 1 + 4/5 + 1/2 + 4/13: 339/260, give or take 1/2.
#guard [0, 1, 2].map (fun n => (areaToTwo.lo n, areaToTwo.hi n)) = [(0, 4), (1 / 2, 5 / 2), (209 / 260, 469 / 260)]
