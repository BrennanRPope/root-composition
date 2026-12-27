/-
  Tests of Lean_9_2_5_4_12__CosHalfPi: what it means to have an angle, and π/2 from two small angles. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.CosHalfPi

-- 0 points along (1, 0), so neither 0 nor 1 can stand for both.
example : ¬ HasAngle (ofRat (0 : Fraction)) 0 0 := fun h => absurd (h.1.1 0) (by decide)
example : ¬ HasAngle (ofRat (0 : Fraction)) 1 1 := fun h => absurd (h.2.2 0) (by decide)

-- (5 + i)² is 24 + 10i, which points along (12/13, 5/13), and twice the angle of slope 1/5 does too.
example : HasAngle (angleFifth (α := Fraction)) (12 / 13) (5 / 13) := angleFifth_angle

-- Twice 1/5, and then twice 1/3 of 1/125 off, with twice 1/5 of 1/3125 on top.
#guard [0, 1].map (fun n => ((angleFifth (α := Fraction)).lo n, (angleFifth (α := Fraction)).hi n)) =
  [(0, 2 / 5), (2 / 5 - 2 / 375, 2 / 5 - 2 / 375 + 2 / 15625)]
-- The same for slope 1/239, with 239³ and 239⁵ for 125 and 3125.
#guard [0, 1].map (fun n => ((angleSmall (α := Fraction)).lo n, (angleSmall (α := Fraction)).hi n)) =
  ([(0, 2 / 239), (2 / 239 - 2 / (3 * 239 ^ 3), 2 / 239 - 2 / (3 * 239 ^ 3) + 2 / (5 * 239 ^ 5))] : List (Fraction × Fraction))

-- Four of the first less one of the second. Half of π is given another way, and starts between 8/5 and −2/239 too.
#guard ((machinAngle (α := Fraction)).lo 0, (machinAngle (α := Fraction)).hi 0) = (-2 / 239, 8 / 5)
#guard ((halfPi (α := Fraction)).lo 0, (halfPi (α := Fraction)).hi 0) = (-2 / 239, 8 / 5)
-- After two rounds both are between 1.5707 and 1.5708.
#guard [machinAngle, halfPi (α := Fraction)].all fun angle => 15707 / 10000 < angle.lo 2 ∧ angle.hi 2 < 15708 / 10000
