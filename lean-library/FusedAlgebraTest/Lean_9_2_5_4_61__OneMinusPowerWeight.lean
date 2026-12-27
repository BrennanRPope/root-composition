/-
  Unit tests for 9.2.5.4.61, the weight (1 − x^p)^a: worked by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_61__OneMinusPowerWeight

open Moves Moves.Limits SmallBrackets Moves.Limits.Bracket Moves.Limits.OneMinusPowerWeight

/-- Both of step n's cuts lie between low and high. -/
private def closesBetween (X : Bracket Fraction) (n : Nat) (low high : Fraction) : Bool := low ≤ X.lo n && X.hi n ≤ high

private theorem power_at_least_one : ofRat (1 : Fraction) ≤ ofRat 2 := fun _ => (by decide : (1 : Fraction) ≤ 2)

-- (1/2)² = 1/4, 0² = 0, and nothing below 0.
#guard closesBetween (powerFromZero (ofRat (2 : Fraction)) (1 / 2)) 8 (24 / 100) (26 / 100)
#guard ((powerFromZero (ofRat (2 : Fraction)) 0).hi 3, (powerFromZero (ofRat (2 : Fraction)) (-1)).hi 3) = (0, 0)
-- 1 − (1/2)² = 3/4.
#guard closesBetween (oneMinusPower (ofRat (2 : Fraction)) (1 / 2)) 8 (74 / 100) (76 / 100)
-- The far end is exactly 0.
#guard ((weightHeight (ofRat 2) power_at_least_one (ofRat (1 / 2 : Fraction)) 1 (by decide)).lo 4, (weightHeight (ofRat 2) power_at_least_one (ofRat (1 / 2 : Fraction)) 1 (by decide)).hi 4) = (0, 0)
