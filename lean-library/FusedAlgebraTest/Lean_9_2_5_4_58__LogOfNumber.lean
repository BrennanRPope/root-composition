/-
  Unit tests for 9.2.5.4.58, the log of a positive number: worked by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_58__LogOfNumber

open Moves Moves.Limits SmallBrackets Moves.Limits.Bracket Moves.Limits.LogOfNumber

/-- Both of step n's cuts lie between low and high. -/
private def closesBetween (X : Bracket Fraction) (n : Nat) (low high : Fraction) : Bool := low ≤ X.lo n && X.hi n ≤ high

private theorem one_le_two : ofRat (1 : Fraction) ≤ two := fun n => match n with
  | 0 => (by decide : (1 : Fraction) ≤ 4)
  | 1 => (by decide : (1 : Fraction) ≤ 3)
  | _ + 2 => (by decide : (1 : Fraction) ≤ 2)

-- Step 0 has only the ends 1 and 4 to go on, and log 1 = 0 below. By step 40, log 2 = 0.69314… is held to four places.
#guard (logOfNumber (by decide) one_le_two).lo 0 ≤ 0
#guard closesBetween (logOfNumber (by decide) one_le_two) 40 (6931 / 10000) (6932 / 10000)
