/-
  Tests of Lean_9_2_5_4_54__ComplexFromConstructiveReals: one over a number read from a later step, numbers apart from 0, and the
  quarter turn. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.ComplexFromConstructiveReals
open SmallBrackets CircleOp

-- 2 is between 1 and 4, then 3/2 and 3. From step 1 on the first cut is left out. 1/4 is above 0 only from step 1 on.
#guard firstThree (recipOfPos two 0 (by decide)) = [(1 / 4, 1), (1 / 3, 2 / 3), (1 / 2, 1 / 2)]
#guard firstThree (recipOfPos two 1 (by decide)) = [(1 / 3, 2 / 3), (1 / 2, 1 / 2), (1 / 2, 1 / 2)]
#guard firstThree (recipOfPos quarter 1 (by decide)) = [(4, 4), (4, 4), (4, 4)]

-- 1/4 and −3 are apart from 0, and 0 isn't.
example : Apart (BracketConstructiveReal.mk quarter) := ⟨quarter, 1, rfl, .inl (by decide)⟩
example : Apart (BracketConstructiveReal.mk minusThree) := ⟨minusThree, 0, rfl, .inr (by decide)⟩
example : ¬ Apart (BracketConstructiveReal.mk (ofRat (0 : Fraction))) := fun ⟨_, step, same, away⟩ =>
  have equal := BracketConstructiveReal.exact same
  away.elim (fun above => absurd (OrderedFieldFacts.lt_of_lt_of_le above (equal.1 step)) (by decide : ¬ (0 : Fraction) < 0))
    (fun below => absurd (OrderedFieldFacts.lt_of_le_of_lt (equal.2 step) below) (by decide : ¬ (0 : Fraction) < 0))

-- 3 + 5i as a table, and i, which turns (1, 0) into (0, 1).
#guard turnStretch (⟨3, 5⟩ : ComplexNumber Int) = ⟨3, -5, 5, 3⟩
#guard quarterTurn (R := Int) = ⟨0, -1, 1, 0⟩

-- 3 and 5 sent to 30 and 50, with 7 in the place of i: 30 + 50·7.
#guard quarterTurnAction (fun number : Int => 10 * number) (7 : Int) ⟨3, 5⟩ = 380
