/-
  Tests of Lean_9_2_5__OrderedFieldFacts: "equal" and "less than", decided from "at most" alone. The whole number above a
  fraction is tested with the fractions, Lean_9_2_5_7__Fraction. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open OrderedFieldFacts Moves

/-- Are the two equal, as `decEqOfDecLE` decides it? -/
private def equalByAtMost (a b : Fraction) : Bool := @decide (a = b) (decEqOfDecLE a b)

/-- Is the first less than the second, as `decLtOfDecLE` decides it? -/
private def belowByAtMost (a b : Fraction) : Bool := @decide (a < b) (decLtOfDecLE a b)

#guard equalByAtMost (1 / 2) (2 / 4)
#guard ¬ equalByAtMost (1 / 3) (1 / 2)
#guard ¬ equalByAtMost (1 / 2) (1 / 3)

#guard belowByAtMost (1 / 3) (1 / 2)
#guard ¬ belowByAtMost (1 / 2) (1 / 3)
#guard ¬ belowByAtMost (1 / 2) (2 / 4)
