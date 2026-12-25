/-
  Tests of LibraryChecks: when the check for repeated facts calls a theorem a repeat of an earlier one. The small theorems here
  are made up for the test. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_1__Base
import LibraryChecks

open CircleOp Lean

namespace RepeatedFacts

theorem first (k a b : Int) : circK k a b = circK k b a := circK_comm k a b

-- Repeats: the same words, new names for the variables, the variables in another order, another kind of proof.
theorem same_words (k a b : Int) : circK k a b = circK k b a := first k a b
theorem renamed (dial x y : Int) : circK dial x y = circK dial y x := first dial x y
theorem reordered (b a k : Int) : circK k b a = circK k a b := first k b a
theorem by_rewriting (k a b : Int) : circK k a b = circK k b a := by rw [first]

-- Not repeats: a special case, another statement that uses the fact, and the general fact seen from its own special case.
theorem on_dial_two (a b : Int) : circK 2 a b = circK 2 b a := first 2 a b
theorem inside_another (k a b c : Int) : circK k (circK k a b) c = circK k (circK k b a) c := by rw [first k a b]

theorem with_itself (k a : Int) : circK k a a = circK k a a := first k a a

-- With a hypothesis: a repeat has it too. A theorem that does without it says more, and one that only adds it says nothing new.
theorem needs_one (a b : Int) (h : a = b) : circK 1 a b = circK 1 b b := by rw [h]
theorem needs_one_again (x y : Int) (same : x = y) : circK 1 x y = circK 1 y y := needs_one x y same
theorem first_if_positive (k a b : Int) (_ : 0 < a) : circK k a b = circK k b a := first k a b

-- A variable that only the hypotheses mention, here the number in between: fixing it is a special case like any other.
theorem by_a_number_between (m a b : Int) (low : a ≤ m) (high : m ≤ b) : a ≤ b := Int.le_trans low high
theorem by_a_number_between_again (x y z : Int) (high : y ≤ z) (low : x ≤ y) : x ≤ z := by_a_number_between y x z low high
theorem by_zero_between (a b : Int) (low : a ≤ 0) (high : 0 ≤ b) : a ≤ b := by_a_number_between 0 a b low high
theorem by_a_sum_between (c a b : Int) (low : a ≤ c + 1) (high : c + 1 ≤ b) : a ≤ b := by_a_number_between (c + 1) a b low high

-- The kind of number: every ring instead of every semiring is the same sentence, the whole numbers alone are a special case.
theorem on_semirings {R : Type} [Grind.CommSemiring R] (k a b : R) : circK k a b = circK k b a := circK_comm k a b
theorem on_rings {R : Type} [Grind.CommRing R] (k a b : R) : circK k a b = circK k b a := on_semirings k a b
theorem on_integers (k a b : Int) : circK k a b = circK k b a := on_semirings k a b

/-- Evaluates to whether `earlier` already says what `later` says. -/
elab "repeats% " later:ident earlier:ident : term => do
  let name (i : Ident) := Elab.realizeGlobalConstNoOverloadWithInfo i
  return toExpr (← saysTheSame (← name earlier) (← name later))

#guard repeats% same_words first
#guard repeats% renamed first
#guard repeats% reordered first
#guard repeats% by_rewriting first
#guard repeats% needs_one_again needs_one
#guard repeats% first_if_positive first
#guard repeats% by_a_number_between_again by_a_number_between
#guard repeats% on_rings on_semirings

#guard !repeats% on_dial_two first
#guard !repeats% first on_dial_two
#guard !repeats% inside_another first
#guard !repeats% with_itself first
#guard !repeats% first first_if_positive
#guard !repeats% by_zero_between by_a_number_between
#guard !repeats% by_a_sum_between by_a_number_between
#guard !repeats% on_integers on_semirings

end RepeatedFacts
