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

-- With a hypothesis: a repeat has it too, and a theorem without it says more.
theorem needs_one (a b : Int) (h : a = b) : circK 1 a b = circK 1 b b := by rw [h]
theorem needs_one_again (x y : Int) (same : x = y) : circK 1 x y = circK 1 y y := needs_one x y same
theorem needs_none (b : Int) : circK 1 b b = circK 1 b b := needs_one b b rfl

/-- Evaluates to whether `earlier` already says what `later` says. -/
elab "repeats% " later:ident earlier:ident : term => do
  let name (i : Ident) := Elab.realizeGlobalConstNoOverloadWithInfo i
  return toExpr (← saysTheSame (← name earlier) (← name later))

#guard repeats% same_words first
#guard repeats% renamed first
#guard repeats% reordered first
#guard repeats% by_rewriting first
#guard repeats% needs_one_again needs_one

#guard !repeats% on_dial_two first
#guard !repeats% first on_dial_two
#guard !repeats% inside_another first
#guard !repeats% needs_none needs_one

end RepeatedFacts
