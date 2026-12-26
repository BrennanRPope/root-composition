/-
  Tests of Lean_9_2_5_4_53__NotNegative: when a constructive real counts as not negative. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative

open Moves Moves.Limits Moves.Limits.BracketConstructiveReals BracketConstructiveReal SmallBrackets

-- A number counts when some bracket of it has no upper end below 0.

example : (NonnegPart.ofConstructiveReals (α := Fraction)).nonneg (mk two) :=
  ⟨two, rfl, fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (0 : Fraction) ≤ 2)⟩
-- 1/2 counts, though its first lower ends are below 0. So does 0.
example : (NonnegPart.ofConstructiveReals (α := Fraction)).nonneg (mk half) :=
  ⟨half, rfl, fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (0 : Fraction) ≤ 1 / 2)⟩
example : (NonnegPart.ofConstructiveReals (α := Fraction)).nonneg (ofQ 0) :=
  ⟨Bracket.ofRat 0, rfl, fun _ => (by decide : (0 : Fraction) ≤ 0)⟩
-- −3 doesn't: 3 does, so −3 would be 0, but its last upper end is −3.
example : ¬ (NonnegPart.ofConstructiveReals (α := Fraction)).nonneg (mk minusThree) := fun h =>
  absurd ((exact ((NonnegPart.ofConstructiveReals (α := Fraction)).eq_zero h
    ⟨Bracket.neg minusThree, rfl, fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (0 : Fraction) ≤ -(-3))⟩)).2 2) (by decide)
