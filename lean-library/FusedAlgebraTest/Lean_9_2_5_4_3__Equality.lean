/-
  Tests of Lean_9_2_5_4_3__Equality: when two numbers given by brackets are equal, and a number from cuts that never cross. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality
import FusedAlgebraTest.SmallBrackets

open Moves Moves.Limits Moves.Limits.Bracket SmallBrackets

/-! ## Equal numbers -/

-- 2 as a closing bracket and 2 as a fraction are the same number, though their ends differ.
example : Equal two (ofRat 2) :=
  ⟨fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2),
    fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)⟩
-- 2 is at most 5, but 5 isn't at most 2, so they aren't equal, whichever stands first.
example : ¬ Equal two five := fun h => absurd (h.2 2) (by decide)
example : ¬ Equal five two := fun h => absurd (h.1 2) (by decide)

/-! ## A fraction inside a bracket -/

private instance (x : Bracket Fraction) (n : Nat) (p : Fraction) : Decidable (x.Holds n p) := by unfold Holds; infer_instance

-- At the first step 2 lies between 1 and 4, both ends counted.
#guard two.Holds 0 1
#guard two.Holds 0 (5 / 2)
#guard two.Holds 0 4
#guard ¬ two.Holds 0 (1 / 2)
#guard ¬ two.Holds 0 5
-- At the next step the bracket runs from 3/2 to 3 and has let go of 1 and 4. Once it is closed only 2 is left.
#guard ¬ two.Holds 1 1
#guard ¬ two.Holds 1 4
#guard two.Holds 2 2
#guard ¬ two.Holds 2 (5 / 2)
-- A bracket of zero width holds its own fraction and no other.
#guard (ofRat (1 / 3 : Fraction)).Holds 0 (1 / 3)
#guard ¬ (ofRat (1 / 3 : Fraction)).Holds 0 (1 / 2)

/-! ## A number from cuts that never cross -/

/-- Lower cuts that go back twice: 1, 0, 2, 3/2, and then 2 for good. -/
private def lowerCuts : Nat → Fraction
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 3 / 2
  | _ => 2

/-- Upper cuts that go back twice: 4, 5, 3, 4, and then 2 for good. -/
private def upperCuts : Nat → Fraction
  | 0 => 4
  | 1 => 5
  | 2 => 3
  | 3 => 4
  | _ => 2

-- The largest so far and the smallest so far.
#guard (List.range 5).map (runMax lowerCuts) = [1, 1, 2, 2, 2]
#guard (List.range 5).map (runMin upperCuts) = [4, 4, 3, 3, 2]
-- The other way round, each takes a new value where the other keeps the old one.
#guard (List.range 5).map (runMax upperCuts) = [4, 5, 5, 5, 5]
#guard (List.range 5).map (runMin lowerCuts) = [1, 0, 0, 0, 0]

/-- The number that these cuts close on: 2 lies between every lower cut and every upper one, and at step 4 they meet. -/
private def fromCuts : Bracket Fraction :=
  have lower : ∀ k, lowerCuts k ≤ 2
    | 0 | 1 | 2 | 3 => by decide
    | _ + 4 => OrderedFieldFacts.le_refl
  have upper : ∀ k, 2 ≤ upperCuts k
    | 0 | 1 | 2 | 3 => by decide
    | _ + 4 => OrderedFieldFacts.le_refl
  ofConsistentCuts lowerCuts upperCuts (fun k j => OrderedFieldFacts.le_trans (lower k) (upper j))
    fun ε hε => ⟨4, by show (2 : Fraction) - 2 ≤ ε; constructive_linarith⟩

#guard (List.range 5).map fromCuts.lo = [1, 1, 2, 2, 2]
#guard (List.range 5).map fromCuts.hi = [4, 4, 3, 3, 2]
