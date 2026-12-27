/-
  Areas that grow by shells and can be worked out by hand, for the tests of the pages on areas out to both ends (9.2.5.4.33 and
  after it). How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_33__GammaOfNumber

namespace SmallShells

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.GammaOfNumber

/-- The height 1, cut from 1/(j + 1) to 3 − 2/(j + 1), so that the whole is 3. -/
def flatShells : ShellBounds Fraction where
  piece x y _ _ := ofRat (y - x)
  piece_nonneg x y _ inOrder := fun _ => (by constructive_linarith : 0 ≤ y - x)
  piece_join {x y z} _ _ _ := ⟨fun _ => (by constructive_linarith : z - x ≤ y - x + (z - y)),
    fun _ => (by constructive_linarith : y - x + (z - y) ≤ z - x)⟩
  piece_zero x _ := fun _ => (by constructive_linarith : x - x ≤ 0)
  inner := overNext
  outer j := 3 - 2 * overNext j
  inner_pos := overNext_pos
  inner_succ_le j := overNext_anti (Nat.le_succ j)
  inner_le_outer j := by
    have := overNext_anti (𝕜 := Fraction) (Nat.zero_le j)
    have : (overNext 0 : Fraction) = 1 := by decide
    constructive_linarith
  outer_le_succ j := by have := overNext_anti (𝕜 := Fraction) (Nat.le_succ j); constructive_linarith
  nearC := 1
  farC := 2
  nearC_nonneg := by decide
  farC_nonneg := by decide
  near_shell k := fun _ => by
    show (overNext k - overNext (k + 1) : Fraction) ≤ 1 * (overNext k - overNext (k + 1)); constructive_linarith
  far_shell k := fun _ => by
    show 3 - 2 * overNext (k + 1) - (3 - 2 * overNext k) ≤ (2 * (overNext k - overNext (k + 1)) : Fraction); constructive_linarith

end SmallShells
