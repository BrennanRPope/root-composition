/-
  A height that can be worked out by hand, as a rising part times a falling one, for the tests of the pages on areas by boxes
  (9.2.5.4.28 and after it). How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas

namespace SmallHeights

open Moves Moves.Limits Moves.Limits.BoxAreas

/-- The height t·(top − t) from `left` to `right`. -/
def bumpBetween {left right : Fraction} (top : Fraction) (nonneg : 0 ≤ left) (inOrder : left ≤ right) (below : right ≤ top) :
    RisingFalling left right where
  le := inOrder
  rising t _ := Bracket.ofRat t
  falling t _ := Bracket.ofRat (top - t)
  rising_nonneg t inside := fun _ => (by have := inside.1; constructive_linarith : 0 ≤ t)
  falling_nonneg t inside := fun _ => (by have := inside.2; constructive_linarith : 0 ≤ top - t)
  rises x y _ _ inOrder := fun _ => inOrder
  falls x y _ _ inOrder := fun _ => (by constructive_linarith : top - y ≤ top - x)

end SmallHeights
