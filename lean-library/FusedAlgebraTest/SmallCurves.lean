/-
  Small steps, words, a walk and a curve for the tests of the curve pages (9.2.5.9.1.1 and below), whose places, lengths and faces can be worked
  out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_1__CurveAggregates
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace SmallCurves

open Moves Moves.Layers

/-- A word's letters read as the digits of a number: 1, 2, 3 is 123. -/
def digits (word : List Nat) : Nat := word.foldl (10 * · + ·) 0

/-- The step that goes this far right and this far up. Direction 0 is to the right, 1 is up. -/
def stepBy {R : Type} (right up : R) (direction : Fin 2) : R := if direction = 0 then right else up

/-- The corners of a walk from the point 10, 20: right 2 and up 1, then left 1 and up 3, then right 4 and down 2. Direction 0 is to the
    right, 1 is up. -/
def walkCorner (t direction : Nat) : Int := (([[10, 20], [12, 21], [11, 24], [15, 22]].getD t []).getD direction 0)

/-- The height t² over the times from 0 to 2: `true` is up and `false` is across. It never climbs faster than 4, so its top speed counts as
    5 in the two directions together. -/
def squareCurve : Curve Bool (0 : Fraction) 2 :=
  Curve.graph (fun t => t * t) (L := 4) (by decide) (by decide) fun x y hx hxy hy => by
    have below : 0 ≤ (y - x) * (4 - (x + y)) :=
      OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    have above : 0 ≤ (y - x) * (4 + (x + y)) :=
      OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    exact ⟨show y * y - x * x ≤ 4 * (y - x) by constructive_linarith, show x * x - y * y ≤ 4 * (y - x) by constructive_linarith⟩

/-- The same curve from time 1/2 to time 1 only. -/
def middlePart : Curve Bool (1 / 2 : Fraction) 1 := squareCurve.part (by decide) (by decide) (by decide)

end SmallCurves
