/-
  A small curve for the tests of the curve pages (9.2.5.9.1.1 and below), whose places, lengths and faces can be worked out by hand. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_1__CurveAggregates
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace SmallCurves

open Moves Moves.Layers

/-- The height t² over the times from 0 to 2: `true` is up and `false` is across. It never climbs faster than 4, so its top speed counts as
    5 in the two directions together. -/
def squareCurve : Curve Bool (0 : Fraction) 2 :=
  Curve.graph (fun t => t * t) (L := 4) (by decide) (by decide) fun x y hx hxy hy => by
    have below : 0 ≤ (y - x) * (4 - (x + y)) :=
      OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    have above : 0 ≤ (y - x) * (4 + (x + y)) :=
      OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    exact ⟨show y * y - x * x ≤ 4 * (y - x) by constructive_linarith, show x * x - y * y ≤ 4 * (y - x) by constructive_linarith⟩

end SmallCurves
