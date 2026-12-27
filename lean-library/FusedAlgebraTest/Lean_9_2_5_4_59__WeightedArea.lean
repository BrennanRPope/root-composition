/-
  Unit tests for 9.2.5.4.59, the area under a falling weight times a curve: worked by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_59__WeightedArea

open Moves Moves.Limits SmallBrackets Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.WeightedArea

/-- The weight 1 − t. -/
private def straightWeight : FallingWeight Fraction where
  height t _ := ofRat (1 - t)
  nonneg t inside := fun _ => by show 0 ≤ 1 - t; have := inside.2; constructive_linarith
  falls x y _ _ ordered := fun _ => by show 1 - y ≤ 1 - x; constructive_linarith

/-- The curve 1 − t, which falls at speed 1. -/
private def straightCurve : CurveOfBoundedFall Fraction where
  value t := ofRat (1 - t)
  speed := 1
  speed_nonneg := by decide
  falls_at_most x y _ _ _ := fun _ => by show 1 - x ≤ 1 - y + 1 * (y - x); constructive_linarith

-- It starts at 1, so its depth is one unit at full speed. A curve that starts at −3 gets as low as −4.
#guard straightCurve.depth = 1
#guard ({ straightCurve with value := fun t => ofRat (-3 - t), falls_at_most := fun x y _ _ _ => fun _ => by show -3 - x ≤ -3 - y + 1 * (y - x); constructive_linarith } : CurveOfBoundedFall Fraction).depth = 4

-- The curve plus its ramp t + 1 is 2 at every point, and 2·(1 − t) has area 1. The ramp alone gives (1 + t)(1 − t) = 1 − t²,
-- area 2/3. So the area of (1 − t)² is 1 − 2/3 = 1/3.
#guard closesBetween (tiltedProduct straightWeight straightCurve).toBoxHeights.area 28 (9 / 10) (11 / 10)
#guard closesBetween (rampProduct straightWeight straightCurve).toBoxHeights.area 28 (17 / 30) (23 / 30)
example : weightedArea straightWeight straightCurve = BracketConstructiveReal.mk (tiltedProduct straightWeight straightCurve).toBoxHeights.area
    - BracketConstructiveReal.mk (rampProduct straightWeight straightCurve).toBoxHeights.area := rfl

-- The weight at 1/4 is 3/4, and outside [0, 1] it is 0.
example : straightWeight.heightAt (1 / 4) = BracketConstructiveReal.ofQ (3 / 4) :=
  (straightWeight.heightAt_eq (1 / 4) (by decide)).trans (congrArg BracketConstructiveReal.ofQ (by decide : (1 : Fraction) - 1 / 4 = 3 / 4))
example : straightWeight.heightAt 2 = 0 := dite_eq_right (by decide)
