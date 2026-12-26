/-
  Tests of Lean_9_2_5_1__Candidates: a chain read as lines, solving without dividing, a bound with both slopes at least 0, and
  the list functions with the operation built in. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Borrowed Moves.Limits SlopeIntercept CircleOp

/-! ## A chain, read as lines -/

/-- The slope and intercept of a list's lines, composed. -/
private def composedLine (k : Int) (l : List Int) : Int × Int := ((foldLines k l).slope, (foldLines k l).b)

-- On dial 2 the slopes of 2, 3 and 5 are 5, 7 and 11, with product 385, and the aggregate is 192. No links: y = x.
#guard composedLine 2 [2, 3, 5] = (385, 192)
#guard composedLine 2 [] = (1, 0)
-- On dial −1 the slopes are −1, −2 and −4, with product −8, and 10 − 31 + 30 = 9.
#guard composedLine (-1) [2, 3, 5] = (-8, 9)

/-! ## A property that composing keeps -/

private instance (n : Nat) [NeZero n] (k : Fin n) (P : Fin n → Prop) [DecidablePred P] : Decidable (Guarded k P) := by
  unfold Guarded; infer_instance

-- On a clock of 5 hours at dial 1, two numbers that aren't at the wall (4, which is −1) never compose to it.
#guard Guarded (1 : Fin 5) (· ≠ 4)
-- On a clock of 6 they can: 1 ∘ 2 = 5, since 2·3 is 0 there.
#guard ¬ Guarded (1 : Fin 6) (· ≠ 5)
-- Being at the wall is kept as well, but 0 isn't there.
#guard ¬ Guarded (1 : Fin 5) (· = 4)
-- At dial 2 the wall on a clock of 5 is at 2, since 1 + 2·2 is 0 there.
#guard Guarded (2 : Fin 5) (· ≠ 2)
#guard ¬ Guarded (2 : Fin 5) (· ≠ 4)
-- Nothing composed with nothing is nothing.
#guard Guarded (1 : Fin 5) (· = 0)

/-! ## Solving without dividing -/

-- y = 2x + 3 at 5/7 is (10 + 21)/7 = 31/7, kept as the pair 31, 7.
#guard applyH (⟨2, 3⟩ : Aff Int) (5, 7) = (31, 7)
-- 2x + 3 = 13 at x = 10/2. The flat line y = 3 never gets to 13: the pair has 0 below.
#guard solveH (⟨2, 3⟩ : Aff Int) 13 = (10, 2)
#guard solveH (⟨0, 3⟩ : Aff Int) 13 = (10, 0)

#guard solveOpt (⟨2, 3⟩ : Aff Fraction) 13 = some 5
#guard solveOpt (⟨-2, 3⟩ : Aff Fraction) 4 = some (-1 / 2)
#guard solveOpt (⟨0, 3⟩ : Aff Fraction) 13 = none
#guard solveOpt (⟨0, 3⟩ : Aff Fraction) 3 = none

/-! ## A bound that composing keeps: at most, with neither slope below 0 -/

/-- Does a go with b as its bound, on dial k? -/
private def isBoundedBy (k a b : Fraction) : Bool :=
  @decide ((boundWithNonnegativeSlope (NonnegPart.ofLinearOrder (K := Fraction)) k).rel a b)
    (by dsimp only [boundWithNonnegativeSlope, NonnegPart.ofLinearOrder]; infer_instance)

#guard isBoundedBy 1 1 2
#guard isBoundedBy 1 2 2
#guard ¬ isBoundedBy 1 2 1
-- A slope of 0 still counts, a slope below 0 doesn't: on dial 1 the slopes of −1 and −2 are 0 and −1.
#guard isBoundedBy 1 (-1) 0
#guard ¬ isBoundedBy 1 (-2) 0
-- On dial −1 it is the larger number that can go wrong: the slopes of 1 and 2 are 0 and −1.
#guard isBoundedBy (-1) (1 / 2) 1
#guard ¬ isBoundedBy (-1) (1 / 2) 2
-- On dial 2 the slope at −2/3 is 1 − 4/3, which is negative, though 1 − 2/3 isn't.
#guard ¬ isBoundedBy 2 (-2 / 3) 0

/-! ## Swapping, and the list functions -/

#guard swizzle ((2 : Int), 5) = (5, 2)

-- On dial 2: 3 ∘ 5 = 8 + 30 = 38 and 4 ∘ 6 = 10 + 48 = 58. What has no partner is dropped.
#guard Veneer.zip (2 : Int) [3, 4] [5, 6] = [38, 58]
#guard Veneer.zip (2 : Int) [3, 4, 9] [5, 6] = [38, 58]
#guard Veneer.zip (2 : Int) [] [5, 6] = []
-- On dial −1: 8 − 15 = −7 and 10 − 24 = −14.
#guard Veneer.zip (-1 : Int) [3, 4] [5, 6] = [-7, -14]

-- The aggregate so far: 0, then 3, then 3 ∘ 4 = 31, then 31 ∘ 5 = 36 + 310 = 346.
#guard Veneer.scan (2 : Int) [3, 4, 5] = [0, 3, 31, 346]
#guard Veneer.scan (2 : Int) [] = [0]
-- On dial −1: 3 ∘ 4 = 7 − 12 = −5, then −5 ∘ 5 = 0 + 25 = 25.
#guard Veneer.scan (-1 : Int) [3, 4, 5] = [0, 3, -5, 25]
