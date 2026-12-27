/-
  Tests of Lean_9_2_5_4_26__BoxAreas: floors and ceilings on boxes, sums over pieces and grids, and the area under heights
  that are numbers. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas

open Moves Moves.Limits Moves.Limits.ToInfinity Moves.Limits.BoxAreas SmallBrackets

/-! ## Floors and ceilings -/

/-- The height t on [1, 3]. -/
private def ramp : Heights (1 : Fraction) 3 := fun t _ => Bracket.ofRat t

-- On the box from 2 to 3 the ramp lies from 2 to 3, both ends counted.
example : IsFloorOn ramp 2 3 2 := fun _ _ first _ _ => first
example : ¬ IsFloorOn ramp 2 3 (5 / 2) := fun h => absurd (h 2 (by decide) (by decide) (by decide) 0) (by decide)
example : IsCeilingOn ramp 2 3 3 := fun _ _ _ last _ => last
example : ¬ IsCeilingOn ramp 2 3 (5 / 2) := fun h => absurd (h 3 (by decide) (by decide) (by decide) 0) (by decide)
-- A box that sticks out is looked at only where there are heights: up to 3, and from 1.
example : IsCeilingOn ramp 2 5 3 := fun _ inside _ _ _ => inside.2
example : IsFloorOn ramp (-5) 2 1 := fun _ inside _ _ _ => inside.1

/-- The height t·(3 − t) on [0, 3]: 0 at both ends, 2 at 1 and at 2, and more in between. -/
private def bump : Heights (0 : Fraction) 3 := fun t _ => Bracket.ofRat (t * (3 - t))

/-- The same turned over: 0 at both ends, −2 at 1 and at 2, and less in between. -/
private def valley : Heights (0 : Fraction) 3 := fun t _ => Bracket.ofRat (t * (t - 3))

-- From 1 to 2 the bump is at least 2 and the valley at most −2. On a box that goes on to either end they aren't.
example : IsFloorOn bump 1 2 2 := fun t _ first last _ => show 2 ≤ t * (3 - t) by
  have := OrderedFieldFacts.mul_nonneg (show 0 ≤ t - 1 by constructive_linarith) (show 0 ≤ 2 - t by constructive_linarith);
  constructive_linarith
example : ¬ IsFloorOn bump 0 2 2 := fun h => absurd (h 0 (by decide) (by decide) (by decide) 0) (by decide)
example : ¬ IsFloorOn bump 1 3 2 := fun h => absurd (h 3 (by decide) (by decide) (by decide) 0) (by decide)
example : IsCeilingOn valley 1 2 (-2) := fun t _ first last _ => show t * (t - 3) ≤ -2 by
  have := OrderedFieldFacts.mul_nonneg (show 0 ≤ t - 1 by constructive_linarith) (show 0 ≤ 2 - t by constructive_linarith);
  constructive_linarith
example : ¬ IsCeilingOn valley 0 2 (-2) := fun h => absurd (h 0 (by decide) (by decide) (by decide) 0) (by decide)
example : ¬ IsCeilingOn valley 1 3 (-2) := fun h => absurd (h 3 (by decide) (by decide) (by decide) 0) (by decide)
-- The bump is 0 at both ends of the box from 0 to 3, and still 1 is no ceiling there.
example : ¬ IsCeilingOn bump 0 3 1 := fun h => absurd (h 1 (by decide) (by decide) (by decide) 0) (by decide)

/-! ## Pieces -/

-- From 1 to 2 at height 5, then from 2 to 4 at height −2: 5·1 − 2·2. The boxes, 0 to 3 and 1 to 6, don't count.
#guard pieceSum (1 : Fraction) [(2, 0, 3, 5), (4, 1, 6, -2)] = 1
#guard pieceSum (1 : Fraction) [] = 0
#guard pieceEnd (1 : Fraction) [(2, 0, 3, 5), (4, 1, 6, -2)] = 4
#guard pieceEnd (1 : Fraction) [] = 1

/-- The left end of the box plus its right end: a rule that knows which end is which, and passes heights up to it. -/
private def UpToThreeLeftPlusRight (x y h : Fraction) : Prop := h ≤ 3 * x + y

-- Pieces between 2 and 10, starting from 4. The heights 16 and 28 are 3·3 + 7 and 3·6 + 10, so just let through.
example : Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 6, 10, 28)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
-- A later box may start before an earlier one, and a piece may stay where it is.
example : Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 2, 10, 16)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : Pieces 2 10 UpToThreeLeftPlusRight 4 [(4, 2, 4, 10)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : Pieces 2 10 UpToThreeLeftPlusRight 11 [] := trivial
-- One thing wrong in each: a box from before 2, a box that starts after its piece, a piece that goes back, a box that ends before
-- its piece, a box past 10, and a height too high.
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 1, 7, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 5, 7, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(3, 2, 7, 5)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 5, 8)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 11, 15)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 17)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
-- The same is asked of the second piece, which starts where the first one ends, at 6: a box from before 2, and a piece that goes back.
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 1, 10, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (5, 3, 10, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide

/-! ## Grids -/

/-- Ten times the left end of a box plus its right end. -/
private def tenLeftPlusRight (x y : Fraction) : Fraction := 10 * x + y

-- From 1 to 3 in two boxes. Each piece fills its box.
#guard gridPieces 1 3 1 tenLeftPlusRight 0 2 = [(2, 1, 2, 12), (3, 2, 3, 23)]
#guard gridPieces 1 3 1 tenLeftPlusRight 1 1 = [(3, 2, 3, 23)]
#guard gridPieces 1 3 1 tenLeftPlusRight 0 0 = []
-- 13·2, then 12 + 23, then half of 23/2 + 17 + 45/2 + 28.
#guard [0, 1, 2].map (gridSum 1 3 tenLeftPlusRight) = [26, 35, 79 / 2]

/-! ## A rising number times a falling one

At t the rising part is t and the falling part 5 − t, each within 2 at first, then within 1, and then exact. -/

/-- The height t·(5 − t) on [1, 3]. -/
private def closingBump : RisingFalling (1 : Fraction) 3 where
  le := by decide
  rising t _ := closingEvenly t
  falling t _ := closingEvenly (5 - t)
  rising_nonneg t inside := fun
    | 0 => (by have := inside.1; constructive_linarith : 0 ≤ t + 2)
    | 1 => (by have := inside.1; constructive_linarith : 0 ≤ t + 1)
    | _ + 2 => (by have := inside.1; constructive_linarith : 0 ≤ t)
  falling_nonneg t inside := fun
    | 0 => (by have := inside.2; constructive_linarith : 0 ≤ 5 - t + 2)
    | 1 => (by have := inside.2; constructive_linarith : 0 ≤ 5 - t + 1)
    | _ + 2 => (by have := inside.2; constructive_linarith : 0 ≤ 5 - t)
  rises x y _ _ inOrder := fun
    | 0 => (by constructive_linarith : x - 2 ≤ y + 2)
    | 1 => (by constructive_linarith : x - 1 ≤ y + 1)
    | _ + 2 => inOrder
  falls x y _ _ inOrder := fun
    | 0 => (by constructive_linarith : 5 - y - 2 ≤ 5 - x + 2)
    | 1 => (by constructive_linarith : 5 - y - 1 ≤ 5 - x + 1)
    | _ + 2 => (by constructive_linarith : 5 - y ≤ 5 - x)

-- The falling part, 5 − t, at step 0, 1 and 2 at t = 2, and 0 at points outside [1, 3]. The ends 1 and 3 are inside.
#guard [0, 1, 2].map (fun m => (loAt closingBump.falling m 2, hiAt closingBump.falling m 2)) = [(1, 5), (2, 4), (3, 3)]
#guard [0, 1, 3, 4].map (loAt closingBump.falling 2) = [0, 4, 2, 0]
#guard [0, 1, 3, 4].map (hiAt closingBump.falling 2) = [0, 4, 2, 0]

-- At t = 2 the two parts lie from 0 to 4 and 1 to 5, then 1 to 3 and 2 to 4, and are then 2 and 3.
#guard firstThree (closingBump.height 2 (by decide)) = [(0, 20), (2, 12), (6, 6)]

-- On the box from 1 to 2, the lower ends of the rising part at 1 and of the falling part at 2: −1 taken as 0, times 1. Then 0·2 and
-- 1·3.
#guard [0, 1, 2].map (fun m => closingBump.floor m 1 2) = [0, 0, 3]
-- On the box from 1 to 3 the falling part's lower ends are 0, 1 and 2. The other way round the box would read 3·4.
#guard [0, 1, 2].map (fun m => closingBump.floor m 1 3) = [0, 0, 2]
-- The upper ends of the rising part at the right and of the falling part at the left: 5·6, 4·5 and 3·4.
#guard [0, 1, 2].map (fun m => closingBump.ceiling m 1 3) = [30, 20, 12]

/-! ## The area

The walk through grids and precisions goes (0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2): the first number says how often the boxes
halve. The last one is a single box, 2 wide, with the exact numbers: 2·2 below and 2·12 above. -/

#guard [0, 1, 2, 3, 4, 5].map closingBump.toBoxHeights.cutLo = [0, 0, 0, 0, 1, 4]
#guard [0, 1, 2, 3, 4, 5].map closingBump.toBoxHeights.cutHi = [60, 49, 40, 44, 31, 24]
-- The area keeps the best cut so far, so 44 doesn't undo 40. It is 34/3, which stays inside.
#guard [0, 1, 2, 3, 4, 5].map closingBump.toBoxHeights.area.lo = [0, 0, 0, 0, 1, 4]
#guard [0, 1, 2, 3, 4, 5].map closingBump.toBoxHeights.area.hi = [60, 49, 40, 40, 31, 24]
#guard firstThree (closingBump.toBoxHeights.height 2 (by decide)) = [(0, 20), (2, 12), (6, 6)]

-- The height 1 on [0, 1]: a flat 1 times a flat 1, with area 1 from the first step on.
#guard firstThree ((flatOne (α := Fraction)).rising 0 (by decide)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree ((flatOne (α := Fraction)).falling 1 (by decide)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (flatOne (α := Fraction)).toBoxHeights.area = [(1, 1), (1, 1), (1, 1)]
