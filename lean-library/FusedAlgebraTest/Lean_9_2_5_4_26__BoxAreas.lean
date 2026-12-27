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
-- The valley is 0 there too, and −1 is no floor.
example : ¬ IsFloorOn valley 0 3 (-1) := fun h => absurd (h 1 (by decide) (by decide) (by decide) 0) (by decide)
-- A box may be one point, and that point is looked at.
example : ¬ IsFloorOn ramp 2 2 (5 / 2) := fun h => absurd (h 2 (by decide) (by decide) (by decide) 0) (by decide)
example : ¬ IsCeilingOn ramp 3 3 (5 / 2) := fun h => absurd (h 3 (by decide) (by decide) (by decide) 0) (by decide)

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
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 1, 7, 5)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 5, 7, 8)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(3, 2, 7, 5)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 5, 8)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 11, 15)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 17)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
-- The same is asked of the second piece, which starts where the first one ends, at 6: a box from before 2, a box that starts after its
-- piece, a piece that goes back, a box past 10, a box that ends before its piece, and a height one more than 3·6 + 10.
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 1, 10, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 7, 10, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (5, 3, 10, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 6, 12, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 6, 9, 0)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide
example : ¬ Pieces 2 10 UpToThreeLeftPlusRight 4 [(6, 3, 7, 16), (10, 6, 10, 29)] := by simp only [Pieces, UpToThreeLeftPlusRight]; decide

/-! ## Grids -/

/-- Ten times the left end of a box plus its right end. -/
private def tenLeftPlusRight (x y : Fraction) : Fraction := 10 * x + y

-- From 2 to 4 in two boxes. Each piece fills its box.
#guard gridPieces 2 4 1 tenLeftPlusRight 0 2 = [(3, 2, 3, 23), (4, 3, 4, 34)]
#guard gridPieces 2 4 1 tenLeftPlusRight 1 1 = [(4, 3, 4, 34)]
-- In four boxes, the last three.
#guard gridPieces 2 4 2 tenLeftPlusRight 1 3 = [(3, 5 / 2, 3, 28), (7 / 2, 3, 7 / 2, 67 / 2), (4, 7 / 2, 4, 39)]
#guard gridPieces 2 4 1 tenLeftPlusRight 0 0 = []
-- 24·2, then 23 + 34, then half of 45/2 + 28 + 67/2 + 39.
#guard [0, 1, 2].map (gridSum 2 4 tenLeftPlusRight) = [48, 57, 123 / 2]

/-! ## A rising number times a falling one

At t the rising part is t and the falling part 4 − t, each within 2 at first, then within 1, and then exact. -/

/-- The height t·(4 − t) on [1, 3]. -/
private def closingBump : RisingFalling (1 : Fraction) 3 where
  le := by decide
  rising t _ := closingEvenly t
  falling t _ := closingEvenly (4 - t)
  rising_nonneg t inside := fun
    | 0 => (by have := inside.1; constructive_linarith : 0 ≤ t + 2)
    | 1 => (by have := inside.1; constructive_linarith : 0 ≤ t + 1)
    | _ + 2 => (by have := inside.1; constructive_linarith : 0 ≤ t)
  falling_nonneg t inside := fun
    | 0 => (by have := inside.2; constructive_linarith : 0 ≤ 4 - t + 2)
    | 1 => (by have := inside.2; constructive_linarith : 0 ≤ 4 - t + 1)
    | _ + 2 => (by have := inside.2; constructive_linarith : 0 ≤ 4 - t)
  rises x y _ _ inOrder := fun
    | 0 => (by constructive_linarith : x - 2 ≤ y + 2)
    | 1 => (by constructive_linarith : x - 1 ≤ y + 1)
    | _ + 2 => inOrder
  falls x y _ _ inOrder := fun
    | 0 => (by constructive_linarith : 4 - y - 2 ≤ 4 - x + 2)
    | 1 => (by constructive_linarith : 4 - y - 1 ≤ 4 - x + 1)
    | _ + 2 => (by constructive_linarith : 4 - y ≤ 4 - x)

-- The falling part, 4 − t, at step 0, 1 and 2 at t = 2 and at t = 3, and 0 at points outside [1, 3]. The ends 1 and 3 are inside.
#guard [0, 1, 2].map (fun m => (loAt closingBump.falling m 2, hiAt closingBump.falling m 2)) = [(0, 4), (1, 3), (2, 2)]
#guard [0, 1, 2].map (fun m => (loAt closingBump.falling m 3, hiAt closingBump.falling m 3)) = [(-1, 3), (0, 2), (1, 1)]
#guard [0, 1, 3, 5].map (loAt closingBump.falling 2) = [0, 3, 1, 0]
#guard [0, 1, 3, 5].map (hiAt closingBump.falling 2) = [0, 3, 1, 0]

-- At t = 1 the two parts lie from −1 to 3 and 1 to 5, then 0 to 2 and 2 to 4, and are then 1 and 3. Numbers are multiplied by sliding
-- both to start at 0: 0 to 4 twice makes 0 to 16, less 1 to 5, plus −1 to 3, plus 1. Then 1 to 9, less 2 to 4, plus 0 to 2, plus 1.
#guard firstThree (closingBump.height 1 (by decide)) = [(-5, 19), (-2, 10), (3, 3)]
-- At t = 2 both parts start at 0, so nothing slides: 0·0 to 4·4, then 1·1 to 3·3, and 2·2.
#guard firstThree (closingBump.height 2 (by decide)) = [(0, 16), (1, 9), (4, 4)]

-- On the box from 1 to 2, the lower ends of the rising part at 1 and of the falling part at 2: −1, taken as 0, times 0, then 0·1 and
-- 1·2. The other way round the box would end with 2·3.
#guard [0, 1, 2].map (fun m => closingBump.floor m 1 2) = [0, 0, 2]
#guard [0, 1, 2].map (fun m => closingBump.floor m 2 3) = [0, 0, 2]
-- The box that is only the point 3: 1 times −1, which is taken as 0, then 2·0 and 3·1.
#guard [0, 1, 2].map (fun m => closingBump.floor m 3 3) = [0, 0, 3]
-- The upper ends of the rising part at the right and of the falling part at the left: 5·5, 4·4 and 3·3, and from 2 on 5·4, 4·3 and
-- 3·2.
#guard [0, 1, 2].map (fun m => closingBump.ceiling m 1 3) = [25, 16, 9]
#guard [0, 1, 2].map (fun m => closingBump.ceiling m 2 3) = [20, 12, 6]

/-! ## The area

The walk through grids and precisions goes (0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), and on to (2, 1) and (1, 2) at steps 7 and 8.
The first number says how often the boxes halve.

Upper cuts, each box's rising part at the right times its falling part at the left. One box 2 wide: 25·2, 16·2 and 9·2 at steps 0, 2
and 5. Two boxes 1 wide: 4·5 + 5·4, 3·4 + 4·3 and 2·3 + 3·2 at steps 1, 4 and 8. Four boxes 1/2 wide: half of 7/2·5 + 4·9/2 +
9/2·4 + 5·7/2 at step 3, and half of 5/2·4 + 3·7/2 + 7/2·3 + 4·5/2 at step 7.

Lower cuts, the rising part at the left times the falling part at the right. In every box one of the two is 0 or less, up to these: 1·1·2 at
step 5, half of 1/2·1 + 1·1/2 at step 7, and 1·2 + 2·1 at step 8. -/

#guard [0, 1, 2, 3, 4, 5, 7, 8].map closingBump.toBoxHeights.cutLo = [0, 0, 0, 0, 0, 2, 1 / 2, 4]
#guard [0, 1, 2, 3, 4, 5, 7, 8].map closingBump.toBoxHeights.cutHi = [50, 40, 32, 71 / 2, 24, 18, 41 / 2, 12]
-- The area keeps the best cut so far, so 71/2 doesn't undo 32. It is 22/3, which stays inside.
#guard [0, 1, 2, 3, 4, 5, 7, 8].map closingBump.toBoxHeights.area.lo = [0, 0, 0, 0, 0, 2, 2, 4]
#guard [0, 1, 2, 3, 4, 5, 7, 8].map closingBump.toBoxHeights.area.hi = [50, 40, 32, 32, 24, 18, 18, 12]
#guard firstThree (closingBump.toBoxHeights.height 1 (by decide)) = [(-5, 19), (-2, 10), (3, 3)]

-- The height 1 on [0, 1]: a flat 1 times a flat 1, with area 1 from the first step on.
#guard firstThree ((flatOne (α := Fraction)).rising 0 (by decide)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree ((flatOne (α := Fraction)).falling 1 (by decide)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (flatOne (α := Fraction)).toBoxHeights.area = [(1, 1), (1, 1), (1, 1)]
