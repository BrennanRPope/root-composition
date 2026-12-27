/-
  Tests of Lean_9_2_5_4_49__SwapRisingFalling: a height over a rectangle as a rising part times a falling one, its boxes, and its
  rows and columns. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_49__SwapRisingFalling

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.SwapRisingFalling SmallBrackets
open Moves.Limits.SwapRisingFalling.RisingFallingSurface

/-- x + 2y rising times 20 − x − 3y falling, for x from 0 to 2 and y from 0 to 4. -/
private def tilted : RisingFallingSurface (0 : Fraction) 2 0 4 where
  le_x := by decide
  le_y := by decide
  rising x y _ _ := ofRat (x + 2 * y)
  falling x y _ _ := ofRat (20 - x - 3 * y)
  rising_nonneg x y hx hy := fun _ => (by have := hx.1; have := hy.1; constructive_linarith : 0 ≤ x + 2 * y)
  falling_nonneg x y hx hy := fun _ => (by have := hx.2; have := hy.2; constructive_linarith : 0 ≤ 20 - x - 3 * y)
  rises x y x' y' _ _ _ _ inOrderX inOrderY := fun _ => (by constructive_linarith : x + 2 * y ≤ x' + 2 * y')
  falls x y x' y' _ _ _ _ inOrderX inOrderY := fun _ => (by constructive_linarith : 20 - x' - 3 * y' ≤ 20 - x - 3 * y)

/-- The number 2, given by its bracket, and x + 10y more, for x from 1 to 3 and y from 2 to 6. -/
private def shifted : SurfaceHeights (1 : Fraction) 3 2 6 := fun x y _ _ => add two (ofRat (x + 10 * y))

-- Inside: 1 to 4 and 83/2 more, then 3/2 to 3, and at another place 1 to 4 and 55/2 more. Outside in x or in y: 0.
#guard (loAt2 shifted 0 (3 / 2) 4, hiAt2 shifted 0 (3 / 2) 4, loAt2 shifted 1 (3 / 2) 4, hiAt2 shifted 1 (3 / 2) 4) =
  (85 / 2, 91 / 2, 43, 89 / 2)
#guard (loAt2 shifted 0 (5 / 2) (5 / 2), hiAt2 shifted 0 (5 / 2) (5 / 2)) = (57 / 2, 63 / 2)
#guard [(4, 3), (1 / 2, 3), (2, 7), (2, 3 / 2)].map (fun point =>
  (loAt2 shifted 0 point.1 point.2, hiAt2 shifted 0 point.1 point.2)) = [(0, 0), (0, 0), (0, 0), (0, 0)]

-- At (1, 2): 5 times 13.
#guard ((tilted.height 1 2 (by decide) (by decide)).lo 0, (tilted.height 1 2 (by decide) (by decide)).hi 0) = (65, 65)
-- For x from 1/2 to 3/2 and y from 2 to 3: at least 9/2 times 19/2, and at most 15/2 times 27/2.
#guard (tilted.cellFloor 0 (1 / 2) (3 / 2) 2 3, tilted.cellCeiling 0 (1 / 2) (3 / 2) 2 3) = (171 / 4, 405 / 4)

/-- Two numbers given by their brackets, one times the other, at every place. -/
private def flatProduct (first second : Bracket Fraction) (first_nonneg : ofRat 0 ≤ first) (second_nonneg : ofRat 0 ≤ second) :
    RisingFallingSurface (0 : Fraction) 2 0 4 where
  le_x := by decide
  le_y := by decide
  rising _ _ _ _ := first
  falling _ _ _ _ := second
  rising_nonneg _ _ _ _ := first_nonneg
  falling_nonneg _ _ _ _ := second_nonneg
  rises _ _ _ _ _ _ _ _ _ _ := le_refl _
  falls _ _ _ _ _ _ _ _ _ _ := le_refl _

-- 1/2 starts below 0, and the floor reads it as 0 until its lower end is above 0. The ends are 2·4, 1·3 and then 1/2·2.
#guard [flatProduct half two ofRat_zero_le_half ofRat_zero_le_two,
    flatProduct two half ofRat_zero_le_two ofRat_zero_le_half].all fun surface =>
  [0, 1, 2].map (fun m => (surface.cellFloor m 0 1 0 1, surface.cellCeiling m 0 1 0 1)) = [(0, 8), (0, 3), (1, 1)]
-- When both start below 0, each is read as 0, and not their product as above 0.
#guard [0, 1, 2].map (fun m => ((flatProduct half half ofRat_zero_le_half ofRat_zero_le_half).cellFloor m 0 1 0 1,
  (flatProduct half half ofRat_zero_le_half ofRat_zero_le_half).cellCeiling m 0 1 0 1)) = [(0, 4), (0, 1), (1 / 4, 1 / 4)]

-- Along x = 1/2 at y = 1, and along y = 2 at x = 1/2.
#guard (((tilted.lineAtX (1 / 2) (by decide)).rising 1 (by decide)).lo 0,
  ((tilted.lineAtX (1 / 2) (by decide)).falling 1 (by decide)).lo 0) =
  (5 / 2, 33 / 2)
#guard (((tilted.lineAtY 2 (by decide)).rising (1 / 2) (by decide)).lo 0,
  ((tilted.lineAtY 2 (by decide)).falling (1 / 2) (by decide)).lo 0) =
  (9 / 2, 27 / 2)

-- Rows for x from 1/2 to 1. One box 4 wide: 1/2 times 7, and 9 times 39/2. Two boxes 2 wide: 13/2 and 63/2, and 195/2 and 243/2.
-- The third place reads one box again, a step later.
#guard [0, 1, 2].map (fun m => (tilted.rowAreas.floor m (1 / 2) 1, tilted.rowAreas.ceiling m (1 / 2) 1)) =
  [(14, 702), (76, 438), (14, 702)]
-- Columns for y from 1 to 2. One box 2 wide: 2 times 12, and 6 times 17. Two boxes 1 wide: 26 and 36, and 85 and 96.
#guard [0, 1, 2].map (fun m => (tilted.colAreas.floor m 1 2, tilted.colAreas.ceiling m 1 2)) = [(48, 204), (62, 181), (48, 204)]
-- The row at x = 1 with one box: 1 times 7 and 9 times 19, 4 wide. The column at y = 1: 2 times 15 and 4 times 17, 2 wide.
#guard ((tilted.rowAreas.height 1 (by decide)).lo 0, (tilted.rowAreas.height 1 (by decide)).hi 0) = (28, 684)
#guard ((tilted.colAreas.height 1 (by decide)).lo 0, (tilted.colAreas.height 1 (by decide)).hi 0) = (60, 136)
