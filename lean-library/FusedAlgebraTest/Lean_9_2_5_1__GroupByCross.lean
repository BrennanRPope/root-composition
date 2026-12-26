/-
  Tests of Lean_9_2_5_1__GroupByCross: an aggregate sorted into layers by size, and the cross product of two arrows. How tests
  work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross

open Moves.Borrowed SlopeIntercept

/-! ## Layers -/

-- 2, 3 and 5: one empty product, 2 + 3 + 5 = 10 singles, 6 + 15 + 10 = 31 in pairs, 30 all together, and none of four.
#guard esymm [(2 : Int), 3, 5] 0 = 1
#guard esymm [(2 : Int), 3, 5] 1 = 10
#guard esymm [(2 : Int), 3, 5] 2 = 31
#guard esymm [(2 : Int), 3, 5] 3 = 30
#guard esymm [(2 : Int), 3, 5] 4 = 0
#guard esymm ([] : List Int) 0 = 1
#guard esymm ([] : List Int) 1 = 0

-- The same on dial 2, added up a layer at a time: 10, then 10 + 2·31 = 72, then 72 + 4·30 = 192, and nothing after that.
#guard layers (2 : Int) [2, 3, 5] 0 = 0
#guard layers (2 : Int) [2, 3, 5] 1 = 10
#guard layers (2 : Int) [2, 3, 5] 2 = 72
#guard layers (2 : Int) [2, 3, 5] 3 = 192
#guard layers (2 : Int) [2, 3, 5] 4 = 192
-- On dial 3 two layers give 10 + 3·31 = 103, and on dial −1 all three give 10 − 31 + 30 = 9.
#guard layers (3 : Int) [2, 3, 5] 2 = 103
#guard layers (-1 : Int) [2, 3, 5] 3 = 9

-- Counted from the empty product: 1, then 1 + 2·10 = 21, then 21 + 4·31 = 145, then 145 + 8·30 = 385.
#guard layers0 (2 : Int) [2, 3, 5] 0 = 0
#guard layers0 (2 : Int) [2, 3, 5] 1 = 1
#guard layers0 (2 : Int) [2, 3, 5] 2 = 21
#guard layers0 (2 : Int) [2, 3, 5] 3 = 145
#guard layers0 (2 : Int) [2, 3, 5] 4 = 385
-- On dial 3: 1 + 3·10 + 9·31 = 310.
#guard layers0 (3 : Int) [2, 3, 5] 3 = 310

/-! ## Arrows -/

-- y = 2x + 5 is 1 in slope and 5 in height away from y = x, which is no distance from itself.
#guard arrow (⟨2, 5⟩ : Aff Int) = (1, 5)
#guard arrow (Aff.id : Aff Int) = (0, 0)

-- 1·4 − 3·2 = −2. The other way round the sign turns, and two arrows that point the same way give 0.
#guard cross ((1 : Int), 2) (3, 4) = -2
#guard cross ((3 : Int), 4) (1, 2) = 2
#guard cross ((1 : Int), 2) (3, 6) = 0
