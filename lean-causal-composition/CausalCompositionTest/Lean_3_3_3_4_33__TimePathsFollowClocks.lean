/-
  Tests of Lean_3_3_3_4_33__TimePathsFollowClocks: records of a few paths in two cells, one tick of them, a dial of marks, a clock that ticks, and the limit.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_33__TimePathsFollowClocks

open TimePathsFollowClocks CircleOp

/-- The four pages of two paths: both in the first cell, only the first path there, only the second there, none there. -/
def pagesOfTwo : List (Page 2) := [(false, false, ()), (false, true, ()), (true, false, ()), (true, true, ())]

-- How uneven: 2 and none, 1 and 1, 1 and 1, none and 2.
#guard pagesOfTwo.map unevenness = [2, 0, 0, -2]
#guard pagesOfTwo.map (timePathsThrough false) = [2, 1, 1, 0] ∧ pagesOfTwo.map (timePathsThrough true) = [0, 1, 1, 2]
-- Two paths with hand i from the first cell to the second: 1, i, i, i·i. The squares add up to 4.
#guard pagesOfTwo.map (evenRecord (⟨0, 1⟩ : ComplexNumber Rat)) = [1, ⟨0, 1⟩, ⟨0, 1⟩, -1]
#guard squareOf (evenRecord (⟨0, 1⟩ : ComplexNumber Rat) : Record Rat 2) = 4
-- Looked at from the page with both in the first cell, two pages have one path less there: 2i + 2i. From a page with one there: 2 · (−1). With none there: 0. The clock's hand times 2 is 2i, so the misses are 2i, 0, 0 and 2i, and their squares add up to 8, which is 2 · 4.
#guard pagesOfTwo.map (handInto false (evenRecord (⟨0, 1⟩ : ComplexNumber Rat))) = [⟨0, 4⟩, -2, -2, 0]
#guard squareOf (fun page => handInto false (evenRecord (⟨0, 1⟩ : ComplexNumber Rat) : Record Rat 2) page - ⟨2, 0⟩ * ⟨0, 1⟩ * evenRecord ⟨0, 1⟩ page) = 8
-- Into the second cell it is mirrored: from the page with none in the first, 2i + 2i.
#guard pagesOfTwo.map (handInto true (evenRecord (⟨0, 1⟩ : ComplexNumber Rat))) = [0, 2, 2, ⟨0, 4⟩]
-- The average hand, times the square: 1 · 4i + 2 · (−i)(−2) + 0 = 8i, which is 4 · 2 · i. An even crowd has all of the clock's hand.
#guard averageHand (evenRecord (⟨0, 1⟩ : ComplexNumber Rat) : Record Rat 2) = ⟨0, 8⟩
-- Weighed by how uneven: 2, 0, 0, 2.
#guard pagesOfTwo.map (weighUnevenness (evenRecord (⟨0, 1⟩ : ComplexNumber Rat))) = [2, 0, 0, 2]

-- One path, three fifths stay and four fifths come over at a right angle. Hands 1 and i: 3/5 + (4/5)i·i = −1/5 and (3/5)i + (4/5)i = (7/5)i. The squares were 1 + 1 and are 1/25 + 49/25.
#guard [(false, ()), (true, ())].map (everyoneExchanges (3 / 5) (4 / 5) (evenRecord (⟨0, 1⟩ : ComplexNumber Rat)) : Page 1 → _) = [⟨-1 / 5, 0⟩, ⟨0, 7 / 5⟩]
-- Two paths do so each on its own: the products (1/25, −(7/25)i, −(7/25)i, −49/25).
#guard pagesOfTwo.map (everyoneExchanges (3 / 5) (4 / 5) (evenRecord (⟨0, 1⟩ : ComplexNumber Rat))) = [⟨1 / 25, 0⟩, ⟨0, -7 / 25⟩, ⟨0, -7 / 25⟩, ⟨-49 / 25, 0⟩]
-- Then two in one cell turn the page by a quarter turn, and two apart don't.
#guard pagesOfTwo.map (crowdTick (3 / 5) (4 / 5) ⟨0, 1⟩ (evenRecord (⟨0, 1⟩ : ComplexNumber Rat))) = [⟨0, 1 / 25⟩, ⟨0, -7 / 25⟩, ⟨0, -7 / 25⟩, ⟨0, -49 / 25⟩]
-- No tick leaves the record alone, and one tick after another holds the square: 4.
#guard pagesOfTwo.map (crowdAfter (3 / 5) (4 / 5) ⟨0, 1⟩ (evenRecord (⟨0, 1⟩ : ComplexNumber Rat)) 0) = [1, ⟨0, 1⟩, ⟨0, 1⟩, -1]
#guard squareOf (crowdAfter (3 / 5) (4 / 5) ⟨0, 1⟩ (evenRecord (⟨0, 1⟩ : ComplexNumber Rat) : Record Rat 2) 3) = 4

/-- A dial whose one mark is the turn of the triangle 3, 4, 5. It moves a hand by (−2/5, 4/5), whose square is 4/5, so by at most 1. -/
def marksOfTriangle : Marks Rat := marksOfTurn ⟨3 / 5, 4 / 5⟩ (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)

-- No mark, one, two and one back. Twice: 9/25 − 16/25 and 2 · 12/25.
#guard [0, 1, 2, -1].map marksOfTriangle.turn = [1, ⟨3 / 5, 4 / 5⟩, ⟨-7 / 25, 24 / 25⟩, ⟨3 / 5, -4 / 5⟩]
-- A clock with hand i and pace 0, pulled by 1. Its sine is 1, so it takes up one mark, exactly: slip 0. The hand goes on by one mark: i · (3/5 + (4/5)i).
#guard (Clock.mk (⟨0, 1⟩ : ComplexNumber Rat) 0).handInto false = ⟨0, 1⟩ ∧ (Clock.mk (⟨0, 1⟩ : ComplexNumber Rat) 0).handInto true = ⟨0, -1⟩
#guard (⟨-4 / 5, 3 / 5⟩ : ComplexNumber Rat) = ⟨0, 1⟩ * marksOfTriangle.turn 1

-- The limit with small numbers. The start: 1 · 1 + 2 · 2 = 5, twice doubled, 20. A tick adds 1 · (2 · 2 + 2 · 3 + 2) + 2 · 2 · (2 · 3 + 1) = 12 + 28 = 40. Put together with itself on dial 1: 0, 1, 3 times. So 5, 10 + 40 and 20 + 120.
#guard [0, 1, 2].map (limitOnMiss (1 : Rat) 1 1 1 1 1 2 3 2) = [5, 50, 140]
-- With no growth it only adds: the start stays 2 · 2 = 4 and a tick adds 0 + 2 · 7 = 14.
#guard [0, 1, 2].map (limitOnMiss (1 : Rat) 1 1 1 0 1 2 3 2) = [4, 18, 32]
