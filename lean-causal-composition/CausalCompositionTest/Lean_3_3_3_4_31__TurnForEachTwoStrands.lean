/-
  Tests of Lean_3_3_3_4_31__TurnForEachTwoStrands: rates and turns for two of a few rules, pairs among strands, and items of a record.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_31__TurnForEachTwoStrands

open TurnForEachTwoStrands WhatSetsAClocksRate CircleOp

-- Marks 0, 3, 6, 9: each strand adds 3, and two get nothing together.
#guard [0, 1, 2].map (rateAt fun n => (3 * n : Int)) = [3, 3, 3]
#guard [0, 1, 2].map (turnForTwo fun n => (3 * n : Int)) = [0, 0, 0]
-- Marks n · n: 0, 1, 4, 9, 16. Rates 1, 3, 5, 7, and 2 for each two.
#guard [0, 1, 2, 3].map (rateAt fun n => (n * n : Int)) = [1, 3, 5, 7]
#guard [0, 1, 2].map (turnForTwo fun n => (n * n : Int)) = [2, 2, 2]
-- Lifted by 5 and tilted by −4 for each strand, the same turns for two: marks 5, 2, 1, 2, 5.
#guard [0, 1, 2, 3, 4].map (fun n : Nat => (n * n : Int) + (5 + n * -4)) = [5, 2, 1, 2, 5]
#guard [0, 1, 2].map (turnForTwo fun n => (n * n : Int) + (5 + n * -4)) = [2, 2, 2]

-- Pairs among none to five strands. Four and three put together: 21 = 6 + 3 + 4 · 3.
#guard [0, 1, 2, 3, 4, 5].map pairsAmong = [0, 0, 1, 3, 6, 10]
#guard pairsAmong (4 + 3) = pairsAmong 4 + pairsAmong 3 + 4 * 3
-- A quarter turn for each of the 3 pairs among three strands: −i.
#guard pairTurn (ComplexNumber.imaginaryUnit : ComplexNumber Int) 3 = ⟨0, -1⟩ ∧ (ComplexNumber.imaginaryUnit : ComplexNumber Int) ^ pairsAmong 3 = ⟨0, -1⟩

-- Items of the record on dial 1: 0, 1, 3, 7, 15, and turns for two 1, 2, 4. On dial 2: 0, 1, 4, 13, 40, and 2, 6, 18. On dial 0 nothing.
#guard [0, 1, 2, 3, 4].map (OwnZeroTick.dialMultiple 1 1) = [0, 1, 3, 7, 15]
#guard [0, 1, 2].map (turnForTwo fun n => OwnZeroTick.dialMultiple 1 1 n * 1) = [1, 2, 4]
#guard [0, 1, 2].map (turnForTwo fun n => OwnZeroTick.dialMultiple 2 1 n * 1) = [2, 6, 18]
#guard [0, 1, 2].map (turnForTwo fun n => OwnZeroTick.dialMultiple 0 1 n * 7) = [0, 0, 0]
