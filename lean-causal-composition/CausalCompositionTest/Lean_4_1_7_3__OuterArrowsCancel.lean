/-
  Tests of Lean_4_1_7_3__OuterArrowsCancel: where a path turns, the sum over every turn, and the paths of three ways.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_3__OuterArrowsCancel

open OuterArrowsCancel BentPaths TicksAlongAPath Moves

-- Ten at home, four out and four back: the turn is at (5, 3). (100 - 64)·(100 - 0)/400 = 9.
#guard squareToTheSide 10 4 4 = 9
-- Twelve at home, four out and five back, either way round: 63·143/576 = 1001/64. On the line and past it: nought and less.
#guard squareToTheSide 12 4 5 = 1001 / 64 ∧ squareToTheSide 12 5 4 = 1001 / 64 ∧ squareToTheSide 12 5 7 = 0 ∧ squareToTheSide 12 6 7 < 0

-- Five at home: one way to have two ticks, two to have three, three to have four. Six ways, with 2 + 6 + 12 = 20 ticks in all.
#guard overTurns 5 (fun _ => (1 : Fraction)) = 6 ∧ overTurns 5 (fun ticks => (ticks : Fraction)) = 20
-- Three at home: one out and one back is the only way. Two or fewer at home: no way at all.
#guard overTurns 3 (fun ticks => (ticks : Fraction)) = 2 ∧ overTurns 2 (fun _ => (1 : Fraction)) = 0 ∧ overTurns 0 (fun _ => (1 : Fraction)) = 0
-- One tick is a quarter turn, with four at home: i² + 2·i³ = -1 - 2i.
#guard (overTurns 4 fun ticks => (⟨0, 1⟩ : CircleOp.ComplexNumber Fraction) ^ ticks) = ⟨-1, -2⟩

-- Each leg can go three ways. Each of them is a whole tick.
#guard (pathsOfThreeWays 0).length = 1 ∧ (pathsOfThreeWays 3).length = 27 ∧ threeWays.all fun leg => decide (WholeTicks 1 leg.step leg.ticks)
-- To come home after five ticks: stay all along, or go twice to each side, which takes four times 5/4, in 4 choose 2 orders. After four, only by staying.
#guard (pathsHome 5).length = 7 ∧ (pathsHome 4).length = 1 ∧ (pathsHome 0).length = 1
