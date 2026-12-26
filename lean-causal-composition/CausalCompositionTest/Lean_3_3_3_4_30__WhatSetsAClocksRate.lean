/-
  Tests of Lean_3_3_3_4_30__WhatSetsAClocksRate: what moves between two cells, a turn by a hand's own square, and a turn for each two strands.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_30__WhatSetsAClocksRate

open WhatSetsAClocksRate CircleOp

-- 3 of its own hand stays and 4 of the other comes over, turned by a quarter turn. Equal hands 1 + 2i: 3 + 6i and 4i·(1 + 2i) = −8 + 4i make −5 + 10i. The square is 125 = (9 + 16) · 5: nothing moved.
#guard exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨0, 4⟩ ⟨1, 2⟩ ⟨1, 2⟩ = ⟨-5, 10⟩
#guard ComplexNumber.squaredNorm (exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨0, 4⟩ ⟨1, 2⟩ ⟨1, 2⟩) = 125
-- Not turned on the way over, equal hands gain: 7 · 7 · 5 = 245.
#guard ComplexNumber.squaredNorm (exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨4, 0⟩ ⟨1, 2⟩ ⟨1, 2⟩) = 245
-- Hands 1 and i, a quarter turn apart to the left: 3 + 4i·i = −1, so 25 has gone down to 1, by 2 · 12 · 1. The other cell: 3i + 4i = 7i, so 25 has gone up to 49, by the same.
#guard ComplexNumber.squaredNorm (exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨0, 4⟩ ⟨1, 0⟩ ⟨0, 1⟩) = 1
#guard ComplexNumber.squaredNorm (exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨0, 4⟩ ⟨0, 1⟩ ⟨1, 0⟩) = 49
-- An empty cell beside a full one: no sine, only the spread, 16 · 1.
#guard ComplexNumber.squaredNorm (exchange (⟨3, 0⟩ : ComplexNumber Int) ⟨0, 4⟩ ⟨0, 0⟩ ⟨1, 0⟩) = 16

-- A quarter turn for each one that stands there. Hand (1, 0) has square 1: one quarter turn, (0, 1). Hand (1, 1) has square 2: a half turn, (−1, −1).
#guard [false, true].map (turnByOwnSquare (fun n => (ComplexNumber.imaginaryUnit : ComplexNumber Int) ^ n.toNat) fun part => if part then 0 else 1) = [0, 1]
#guard [false, true].map (turnByOwnSquare (fun n => (ComplexNumber.imaginaryUnit : ComplexNumber Int) ^ n.toNat) fun _ => 1) = [-1, -1]
-- On pages with a count the same hand (1, 0) is turned by the page's count: not at all with none there, by a quarter turn with one, by a half turn with two.
#guard [0, 1, 2].map (fun n => [false, true].map fun part => turnByCount (fun n : Nat => (ComplexNumber.imaginaryUnit : ComplexNumber Int) ^ n) (fun x => if x.2 then 0 else 1) (n, part)) = [[1, 0], [0, 1], [-1, 0]]

-- Pairs among none, one, two, three and four strands: 0, 0, 1, 3 and 6. With a quarter turn for each pair: 1, 1, i, −i, −1.
#guard [0, 1, 2, 3, 4].map (pairTurn (ComplexNumber.imaginaryUnit : ComplexNumber Int)) = [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]
-- All pages with hand 1. After one tick the gap from two strands to three is 2 quarter turns: −1. After two ticks it is 4, so back to 1. From none to one it never moves.
#guard [1, 2].map (fun ticks => SinePullOnArrows.gap (afterTicks (ComplexNumber.imaginaryUnit : ComplexNumber Int) (fun _ => 1) ticks 2) (afterTicks ComplexNumber.imaginaryUnit (fun _ => 1) ticks 3)) = [⟨-1, 0⟩, ⟨1, 0⟩]
#guard SinePullOnArrows.gap (afterTicks (ComplexNumber.imaginaryUnit : ComplexNumber Int) (fun _ => 1) 5 0) (afterTicks ComplexNumber.imaginaryUnit (fun _ => 1) 5 1) = 1
