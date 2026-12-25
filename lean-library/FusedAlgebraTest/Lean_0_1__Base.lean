/-
  Tests of Lean_0_1__Base: the operation on a dial, chains and their aggregates, powers and the way back.
  Each value was worked out by hand from a ∘ₖ b = a + b + k·a·b. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp Moves

/-! ## The operation, dial by dial -/

-- 3 and 4 on five dials: 3 + 4 = 7, and then k times 12 on top.
#guard circK (0 : Int) 3 4 = 7
#guard circK (1 : Int) 3 4 = 19
#guard circK (2 : Int) 3 4 = 31
#guard circK (-1 : Int) 3 4 = -5
#guard circK (1 / 2 : Fraction) 3 4 = 13

-- With no dial named, the dial is 1.
#guard circ (3 : Int) 4 = 19

-- 0 changes nothing, from either side.
#guard circK (2 : Int) 5 0 = 5
#guard circK (2 : Int) 0 5 = 5

-- The wall on dial 2 is −1/2, where 1 + 2·a is 0: whatever meets it, the answer is the wall.
#guard circK (2 : Fraction) (-1 / 2) 7 = -1 / 2
#guard circK (2 : Fraction) 7 (-1 / 2) = -1 / 2

/-! ## Chains -/

-- 2, 3, 5 on dial 2: 2 ∘ 3 = 17 and 17 ∘ 5 = 192. On dial 0 the aggregate is the sum, 10.
#guard (chain (2 : Int) [2, 3, 5]).aggregate = 192
#guard (chain (0 : Int) [2, 3, 5]).aggregate = 10

-- A negative dial, on fractions: chances of 1/2 and 1/2 leave 3/4 for "at least one".
#guard (chain (-1 : Fraction) [1 / 2, 1 / 2]).aggregate = 3 / 4

-- The edges: no links give 0, and one link gives itself.
#guard (chain (2 : Int) []).aggregate = 0
#guard (chain (2 : Int) [7]).aggregate = 7

-- One link at the wall takes the whole chain to the wall.
#guard (chain (1 : Int) [4, -1, 6]).aggregate = -1

-- The links are composed first to last. Joining letters shows it, since their order matters.
#guard (Chain.mk (· ++ ·) "" ["a", "b", "c"]).aggregate = "abc"

/-! ## Powers, and the way back -/

-- Three 2s on dial 2: 2 ∘ 2 = 12 and 12 ∘ 2 = 62. No 2s at all give 0.
#guard wpow (2 : Int) 2 3 = 62
#guard wpow (2 : Int) 2 0 = 0

-- On dial 1 the way back from 1 is −1/2, and 19 with 4 taken out is 3, since 3 ∘ 4 = 19.
#guard circInv (1 : Fraction) = -1 / 2
#guard msub (19 : Fraction) 4 = 3
