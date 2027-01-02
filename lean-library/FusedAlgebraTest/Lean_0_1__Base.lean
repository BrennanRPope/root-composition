/-
  Tests of Lean_0_1__Base: the operation on a dial, chains and their aggregates, powers and the way back.
  Each value was worked out by hand from a ∘ₖ b = a + b + k·a·b. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp Moves

/-! ## The operation with any cross term -/

-- The cross term is whatever you give it. For 3 and 4: with 3·2·4 it is 7 + 24, which is dial 2; with nothing it is 7; with the
-- smaller of the two it is 7 + 3. Nothing is asked of it.
#guard composeWithCrossTerm (fun a b : Nat => a * 2 * b) 3 4 = 31
#guard composeWithCrossTerm (fun _ _ : Nat => 0) 3 4 = 7
#guard composeWithCrossTerm (fun a b : Nat => min a b) 3 4 = 10
-- Order counts when the cross term sees it: 3 + 4 + 3·10 and 4 + 3 + 4·10.
#guard composeWithCrossTerm (fun a _ : Nat => a * 10) 3 4 = 37
#guard composeWithCrossTerm (fun a _ : Nat => a * 10) 4 3 = 47

-- Why `composeWithCrossTerm_assoc` asks the cross term to distribute. Taking the smaller groups, but doesn't distribute, and then
-- brackets show: 1, 2, 3 come to 4 and then 10 one way, and to 7 and then 9 the other.
#guard composeWithCrossTerm (fun a b : Nat => min a b) (composeWithCrossTerm (fun a b => min a b) 1 2) 3 = 10
#guard composeWithCrossTerm (fun a b : Nat => min a b) 1 (composeWithCrossTerm (fun a b => min a b) 2 3) = 9
-- And its two hypotheses can be met: 2, 3, 5 with the cross term a·2·b are 2, 3, 5 on dial 2.
example : composeWithCrossTerm (fun a b : Nat => a * 2 * b) (composeWithCrossTerm (fun a b => a * 2 * b) 2 3) 5
    = composeWithCrossTerm (fun a b => a * 2 * b) 2 (composeWithCrossTerm (fun a b => a * 2 * b) 3 5) :=
  composeWithCrossTerm_assoc (distributesOverAddition_mul_mul 2) (by decide)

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

-- What `slope_of_circK_equal_product_of_slopes` says. On dial 2 the slopes of 3 and 4 are 7 and 9, and the slope of 31 is 63.
#guard 1 + 2 * circK (2 : Int) 3 4 = 7 * 9

-- What `circK_assoc` says, on 2, 3, 5: 2 ∘ 3 = 17 and 17 ∘ 5 = 192, or 3 ∘ 5 = 38 and 2 ∘ 38 = 192.
#guard circK (2 : Int) (circK 2 2 3) 5 = 192
#guard circK (2 : Int) 2 (circK 2 3 5) = 192

-- What `circK_rescale` says: measure in units three times smaller and dial 6 becomes dial 2, since 2·3 = 6.
-- 1 ∘ 2 on dial 6 is 15, and 3 ∘ 6 on dial 2 is 45. The last line shows that numbers can meet its hypothesis.
#guard circK (6 : Int) 1 2 = 15
#guard circK (2 : Int) 3 6 = 45
example : (3 : Int) * circK 6 1 2 = circK 2 (3 * 1) (3 * 2) := circK_rescale 6 2 3 1 2 (by decide)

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

-- What `slope_of_circK_aggregate_equal_product_of_slopes` says: 5·7·11 = 385, and 1 + 2·192 = 385.
#guard 1 + 2 * (chain (2 : Int) [2, 3, 5]).aggregate = 5 * 7 * 11

/-! ## Lists worked out the older ways, and all the sub-lists -/

-- 2, 3, 5 on dial 1: 2 ∘ 3 = 11 and 11 ∘ 5 = 71. Their sum is 10 and their product 30.
#guard foldCirc [(2 : Int), 3, 5] = 71
#guard sumL [(2 : Int), 3, 5] = 10
#guard prodL [(2 : Int), 3, 5] = 30

-- The edges: with nothing in the list, adding and composing start from 0, multiplying from 1.
#guard foldCirc ([] : List Int) = 0
#guard sumL ([] : List Int) = 0
#guard prodL ([] : List Int) = 1

-- One thing alone is its own aggregate, sum and product, and one link at the wall, −1 on dial 1, takes the rest there too.
#guard foldCirc [(7 : Int)] = 7
#guard sumL [(7 : Int)] = 7
#guard prodL [(7 : Int)] = 7
#guard foldCirc [(4 : Int), -1, 6] = -1

-- One thing has two sub-lists, itself and the empty list.
-- Two things have four sub-lists, the corners of a square; three have eight; none have one, the empty list.
#guard groups [1] = [[], [1]]
#guard groups [1, 2] = [[], [2], [1], [1, 2]]
#guard (groups [1, 2, 3]).length = 8
#guard groups ([] : List Nat) = [[]]

/-! ## Powers, and the way back -/

-- Plain powers: 3·3·3·3 = 81 (and not 4·4·4 = 64). No factors at all give 1.
#guard pw (3 : Int) 4 = 81
#guard pw (3 : Int) 0 = 1

-- Three 2s on dial 1: 2 ∘ 2 = 8 and 8 ∘ 2 = 26. No 2s at all give 0.
#guard mpow (2 : Int) 3 = 26
#guard mpow (2 : Int) 0 = 0

-- Three 2s on dial 2: 2 ∘ 2 = 12 and 12 ∘ 2 = 62. No 2s at all give 0.
#guard wpow (2 : Int) 2 3 = 62
#guard wpow (2 : Int) 2 0 = 0
-- The edges: one copy is itself; dial 0 only adds, 2 + 2 + 2 = 6; on dial −1 three chances of 1/2 make 7/8; and copies of the
-- wall stay at the wall.
#guard wpow (2 : Int) 7 1 = 7
#guard wpow (0 : Int) 2 3 = 6
#guard wpow (-1 : Fraction) (1 / 2) 3 = 7 / 8
#guard wpow (1 : Int) (-1) 5 = -1
#guard mpow (-1 : Int) 5 = -1

-- On dial 1 the way back from 1 is −1/2, and 19 with 4 taken out is 3, since 3 ∘ 4 = 19.
#guard circInv (1 : Fraction) = -1 / 2
#guard msub (19 : Fraction) 4 = 3
-- The edges: 0 is its own way back, taking out 0 changes nothing, and taking 4 out of 0 leaves the way back from 4.
#guard circInv (0 : Fraction) = 0
#guard msub (19 : Fraction) 0 = 19
#guard msub (0 : Fraction) 4 = -4 / 5
-- At the wall, −1, there is no way back. Both divide by 1 + (−1) = 0 there, and a fraction divided by 0 is 0 by convention.
#guard circInv (-1 : Fraction) = 0
#guard msub (19 : Fraction) (-1) = 0

/-! ## The undo, with the operation left open -/

-- Two steps of a list, where order matters. Dropping the first entry of [3, 4] and then putting 3 in front gives the list back, and so the other way
-- round. Dropping it from [5, 4] and putting 3 in front doesn't: "put 3 in front" undoes "drop the first" from one side only, so it is no undo.
#guard (3 :: [3, 4].drop 1) = [3, 4] ∧ (3 :: [3, 4]).drop 1 = [3, 4]
#guard (3 :: [5, 4]).drop 1 = [5, 4] ∧ (3 :: [5, 4].drop 1) = [3, 4]

-- On plain adding, where one side is enough, the undo of 5 is −5. Off 12 it leaves 7, and put back on it gives 12 again.
private def five : InvertibleUnder (fun a b : Int => a + b) 0 5 := .ofUndoesBehind (op := fun a b : Int => a + b) (-5) rfl
#guard five.inverse = -5
#guard (12 + five.inverse, 12 + five.inverse + 5) = (7, 12)
#guard five.symm.inverse = 5

-- Every link undone, last first. One link is its own first and last, and no links stay none.
#guard undoEveryLink (fun n : Int => -n) [1, 2, 3] = [-3, -2, -1]
#guard undoEveryLink (fun n : Int => -n) [1] = [-1]
#guard undoEveryLink (fun n : Int => -n) [] = []
-- The undo may be another kind of thing than the link: here the word for a turn back.
#guard undoEveryLink (fun left : Bool => if left then "right" else "left") [true, true, false] = ["left", "right", "right"]

-- A chain's undo: 1, 2 and 3 added up are 6, taken back by −6. No links give 0, which undoes itself.
#guard (InvertibleUnder.ofLinks (op := fun a b : Int => a + b) (e := 0) (fun n : Int => n) (fun n => -n) [1, 2, 3] (by decide)).inverse = -6
#guard (InvertibleUnder.ofLinks (op := fun a b : Int => a + b) (e := 0) (fun n : Int => n) (fun n => -n) [] (by decide)).inverse = 0

-- When everything can be undone from behind, the undo works from the front too, also where order matters. The turns and flips of a triangle: the
-- number n is n % 3 turns and then n / 3 flips, and a flip sends the turns after it the other way. The turns 1 and 2 undo each other, and
-- everything with a flip undoes itself.
private def turnOrFlip (a b : Fin 6) : Fin 6 :=
  ⟨((a + (if a.val / 3 = 0 then b else 3 - b % 3 : Nat)) % 3 + 3 * ((a / 3 + b / 3) % 2)) % 6, Nat.mod_lt _ (by decide)⟩
private def turnedBack (a : Fin 6) : Fin 6 := if a = 1 then 2 else if a = 2 then 1 else a
private instance : Std.Associative turnOrFlip := ⟨by decide⟩
private instance : Std.LawfulIdentity turnOrFlip 0 where
  left_id := by decide
  right_id := by decide
#guard (turnOrFlip 1 3, turnOrFlip 3 1) = (4, 5)
#guard (InvertibleUnder.ofUndoForAll (op := turnOrFlip) (e := 0) turnedBack (by decide) 1).inverse = 2
#guard (InvertibleUnder.ofUndoForAll (op := turnOrFlip) (e := 0) turnedBack (by decide) 4).inverse = 4
#guard (List.finRange 6).all fun a => turnOrFlip (turnedBack a) a = 0
