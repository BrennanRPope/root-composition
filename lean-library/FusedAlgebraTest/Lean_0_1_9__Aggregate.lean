/-
  Tests of Lean_0_1_9__Aggregate: aggregates on two dials, trees and what is left when a branch comes out, words whose steps
  cancel, loops, and polynomials that read the same both ways. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_9__Aggregate
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp QuadraticPair CompositionHole Moves

/-! ## Pairs on two dials: re + im·ε, where ε·ε = k·ε − d -/

/-- A pair as (re, im), so that two can be compared. -/
private def bothParts {R : Type} (x : QuadraticPair R) : R × R := (x.re, x.im)

-- (3 + 2ε)(4 + 5ε) = 12 + 23ε + 10ε². What ε² is decides the rest: 2ε − 3, then −1, 1, 0 and ε.
#guard bothParts (mulOnDials (2 : Int) 3 ⟨3, 2⟩ ⟨4, 5⟩) = (-18, 43)
#guard bothParts (mulOnDials (0 : Int) 1 ⟨3, 2⟩ ⟨4, 5⟩) = (2, 23)
#guard bothParts (mulOnDials (0 : Int) (-1) ⟨3, 2⟩ ⟨4, 5⟩) = (22, 23)
#guard bothParts (mulOnDials (0 : Int) 0 ⟨3, 2⟩ ⟨4, 5⟩) = (12, 23)
#guard bothParts (mulOnDials (1 : Int) 0 ⟨3, 2⟩ ⟨4, 5⟩) = (12, 33)
-- The pair that changes nothing, and a value carried as a pair.
#guard bothParts (one : QuadraticPair Int) = (1, 0)
#guard bothParts (mulOnDials (2 : Int) 3 ⟨3, 2⟩ one) = (3, 2)
#guard bothParts (ofValue (7 : Int)) = (1, 7)

-- The norm of 3 + 2ε: 9 + 6k + 4d.
#guard normOnDials (2 : Int) 3 ⟨3, 2⟩ = 33
#guard normOnDials (0 : Int) 1 ⟨3, 2⟩ = 13
#guard normOnDials (0 : Int) (-1) ⟨3, 2⟩ = 5
#guard normOnDials (1 : Int) 0 ⟨3, 2⟩ = 15
-- Norms multiply: 4 + 5ε has norm 131, and the product −18 + 43ε has norm 33·131 = 4323.
#guard normOnDials (2 : Int) 3 ⟨4, 5⟩ = 131
#guard normOnDials (2 : Int) 3 ⟨-18, 43⟩ = 4323

-- Read as one value: the second number over the first. Over 0 it is 0 by convention.
#guard finalize (⟨2, 3⟩ : QuadraticPair Fraction) = 3 / 2
#guard finalize (⟨2, 0⟩ : QuadraticPair Fraction) = 0
#guard finalize (⟨0, 3⟩ : QuadraticPair Fraction) = 0

/-! ## The aggregate on two dials -/

-- On k = 1, d = 2, ε² = ε − 2. So 2 and 3 give 1 + 5ε + 6(ε − 2) = −11 + 11ε, and then 5 gives −11 − 44ε + 55(ε − 2).
#guard bothParts (aggregateState (1 : Int) 2 [2, 3]) = (-11, 11)
#guard bothParts (aggregateState (1 : Int) 2 [2, 3, 5]) = (-121, 11)
-- With d = 0 the first number stays 1, and the second is the aggregate on dial 2: 2 ∘ 3 ∘ 5 = 192.
#guard bothParts (aggregateState (2 : Int) 0 [2, 3, 5]) = (1, 192)
-- The edges: nothing, and one value.
#guard bothParts (aggregateState (1 : Int) 2 []) = (1, 0)
#guard bothParts (aggregateState (1 : Int) 2 [7]) = (1, 7)
-- On k = 0, d = 1 slopes of 1/2 and 1/5 turn to a slope of (7/10)/(9/10) = 7/9.
#guard finalize (aggregateState (0 : Fraction) 1 [1 / 2, 1 / 5]) = 7 / 9

/-! ## Trees, and a tree with a branch cut out -/

/-- A tree of one whole number. -/
private def only (a : Int) : CompositionTree Int := .leaf a

-- Taking away shows the brackets: (10 − 4) − 3 = 3, but 10 − (4 − 3) = 9. The leaves are the same row either way.
#guard (CompositionTree.node (.node (only 10) (only 4)) (only 3)).eval (· - ·) = 3
#guard (CompositionTree.node (only 10) (.node (only 4) (only 3))).eval (· - ·) = 9
#guard (only 5).eval (· - ·) = 5
#guard (CompositionTree.node (.node (only 10) (only 4)) (only 3)).leaves = [10, 4, 3]
#guard (CompositionTree.node (only 10) (.node (only 4) (only 3))).leaves = [10, 4, 3]
#guard (only 5).leaves = [5]

/-- A tree written out with its brackets, so that two can be compared. -/
private def written (t : CompositionTree String) : String := t.eval fun l r => s!"({l} {r})"

-- The gap in ((a _) d) and in ((a b) (_ (c d))): what the tree is once filled, and with "nothing" in the gap.
private def inside : CompositionHole String := .left (.right (.leaf "a") .here) (.leaf "d")
private def after : CompositionHole String := .right (.node (.leaf "a") (.leaf "b")) (.left .here (.node (.leaf "c") (.leaf "d")))

#guard written (inside.fill (.node (.leaf "x") (.leaf "y"))) = "((a (x y)) d)"
#guard written (after.fill (.leaf "x")) = "((a b) (x (c d)))"
#guard written (here.fill (.node (.leaf "x") (.leaf "y"))) = "(x y)"
#guard written (inside.rest "nothing") = "((a nothing) d)"
#guard written (after.rest "nothing") = "((a b) (nothing (c d)))"
#guard written (here.rest "nothing") = "nothing"

-- The parts on either side of the gap, in order.
#guard inside.leavesBefore = ["a"]
#guard inside.leavesAfter = ["d"]
#guard after.leavesBefore = ["a", "b"]
#guard after.leavesAfter = ["c", "d"]
#guard (here : CompositionHole String).leavesBefore = []
#guard (here : CompositionHole String).leavesAfter = []
-- Two gaps deep: (a (b _)) and ((_ c) d).
#guard (right (.leaf "a") (right (.leaf "b") here)).leavesBefore = ["a", "b"]
#guard (left (left here (.leaf "c")) (.leaf "d")).leavesAfter = ["c", "d"]

/-! ## Words: a step next to its undo cancels -/

-- Three steps, and the same steps taken back.
private def first : String × Bool := ("a", true)
private def second : String × Bool := ("b", true)
private def third : String × Bool := ("c", true)
private def firstBack : String × Bool := ("a", false)
private def secondBack : String × Bool := ("b", false)
private def thirdBack : String × Bool := ("c", false)

#guard flipLetter first = firstBack
#guard flipLetter firstBack = first

-- A step put in front cancels only against its own undo.
#guard pushLetter first [] = [first]
#guard pushLetter first [firstBack, second] = [second]
#guard pushLetter first [second] = [first, second]
#guard pushLetter first [secondBack] = [first, secondBack]
#guard pushLetter first [first] = [first, first]

-- Cancelling goes on inwards: the second step meets its undo, and then the first meets its own.
#guard reduceWord [first, second, secondBack, firstBack, third] = [third]
#guard reduceWord [first, second, firstBack, secondBack] = [first, second, firstBack, secondBack]
#guard reduceWord [first, firstBack, first] = [first]
#guard reduceWord ([] : List (String × Bool)) = []

private instance instDecidableReducedWord : (word : List (String × Bool)) → Decidable (ReducedWord word)
  | [] => by unfold ReducedWord; infer_instance
  | [_] => by unfold ReducedWord; infer_instance
  | _ :: y :: rest =>
    have := instDecidableReducedWord (y :: rest)
    by unfold ReducedWord; infer_instance

-- A word is reduced when no step meets its own undo, at the front or further in.
#guard ReducedWord ([] : List (String × Bool))
#guard ReducedWord [first]
#guard ReducedWord [first, second, firstBack, secondBack]
#guard ReducedWord [first, first]
#guard ¬ ReducedWord [first, firstBack]
#guard ¬ ReducedWord [firstBack, first]
#guard ¬ ReducedWord [first, second, secondBack]
#guard ¬ ReducedWord [first, second, secondBack, first]

-- The way back turns the order round and each step too.
#guard reverseWord [first, second, thirdBack] = [third, secondBack, firstBack]
#guard reverseWord ([] : List (String × Bool)) = []

-- A step has one value and its undo another. On dial 1 the undo of 1 is −1/2 and that of 2 is −2/3.
private def value (step : String) : Fraction := if step = "a" then 1 else 2
private def undone (step : String) : Fraction := if step = "a" then -1 / 2 else -2 / 3

#guard letterValue value undone first = 1
#guard letterValue value undone second = 2
#guard letterValue value undone firstBack = -1 / 2
#guard letterValue value undone secondBack = -2 / 3
-- 1 ∘ 2 = 5, and both steps and then both undone leave 0.
#guard wordValue (circK 1) 0 value undone [first, second] = 5
#guard wordValue (circK 1) 0 value undone [first, second, firstBack, secondBack] = 0
#guard wordValue (circK 1) 0 value undone [] = 0
-- Folded from the right, starting from the last value given: 1 − (2 − 10) = 9.
#guard wordValue (· - ·) 10 value undone [first, second] = 9
-- With a step undone in it: 1 − (−1/2 − 10) = 23/2.
#guard wordValue (· - ·) 10 value undone [first, firstBack] = 23 / 2

/-! ## Loops -/

-- Edge 1 runs from point 1 to point 2. Read backwards, it starts at 2 and ends at 1.
#guard letterStart (fun edge : Fin 3 => edge) (· + 1) (1, true) = 1
#guard letterFinish (fun edge : Fin 3 => edge) (· + 1) (1, true) = 2
#guard letterStart (fun edge : Fin 3 => edge) (· + 1) (1, false) = 2
#guard letterFinish (fun edge : Fin 3 => edge) (· + 1) (1, false) = 1

-- Once round the triangle: from 0, 1 and 2 to 1, 2 and 0.
#guard hollowLoop.map (letterStart (fun edge : Fin 3 => edge) (· + 1)) = [0, 1, 2]
#guard hollowLoop.map (letterFinish (fun edge : Fin 3 => edge) (· + 1)) = [1, 2, 0]

/-- Is this an edge path from u to v, round the triangle? -/
private abbrev TrianglePath (u v : Fin 3) (word : List (Fin 3 × Bool)) : Prop := IsEdgePath (fun edge => edge) (· + 1) u v word

private instance instDecidableTrianglePath (v : Fin 3) :
    (u : Fin 3) → (word : List (Fin 3 × Bool)) → Decidable (TrianglePath u v word)
  | _, [] => by unfold TrianglePath IsEdgePath; infer_instance
  | _, x :: rest =>
    have := instDecidableTrianglePath v (letterFinish (fun edge => edge) (· + 1) x) rest
    by unfold TrianglePath IsEdgePath; infer_instance

-- Edges 0 and 1 lead from 0 to 2. Edge 0 there and back is a path as well. With no edges you stay where you are.
#guard TrianglePath 0 2 [(0, true), (1, true)]
#guard TrianglePath 0 0 [(0, true), (0, false)]
#guard TrianglePath 1 1 []
#guard TrianglePath 0 0 hollowLoop
#guard ¬ TrianglePath 0 1 []
-- Edge 1 doesn't start at 0, edge 2 doesn't start where edge 0 ends, and edges 0 and 1 don't end at 1.
#guard ¬ TrianglePath 0 2 [(1, true)]
#guard ¬ TrianglePath 0 0 [(0, true), (2, true)]
#guard ¬ TrianglePath 0 1 [(0, true), (1, true)]

-- Out along two loops and back in the same order. Nothing cancels, though above it left 0, since numbers ignore order.
#guard commutatorLoop = [(0, true), (1, true), (0, false), (1, false)]

-- Matrices by rows, with X ∘ Y = X + Y + X·Y: 1 + 5 + 19 = 25, 2 + 6 + 22 = 30, and so on. The order matters.
#guard TwoByTwoMatrix.circ (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨5, 6, 7, 8⟩ = ⟨25, 30, 53, 62⟩
#guard TwoByTwoMatrix.circ (⟨5, 6, 7, 8⟩ : TwoByTwoMatrix Int) ⟨1, 2, 3, 4⟩ = ⟨29, 42, 41, 58⟩
#guard TwoByTwoMatrix.circ (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨0, 0, 0, 0⟩ = ⟨1, 2, 3, 4⟩
-- The two steps and their undos cancel in pairs.
#guard pingStep 0 = ⟨0, 2, 0, 0⟩
#guard pingStep 1 = ⟨0, 0, 2, 0⟩
#guard pingUndo 0 = ⟨0, -2, 0, 0⟩
#guard pingUndo 1 = ⟨0, 0, -2, 0⟩
#guard TwoByTwoMatrix.circ (pingStep 0) (pingUndo 0) = ⟨0, 0, 0, 0⟩
#guard TwoByTwoMatrix.circ (pingStep 1) (pingUndo 1) = ⟨0, 0, 0, 0⟩
-- With them the same loop leaves something: the slopes multiply to [[21, −8], [8, −3]], less the identity.
#guard wordValue TwoByTwoMatrix.circ .zero pingStep pingUndo commutatorLoop = ⟨20, -8, 8, -4⟩

/-! ## Polynomials that read the same both ways -/

-- For s = t + 1/t, side j is tʲ + 1/tʲ: 2, s, s² − 2 and s³ − 3s. At s = 3 that is 2, 3, 7 and 18.
#guard (List.range 4).map (traceSide (3 : Int)) = [2, 3, 7, 18]
#guard traceSide (5 : Int) 2 = 23

/-- The settings 5 in the centre, then 2 and 4. -/
private def setting {R : Type} [Lean.Grind.CommRing R] : Nat → R
  | 0 => 5
  | 1 => 2
  | _ => 4

-- 5, then 5 + 2·3 = 11, then 11 + 4·7 = 39.
#guard (List.range 3).map (traceForm (3 : Int) setting) = [5, 11, 39]
-- At t = 2, with the centre at t²: 5·4 = 20, then 2·(8 + 2) more, then 4·(16 + 1) more.
#guard (List.range 3).map (palindromePoly (2 : Int) setting 2) = [20, 40, 108]
-- With the centre at t³ and one side: 5·8 + 2·(16 + 4) = 80.
#guard palindromePoly (2 : Int) setting 3 1 = 80
-- The edge: with more sides than the centre is high, the lower power stops at t⁰. 5·2 + 2·(4 + 1) + 4·(8 + 1) = 56.
#guard palindromePoly (2 : Int) setting 1 2 = 56
-- The two agree: t = 2 has s = 2 + 1/2, and 108 = 2²·27.
#guard traceForm (5 / 2 : Fraction) setting 2 = 27
