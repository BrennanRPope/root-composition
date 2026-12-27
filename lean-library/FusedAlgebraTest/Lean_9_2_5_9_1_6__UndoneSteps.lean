/-
  Unit tests for 9.2.5.9.1.6, chains with undone steps: tips on one line, marks and their undo, what such a chain reads, chains as edges,
  and readings built up height by height. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_6__UndoneSteps
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

/-- A step taken (`false`) or undone (`true`), with how far it goes right and up. -/
private def signed (undone : Bool) (right up : Int) : SignedStep Int (Fin 2) := (undone, stepBy right up)

/-- The marks and sizes of a chain, to compare. -/
private def shown (chain : List (SignedStep Int (Fin 2))) : List (Bool × Int × Int) := chain.map fun s => (s.1, s.2 0, s.2 1)

/-- A reading to work on: 1 at the empty word, 11 and 12 at the letters, 112 at right, up, and so on. -/
private def numberOfWord (word : List (Fin 2)) : Int := word.foldl (fun (number : Int) (i : Fin 2) => 10 * number + i.val + 1) 1

-- The tips (0, 0), (1, 2), (3, 6) are on one line, in any order; (3, 5) is off it. Two equal tips are always on a line with a third.
example : Collinear (stepBy (0 : Int) 0) (stepBy 1 2) (stepBy 3 6) := by unfold Collinear; decide
example : Collinear (stepBy (1 : Int) 2) (stepBy 3 6) (stepBy 0 0) := by unfold Collinear; decide
-- A line that doesn't go through 0, 0.
example : Collinear (stepBy (1 : Int) 1) (stepBy 2 3) (stepBy 3 5) := by unfold Collinear; decide
example : ¬ Collinear (stepBy (0 : Int) 0) (stepBy 1 2) (stepBy 3 5) := by unfold Collinear; decide
example : ¬ Collinear (stepBy (5 : Int) 5) (stepBy 6 7) (stepBy 7 8) := by unfold Collinear; decide
example : Collinear (stepBy (4 : Int) 1) (stepBy 4 1) (stepBy 3 5) := by unfold Collinear; decide

-- The last step comes first, and every mark turns.
#guard shown (undoneChain [signed false 2 1, signed true (-1) 3, signed false 4 0]) = [(true, 4, 0), (false, -1, 3), (true, 2, 1)]
#guard shown (undoneChain [signed false 2 1, signed false (-1) 3, signed true 4 0]) = [(false, 4, 0), (true, -1, 3), (true, 2, 1)]

-- Right 2 and up 1 taken in front: 11 + 2·1, 12 + 1·1, 112 + 2·12 and 122 + 1·12.
#guard [[], [0], [1], [0, 1], [1, 1]].map (takeInFront (stepBy 2 1) numberOfWord) = [1, 13, 13, 136, 134]
-- Undone in front: 11 − 2, 12 − 1, 112 − 2·11, 122 − 1·11, and 1122 − 2·111.
#guard [[], [0], [1], [0, 1], [1, 1], [0, 1, 1]].map (undoInFront (stepBy 2 1) numberOfWord) = [1, 9, 11, 90, 111, 900]
#guard [[], [0], [0, 1]].map (unitReading : List (Fin 2) → Int) = [1, 0, 0]
-- Take right 2, up 1, then undo left 1, up 3. The undo reads 1, −3 at the letters and −3 at right, up and at up, right.
#guard [[], [0], [1], [0, 1], [1, 0]].map (reading [signed false 2 1, signed true (-1) 3]) = [1, 1 + 2, -3 + 1, -3 + 2 * -3, -3 + 1 * 1]
-- The other way round: undo first, −(−1) and −3, and then the step of 2 and 1.
#guard [[], [0], [1], [0, 1], [1, 0]].map (reading [signed true (-1) 3, signed false 2 1]) = [1, 3, -2, 0 + 1 * -2, 0 - 3 * 3]

-- An edge takes the first step and undoes the second.
example : Edge (stepBy 2 1) (stepBy (-1) 3) numberOfWord (undoInFront (stepBy (-1) 3) (takeInFront (stepBy 2 1) numberOfWord)) :=
  take_undo _ _
example : ¬ Edge (stepBy 2 1) (stepBy (-1) 3) numberOfWord (undoInFront (stepBy 2 1) (takeInFront (stepBy (-1) 3) numberOfWord)) :=
  fun h => absurd (congrFun h [0]) (by decide)
#guard shown (chainOfEdges [(stepBy 2 1, stepBy (-1) 3), (stepBy 4 0, stepBy 0 5)]) =
  [(true, -1, 3), (false, 2, 1), (true, 0, 5), (false, 4, 0)]
#guard (edgesOfChain [signed false 2 1, signed true (-1) 3]).map (fun e => ((e.1 0, e.1 1), (e.2 0, e.2 1))) =
  [((2, 1), (0, 0)), ((0, 0), (-1, 3))]

-- The rules of unwinding: a step against its own undo, a step of nothing, and the outer two of three on one line.
example : UnwindsTo [signed true 2 1, signed false 2 1, signed false 4 0] [signed false 4 0] := .cancel true _ _
example : UnwindsTo [signed false 4 0, signed false 1 2, signed true 3 6, signed false 0 0]
    [signed false 4 0, signed false 0 0, signed true 3 6, signed false 1 2] :=
  .cons _ (.trade false _ _ _ _ (by unfold Collinear; decide))
-- Two different steps can't be left out: right 2 and up 1, then the undo of left 1 and up 3, reads 3 to the right.
example : ¬ UnwindsTo [signed false 2 1, signed true (-1) 3] [] := fun h => absurd (congrFun h.reading_eq [0]) (by decide)

/-- Three numbers in a row, the topmost last. -/
private def threeNumbers (lowest middle topmost : Int) : Coords Int 2 := ((lowest, middle), topmost)

/-- The numbers of such a row, to compare. -/
private def numbersOf (row : Coords Int 2) : List Int := [row.1.1, row.1.2, row.2]

-- Counted from the top, and past the end the lowest again.
#guard [0, 1, 2, 3, 5].map (coord 2 (threeNumbers 7 8 9)) = [9, 8, 7, 7, 7]
#guard numbersOf (scaleAdd 3 2 (threeNumbers 7 8 9) (threeNumbers 4 0 (-2))) = [25, 24, 25]
#guard numbersOf (zeros 2) = [0, 0, 0]
#guard total 2 (threeNumbers 7 8 9) = (24 : Int)

/-- Two numbers in a row, the topmost last. -/
private def twoNumbers (lowest topmost : Int) : Coords Int 1 := (lowest, topmost)

/-- Two heights over the floor. A first letter, right or up, takes the first new point to 5 or 7 at the floor less 2 or 3 of itself, and the
    second to 1, 4 or 6, −1 below less 10 or 11 of itself. -/
private def twoHeights : Heights Int (Fin 2) 2 := (Heights.floor.up (stepBy (R := Int) 5 7) (stepBy 2 3)).up
  (stepBy (twoNumbers 1 4) (twoNumbers 6 (-1))) (stepBy 10 11)

-- One hundred at the floor, 2 of the first new point and 3 of the second.
-- Right off: 3·1 + 2·5, 3·4 − 2·2, −10·3. Up off: 3·6 + 2·7, 3·(−1) − 2·3, −11·3.
#guard [0, 1].map (fun i => numbersOf (offFirst twoHeights i (threeNumbers 100 2 3))) = [[13, 8, -30], [32, -9, -33]]
-- 100 + 2 + 3, 13 + 8 − 30, 32 − 9 − 33. Then up off the first of them: −30·6 + 8·7, −30·(−1) − 8·3, 30·11.
#guard [[], [0], [1], [0, 1]].map (valueAt twoHeights (threeNumbers 100 2 3)) = [105, -9, -10, -124 + 6 + 330]

example : (Heights.floor (R := Int) (ι := Fin 2)).Faithful := faithful_floor
-- A new point that goes to nothing at every letter reads like the floor: it is there for nothing.
example : ¬ ((Heights.floor (R := Int) (ι := Fin 2)).up (fun _ => (0 : Int)) (fun _ => 0)).Faithful := fun h =>
  absurd (h ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int)) (funext fun | [] => rfl | _ :: _ => rfl))
    fun e => absurd (congrArg Prod.fst e) (show ¬ (1 : Int) = 0 by decide)

-- From 1 on the floor, taking and undoing the same step stays there. From 2 no chain starts.
example : Passes (Heights.floor (R := Int) (ι := Fin 2)) [(stepBy 2 1, stepBy 2 1)] (1 : Int) :=
  ⟨(1 : Int), funext fun | [] => rfl | _ :: word => valueAt_zeros .floor word, rfl⟩
example : ¬ Passes (Heights.floor (R := Int) (ι := Fin 2)) [] (2 : Int) := fun h => absurd (congrFun h []) (by decide)
-- Nor does a chain of one edge end at 2: an edge keeps the number at the empty word, and it starts from 1.
example : ¬ Passes (Heights.floor (R := Int) (ι := Fin 2)) [(stepBy 2 1, stepBy 2 1)] (2 : Int) := fun ⟨_, start, edge⟩ =>
  absurd ((congrFun edge []).trans (congrFun start [])) (by decide)

/-- One height over the floor: the reading of the one step right 2 and up 1. Its first letter takes it to 2 or 1 at the floor. -/
private def oneStepHeight : Heights Int (Fin 2) 1 := Heights.floor.up (stepBy (R := Int) 2 1) (stepBy 0 0)

-- A chain of no edges is at the start only: the step's own point reads 1 at the empty word as well, but 2 at right.
example : ¬ Passes oneStepHeight [] (twoNumbers 0 1) := fun h => absurd (congrFun h [0]) (by decide)
-- From 1 on the floor, taking the step and undoing nothing leads to that new point. Then undoing the step leads back: the latest edge is
-- first on the list.
example : Passes oneStepHeight [(stepBy 2 1, stepBy 0 0)] (twoNumbers 0 1) ∧
    Passes oneStepHeight [(stepBy 0 0, stepBy 2 1), (stepBy 2 1, stepBy 0 0)] (twoNumbers 1 0) :=
  have none (word : List (Fin 2)) : valueAt oneStepHeight (zeros 1) word = 0 := valueAt_zeros oneStepHeight word;
  have equal (undone taken : Int) (word : List (Fin 2)) : valueAt oneStepHeight (zeros 1) word + 0 * undone =
      valueAt oneStepHeight (zeros 1) word + taken * valueAt oneStepHeight (zeros 1) word := (by rw [none]; constructive_ring);
  have edge : Edge (stepBy 2 1) (stepBy 0 0) (valueAt oneStepHeight (twoNumbers 1 0)) (valueAt oneStepHeight (twoNumbers 0 1)) := funext fun
    | [] | [0] | [1] => rfl
    | 0 :: 0 :: word | 0 :: 1 :: word => equal _ 2 word
    | 1 :: 0 :: word | 1 :: 1 :: word => equal _ 1 word;
  have there : Passes oneStepHeight [(stepBy 2 1, stepBy 0 0)] (twoNumbers 0 1) :=
    ⟨twoNumbers 1 0, funext fun | [] => rfl | 0 :: word => none word | 1 :: word => none word, edge⟩;
  ⟨there, twoNumbers 0 1, there, edge.symm⟩
-- The other way round, undoing it first, the point between would read −2 at right and 4 at right, right. No point here does.
example : ¬ Passes oneStepHeight [(stepBy 2 1, stepBy 0 0), (stepBy 0 0, stepBy 2 1)] (twoNumbers 1 0) := fun ⟨(x, y), _, edge⟩ =>
  have linear (lowest topmost : Int) (empty : 1 = lowest + topmost) (right : 0 = topmost * 2 + 2 * (lowest + topmost))
      (twice : 0 = 2 * (topmost * 2)) : False := (by constructive_linarith);
  linear x y (by simpa [takeInFront, valueAt, total, twoNumbers] using congrFun edge [])
    (by simpa [takeInFront, valueAt, offFirst, total, scaleAdd, twoNumbers, oneStepHeight, stepBy] using congrFun edge [0])
    (by simpa [takeInFront, valueAt, offFirst, total, scaleAdd, twoNumbers, oneStepHeight, stepBy] using congrFun edge [0, 0])

-- On dial 1 the entries are the reading's own, 3, −2, −9, −2. On dial 2 the faces double.
#guard [[0], [1], [0, 1], [1, 0]].map (layerAggregatesOfSignedSteps 1 [signed false 2 1, signed true (-1) 3]).entry = [3, -2, -9, -2]
#guard [[0], [1], [0, 1], [1, 0]].map (layerAggregatesOfSignedSteps 2 [signed false 2 1, signed true (-1) 3]).entry = [3, -2, -18, -4]
#guard [[], [0], [1], [0, 1], [1, 0]].map (withLeadingOne 2 (layerAggregatesOfSignedSteps 2 [signed false 2 1, signed true (-1) 3])) =
  [1, 6, -4, -36, -8]
