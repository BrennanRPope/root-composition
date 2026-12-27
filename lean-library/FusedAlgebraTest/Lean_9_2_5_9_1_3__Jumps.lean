/-
  Tests of Lean_9_2_5_9_1_3__Jumps: curves end to end, a jump and the crossing that fills it in, and what a walk's corners leave
  uncovered. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallCurves
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_3__Jumps

open Moves Moves.Layers Moves.Layers.LayerAggregates SmallCurves

/-! ## A height with a jump

The height t² from time 0 to 2, where it is 4. It jumps up to 7 there, and then falls by 2 in each unit of time until 3. `true` is up
and `false` is across. -/

/-- The jump, drawn from time 5 to 6: from height 4 straight up by 3, while the clock stands at 2. -/
private def crossing : Curve Bool (5 : Fraction) (5 + 1) :=
  Curve.segment (fun up => if up then 4 else 2) (fun up => if up then 3 else 0) 5 (L := 3) (T := 1) (by decide) (by decide) (by decide)

/-- After the jump: from height 7 at time 2, down by 2 and across by 1 in each unit of time. -/
private def fall : Curve Bool (2 : Fraction) (2 + 1) :=
  Curve.segment (fun up => if up then 7 else 2) (fun up => if up then -2 else 1) 2 (L := 2) (T := 1) (by decide) (by decide) (by decide)

/-- Two units of time from height 1, up by 3 in each. -/
private def longSegment : Curve Bool (0 : Fraction) (0 + 2) :=
  Curve.segment (fun _ => 1) (fun _ => 3) 0 (L := 3) (T := 2) (by decide) (by decide) (by decide)

-- It ends at 1 + 3·2, and its top speed is still 3.
#guard (longSegment.place true 2, longSegment.speed) = (7, 3)
#guard ([5, 11 / 2, 6].map (crossing.place true), [5, 11 / 2, 6].map (crossing.place false)) = ([4, 11 / 2, 7], [2, 2, 2])
#guard ([2, 5 / 2, 3].map (fall.place true), [2, 5 / 2, 3].map (fall.place false)) = ([7, 6, 5], [2, 5 / 2, 3])
#guard (crossing.speed, fall.speed) = (3, 2)

-- The same crossing, begun at time 2 instead of 5.
#guard ([2, 5 / 2, 3].map ((crossing.movedTo 2).place true), (crossing.movedTo 2).speed) = ([4, 11 / 2, 7], 3)

-- The crossing and then the fall, one after another: 7 at time 6 where they meet. The top speeds add up.
#guard ([5, 6, 13 / 2, 7].map ((crossing.join (fall.movedTo (5 + 1)) (by decide)).place true),
  (crossing.join (fall.movedTo (5 + 1)) (by decide)).speed) = ([4, 7, 6, 5], 5)

/-- The whole height, its jump filled in: up to time 2 the square, to time 3 the crossing, and then the fall, one unit later. -/
private def heightWithJump : Curve Bool (0 : Fraction) (2 + (5 + 1 - 5) + (2 + 1 - 2)) :=
  squareCurve.joinThrough crossing fall (by decide) (by decide)

#guard [0, 1, 2, 5 / 2, 3, 7 / 2, 4].map (heightWithJump.place true) = [0, 1, 4, 11 / 2, 7, 6, 5]
#guard [0, 1, 2, 5 / 2, 3, 7 / 2, 4].map (heightWithJump.place false) = [0, 1, 2, 2, 2, 5 / 2, 3]

-- The clock stands still in the crossing, and the height doesn't. In the fall neither does.
example : crossing.StandsStill false := fun t _ _ => by
  show (2 : Fraction) + 0 * (t - 5) = 2 + 0 * (5 - 5); constructive_ring
-- In the whole height it stands still from time 2 to 3, and moves before and after.
example : (heightWithJump.part (a' := 2) (b' := 3) (by decide) (by decide) (by decide)).StandsStill false := fun t after before =>
  show (if t ≤ 2 + (5 + 1 - 5) then if t ≤ 2 then t else 2 + 0 * (t - 2 + 5 - 5) else _) = _ from
    (ite_eq_left (show t ≤ 2 + (5 + 1 - 5) from before)).trans
      (if atStart : t ≤ 2 then (ite_eq_left atStart).trans (by rw [Std.le_antisymm atStart after]; decide)
      else (ite_eq_right atStart).trans (by rw [show (2 : Fraction) + 0 * (t - 2 + 5 - 5) = 2 by constructive_ring]; decide))
example : ¬ crossing.StandsStill true := fun h => absurd (h (11 / 2) (by decide) (by decide)) (by decide)
example : ¬ fall.StandsStill false := fun h => absurd (h 3 (by decide) (by decide)) (by decide)

/-! ## What the crossing leaves open

The clock is `false`. -/

-- In up, clock, up, clock stands between any two heights. In clock, up, up it doesn't.
example : NoTwoWithout false [true, false, true] := fun
  | [], _, _, _, same => by cases same; exact .inr rfl
  | [_], _, _, _, same => by cases same; exact .inl rfl
  | _ :: _ :: before, _, _, _, same => by cases before <;> simp at same
example : ¬ NoTwoWithout false [false, true, true] := fun h => absurd (h [false] [] true true rfl) (by decide)

/-- Layer aggregates with nothing but a face of up and then up. -/
private def onlyUpTwice (area : Int) : LayerAggregates Int Bool where
  entry word := if word = [true, true] then area else 0
  empty := rfl

-- They differ in up, up alone, where the clock doesn't stand between the two.
example : AgreeWhereMoves false (onlyUpTwice 5) (onlyUpTwice 7) := fun word between => by
  by_cases same : word = [true, true]
  · subst same; exact absurd (between [] [] true true rfl) (by decide)
  · show (if word = _ then _ else _) = if word = _ then _ else _; rw [ite_eq_right same, ite_eq_right same]
example : ¬ AgreeWhereMoves true (onlyUpTwice 5) (onlyUpTwice 7) := fun h =>
  absurd (h [true, true] fun
    | [], _, _, _, same => by cases same; exact .inl rfl
    | [_], _, _, _, same => by simp at same
    | _ :: _ :: _, _, _, _, same => by simp at same) (by decide)
-- A length counts whatever the clock does: these differ in how far up they go, and in nothing else.
example : ¬ AgreeWhereMoves false (step fun up : Bool => if up then (5 : Int) else 0) (step fun up => if up then 7 else 0) := fun h =>
  absurd (h [true] fun
    | [], _, _, _, same => by simp at same
    | _ :: _, _, _, _, same => by simp at same) (by decide)
-- On dial 1 the relation says the same.
example : (agreeWhereMoves 1 false).rel (onlyUpTwice 5) (onlyUpTwice 7) := fun word between => by
  by_cases same : word = [true, true]
  · subst same; exact absurd (between [] [] true true rfl) (by decide)
  · show (if word = _ then _ else _) = if word = _ then _ else _; rw [ite_eq_right same, ite_eq_right same]

/-! ## What the corners leave uncovered

`true` is up and `false` is across. -/

/-- 3 up, 2 across and 1 up, on dial 2. -/
private def threeSteps : LayerAggregates Int Bool :=
  layerAggregatesOfSteps 2 [fun up => if up then 3 else 0, fun up => if up then 0 else 2, fun up => if up then 1 else 0]

-- Up and later across, 2·3·2, and across and later up, 2·2·1, fill the whole rectangle of 4 by 2. Up against itself the two steps leave
-- their corners, 2·(3·3 + 1·1).
#guard (threeSteps.face true false, threeSteps.face false true) = (12, 4)
#guard threeSteps.unfilled 2 true false = 0
#guard threeSteps.unfilled 2 true true = 20
#guard threeSteps.unfilled 2 false false = 8
-- One step that goes 3 up and 2 across at once has no faces, so all of it is left: 2·3·2, and −3·2 on dial −1.
#guard (step (fun up => if up then (3 : Int) else 2)).unfilled 2 true false = 12
#guard (step (fun up => if up then (3 : Int) else 2)).unfilled (-1) true false = -6
