/-
  Unit tests for 9.2.5.9.1.7, what a curve that keeps moving grows: half strides, totals over directions, paired words, and the reading of a
  walk step by step. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_7__SteadyCurves
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

/-- The corners of the small walk as fractions. -/
private def walkPlace (t direction : Nat) : Fraction := walkCorner t direction

#guard (inTwoStrides [(false, fun _ : Fin 1 => (3 : Int)), (true, fun _ => 5)]).map (fun s => (s.1, s.2 0)) =
  [(false, 3), (false, 3), (true, 5), (true, 5)]

-- 2 + 3, then 2 + 3 + 3 with a direction named twice, and nothing over no directions.
#guard ([[0, 1], [0, 1, 1], []].map (overDirections · (stepBy 2 3)) : List Int) = [5, 8, 0]
-- 2·5 + 3·(−7).
#guard dot [0, 1] (stepBy 2 3) (stepBy 5 (-7)) = (-11 : Int)

-- Pairs of the letters 1 and 2: 11 + 22, then 1111 + 1122 + 2211 + 2222. One more for each word that is read.
#guard [0, 1, 2].map (pairedTotal [1, 2] · fun word => (digits word : Int) + 1) = [1, 33 + 2, 6666 + 4]
-- Only 1, 1, 2, 2 counts 5: it is one of the four words of two pairs, so 5 + 1 + 1 + 1.
#guard pairedTotal [1, 2] 2 (fun word => if word = [1, 1, 2, 2] then (5 : Int) else 1) = 8
#guard inEqualPairs [1, 2, 3] = [1, 1, 2, 2, 3, 3]

-- The small walk's steps: right 2 and up 1, left 1 and up 3, right 4 and down 2.
#guard [0, 1, 2].map (fun t => (stepOf walkPlace t 0, stepOf walkPlace t 1)) = [(2, 1), (-1, 3), (4, -2)]

-- Its reading at strength 2. The size and the needle: 1 and 0, 0; then 1 and 4, 2; then 1 + 2·(−4 + 6) and 4 − 2, 2 + 6; then
-- 5 + 2·(8 − 16) and 2 + 2·5·4, 8 − 2·5·2.
#guard [0, 1, 2, 3].map (fun s => let reading := develop [0, 1] 2 (stepOf walkPlace) s; (reading.1, reading.2 0, reading.2 1)) =
  [(1, 0, 0), (1, 4, 2), (5, 2, 8), (-11, 42, -12)]

-- Two more steps on top of 1, 2, 3, 4: before the second step 2, 1, before the third 2 − 2, 1 + 6, and
-- the steps meet them at −2 + 3 and −14.
#guard [0, 1, 2, 3].map (twoMore [0, 1] (stepOf walkPlace) fun t => (t : Fraction) + 1) = [0, 0, 1, -13]
-- Up to the fourth step, with the walk going round again. None more is the quantity itself, 5. Two more: before the fourth
-- step 2 − 2 + 12 and 1 + 6 − 6, so 2·12 + 1 on top of the −13. Four more, by all four steps: 1 from the first two, then 4·2 − 2·1.
#guard [0, 1, 2].map (fun n => twoMoreTimes [0, 1] (fun t => stepOf walkPlace (t % 3)) n (fun t => (t : Fraction) + 1) 4) = [5, 12, 6]

example : Within (3 : Fraction) 3 := by unfold Within; decide
example : Within (-3 : Fraction) 3 := by unfold Within; decide
example : ¬ Within (4 : Fraction) 3 := by unfold Within; decide
example : ¬ Within (-4 : Fraction) 3 := by unfold Within; decide

/-! ## Conditions on the steps of a walk

Each example that fails breaks one condition only, and the others hold. -/

/-- The walk with these steps, each so far to the right and so far up, and steps of nothing after the last. -/
private def walkOf (steps : List (Fraction × Fraction)) (t : Nat) : Fin 2 → Fraction :=
  stepBy (steps.getD t (0, 0)).1 (steps.getD t (0, 0)).2

/-- Steps of 1/8 to the right, for ever. -/
private def straightWalk (_ : Nat) : Fin 2 → Fraction := stepBy (1 / 8) 0

-- In order: the number of steps, the width of the cut, the slowest speed and the top speed (both squared), the turning and the strength.
-- A second step that goes up 1/256 = 1/4·(1/8)² is just gentle enough for turning 1/4. What comes after the last step doesn't count.
example : SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 1 / 256), (1, 1)]) 2 (1 / 8) 1 2 (1 / 4) 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    fun s h => by rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ h)]; decide, by decide, by decide, by decide⟩
example : SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 1 / 256)]) 2 (1 / 8) 1 2 (1 / 4) 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    fun s h => by rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ h)]; decide, by decide, by decide, by decide⟩
-- Cut 1/16 wide, the same steps go twice as fast, so 3 will do for the slowest speed.
example : SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 1 / 256)]) 2 (1 / 16) 3 5 1 (4 / 3) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    fun s h => by rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ h)]; decide, by decide, by decide, by decide⟩
-- A walk may go up as well, with a second step that turns to the right.
example : SteadySteps [0, 1] (walkOf [(0, 1 / 8), (1 / 256, 1 / 8)]) 2 (1 / 8) 1 2 (1 / 4) 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    fun s h => by rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ h)]; decide, by decide, by decide, by decide⟩
-- The slowest and the top speed may be the speed itself.
example : SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 1 (1 / 4) 1 :=
  ⟨by decide, by decide, by decide, fun _ _ => by change _ ≤ dot _ (straightWalk 0) (straightWalk 0); decide,
    fun _ _ => by change dot _ (straightWalk 0) (straightWalk 0) ≤ _; decide,
    fun _ _ => by change dot _ (fun i => straightWalk 0 i - straightWalk 0 i) (fun i => straightWalk 0 i - straightWalk 0 i) ≤ _; decide,
    by decide, by decide, by decide⟩
-- The last two conditions at their very ends: 2·(1/16)·8 = 1, and 48 steps of 2·2·4·(1/16)² = 1/16 make 3. A 49th is one too many.
example : SteadySteps [0, 1] straightWalk 48 (1 / 16) 1 4 (1 / 2) 2 :=
  ⟨by decide, by decide, by decide, fun _ _ => by change _ ≤ dot _ (straightWalk 0) (straightWalk 0); decide,
    fun _ _ => by change dot _ (straightWalk 0) (straightWalk 0) ≤ _; decide,
    fun _ _ => by change dot _ (fun i => straightWalk 0 i - straightWalk 0 i) (fun i => straightWalk 0 i - straightWalk 0 i) ≤ _; decide,
    by decide, by decide, by decide⟩
example : ¬ SteadySteps [0, 1] straightWalk 49 (1 / 16) 1 4 (1 / 2) 2 := fun h => absurd h.fine_enough' (by decide)
-- A cut too coarse for one step: 1·(1/8)·9, 2·(1/8)·7 and (1/2)·(1/8)·18 are all more than 1.
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 5 (1 / 4) 1 := fun h => absurd h.fine_enough (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 3 (1 / 2) 2 := fun h => absurd h.fine_enough (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 14 (1 / 8) (1 / 2) := fun h => absurd h.fine_enough (by decide)
-- A turn that is too sharp, at the first corner and at the last.
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 1 / 255)]) 2 (1 / 8) 1 2 (1 / 4) 1 :=
  fun h => absurd (h.turns_gently 0) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 0), (1 / 8, 1 / 255)]) 3 (1 / 8) 1 2 (1 / 4) 1 :=
  fun h => absurd (h.turns_gently 1) (by decide)
-- A turn to the right that is too sharp, and a square corner, which keeps the length and is still a turn.
example : ¬ SteadySteps [0, 1] (walkOf [(0, 1 / 8), (1 / 255, 1 / 8)]) 2 (1 / 8) 1 2 (1 / 4) 1 :=
  fun h => absurd (h.turns_gently 0) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 0), (0, 1 / 8)]) 2 (1 / 8) 1 2 (1 / 4) 1 := fun h => absurd (h.turns_gently 0) (by decide)
-- Steps slower than the slowest speed, a last step a little too short, and a first one.
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 2 2 (1 / 2) 1 := fun h => absurd (h.never_stops 0) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 0), (31 / 256, 0)]) 2 (1 / 8) 1 2 (1 / 4) 1 := fun h => absurd (h.never_stops 1) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(31 / 256, 0), (1 / 8, 0)]) 2 (1 / 8) 1 2 (1 / 4) 1 := fun h => absurd (h.never_stops 0) (by decide)
-- Steps faster than the top speed, a last step a little too long, and a first one.
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 16) 3 3 1 (4 / 3) := fun h => absurd (h.top_speed 0) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 0), (1 / 8, 1 / 256)]) 2 (1 / 8) 1 1 (1 / 4) 1 :=
  fun h => absurd (h.top_speed 1) (by decide)
example : ¬ SteadySteps [0, 1] (walkOf [(1 / 8, 1 / 256), (1 / 8, 0)]) 2 (1 / 8) 1 1 (1 / 4) 1 :=
  fun h => absurd (h.top_speed 0) (by decide)
-- A strength too small for the turning, and one too large.
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 2 (1 / 4) (1 / 2) := fun h => absurd h.strong_enough (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 2 (1 / 8) 1 2 (1 / 8) 1 := fun h => absurd h.strong_enough (by decide)
-- With no steps at all, the width, the turning and the strength must still be more than 0.
example : ¬ SteadySteps [0, 1] straightWalk 0 0 1 2 (1 / 4) 1 := fun h => absurd h.width (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 0 (-1 / 8) 1 2 (1 / 4) 1 := fun h => absurd h.width (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 0 (1 / 8) 0 2 0 1 := fun h => absurd h.turning (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 0 (1 / 8) (-1) 2 (-1 / 4) 1 := fun h => absurd h.turning (by decide)
example : ¬ SteadySteps [0, 1] straightWalk 0 (1 / 8) (-1) 2 (1 / 4) (-1) := fun h => absurd h.strength (by decide)

-- Room to grow, in order: the number of steps, the strength, the longest step in each direction, and the room. In two directions, steps of
-- at most 1/8 at strength 1 need 4·(1/8)·3 = 3/2, and at strength 2 they need 3, for any number of steps. More room does no harm.
example : RoomToGrow [0, 1] (walkOf [(1 / 8, -1 / 8), (1 / 16, 1 / 8), (1, 1)]) 2 1 (1 / 8) (3 / 2) :=
  ⟨by decide, by decide, by unfold Within; decide, by decide⟩
example : RoomToGrow [0, 1] (walkOf [(1 / 8, -1 / 8), (1 / 16, 1 / 8), (0, 0), (-1, -1)]) 3 2 (1 / 8) 3 :=
  ⟨by decide, by decide, by unfold Within; decide, by decide⟩
example : RoomToGrow [0, 1] (walkOf [(1 / 8, -1 / 8), (1 / 16, 1 / 8)]) 2 2 (1 / 8) 4 :=
  ⟨by decide, by decide, by unfold Within; decide, by decide⟩
example : ¬ RoomToGrow [0, 1] (walkOf [(1 / 8, -1 / 8), (1 / 16, 1 / 8)]) 2 2 (1 / 8) (9 / 4) := fun h => absurd h.room (by decide)
-- A last step too far up, and one too far down.
example : ¬ RoomToGrow [0, 1] (walkOf [(0, 0), (0, 1 / 4)]) 2 2 (1 / 8) 3 :=
  fun h => absurd (h.steps 1 (by decide) 1) (by unfold Within; decide)
example : ¬ RoomToGrow [0, 1] (walkOf [(0, 0), (0, -1 / 4)]) 2 2 (1 / 8) 3 :=
  fun h => absurd (h.steps 1 (by decide) 1) (by unfold Within; decide)
-- A first step too far to the right.
example : ¬ RoomToGrow [0, 1] (walkOf [(1 / 4, 0), (0, 0)]) 2 2 (1 / 8) 3 :=
  fun h => absurd (h.steps 0 (by decide) 0) (by unfold Within; decide)
-- Strength, step and room may all be 0, and neither of the first two may be less.
example : RoomToGrow [0, 1] (walkOf []) 2 0 0 0 := ⟨by decide, by decide, by unfold Within; decide, by decide⟩
example : ¬ RoomToGrow [0, 1] (walkOf []) 2 (-1) 0 (1 / 2) := fun h => absurd h.strength (by decide)
example : ¬ RoomToGrow [0, 1] (walkOf []) 0 (-1) (1 / 8) (1 / 2) := fun h => absurd h.strength (by decide)
example : ¬ RoomToGrow [0, 1] (walkOf []) 0 0 (-1) 0 := fun h => absurd h.small (by decide)
example : ¬ RoomToGrow [0, 1] (walkOf []) 0 1 (-1 / 8) (1 / 2) := fun h => absurd h.small (by decide)

/-- t² from 0 to 2 bends by 2h² over two stretches of h, so it is steady with any turning from 2 up, 3 for one. -/
private def squareSteady : squareCurve.Steady [false, true] :=
  Curve.graphSteady _ _ _ (K := 3) (by decide) fun s h _ _ _ => by
    have := OrderedFieldFacts.mul_self_nonneg (h * h); constructive_linarith

-- Its clock never goes slower than 1, over a stretch of any length up to 1.
#guard (squareSteady.slowest, squareSteady.reachIn, squareSteady.turning) = (1, 1, 3)
