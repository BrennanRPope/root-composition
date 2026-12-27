/-
  Unit tests for 9.2.5.9.1.7, same layer aggregates, same curve: differences and bends of a polynomial, a reading carried along a walk, a
  walk there and back, growth, and the first stop past a total. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_7__SameCurve
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

-- At stride 2 the differences of 3x + 1 are 6 everywhere, and then 0.
example : FadesAfter (2 : Fraction) 2 fun x => 3 * x + 1 := fun x => by dsimp only; constructive_ring
example : ¬ FadesAfter (2 : Fraction) 1 fun x => 3 * x + 1 := fun h => absurd (h 0) (by decide)
-- The second differences of x² are 8, and x(x − 1)(x − 2) is 0 at 0, 1 and 2 but not at 3.
example : ¬ FadesAfter (2 : Fraction) 2 fun x => x * x := fun h => absurd (h 0) (by decide)
example : ¬ FadesAfter (2 : Fraction) 0 fun x => x * (x - 1) * (x - 2) := fun h => absurd (h 3) (by decide)

-- x³ at 3, strides of 2: 2·27 − 1 − 125.
#guard bend 2 (fun x : Fraction => x * x * x) 3 = -72
-- 1; 2, 1; 6, 4, 1; 20, 15, 6, 1: the right halves of 1, 2, 1 and 1, 4, 6, 4, 1 and the row after those.
#guard [0, 1, 2, 3].map (fun n => [0, 1, 2, 3, 4].map (bendWeight n)) =
  [[1, 0, 0, 0, 0], [2, 1, 0, 0, 0], [6, 4, 1, 0, 0], [20, 15, 6, 1, 0]]
-- Two bends of x⁵ at 1, strides of 1: 6·1 − 4·(32 + 0) + (243 − 1).
#guard [0, 1, 2].map (fun n => bends 1 n (fun x : Fraction => x ^ 5) 1) = [1, 2 - 0 - 32, 120]
-- The same with strides of 2: 6·1 − 4·(243 − 1) + (3125 − 243).
#guard bends 2 2 (fun x : Fraction => x ^ 5) 1 = 1920
-- x³ + x² three strides of 2 out: 216 + 36 on one side and −216 + 36 on the other.
#guard [0, 3].map (bothSides 2 fun x : Fraction => x * x * x + x * x + 5) = [10, 72 + 10]
-- Weights 6, 4, 1 on 1, 10, 100: 6, then less 2·40, then 2·100 more.
#guard [0, 1, 2].map (weighed (bendWeight 2) fun k => (10 : Fraction) ^ k) = [6, -74, 126]

/-- The size and the needle of a reading, to compare. -/
private def readingPair (a : Fraction × (Nat → Fraction)) : Fraction × Fraction × Fraction := (a.1, a.2 0, a.2 1)

/-- The small walk's steps: right 2 and up 1, left 1 and up 3, right 4 and down 2. -/
private def walkStep : Nat → Nat → Fraction := stepOf fun t direction => walkCorner t direction

-- From size 3 and needle 1, 4: 3 + 2·(4·1 − 2·4), 1 + 3·4 and 4 − 3·2.
#guard readingPair (pull [0, 1] 2 (walkStep 2) (3, fun i => if i = 0 then 1 else 4)) = (-5, 13, -2)
-- Over direction 0 alone: 3 + 2·(4·1).
#guard readingPair (pull [0] 2 (walkStep 2) (3, fun i => if i = 0 then 1 else 4)) = (11, 13, -2)
#guard readingPair still = (1, 0, 0)
#guard [0, 1, 2, 3].map (fun s => readingPair (carry [0, 1] 2 walkStep still s)) = [(1, 0, 0), (1, 2, 1), (3, 1, 4), (-5, 13, -2)]
-- One step from size 3 and needle 1, 4: 3 + 2·(2·1 + 1·4), 1 + 3·2 and 4 + 3·1.
#guard readingPair (carry [0, 1] 2 walkStep (3, fun i => if i = 0 then 1 else 4) 1) = (15, 7, 7)
-- 3·5 − 2·(1·2 − 4·1).
#guard pairing [0, 1] 2 (3, fun i => if i = 0 then 1 else 4) (5, fun i => if i = 0 then 2 else -1) = (19 : Fraction)

-- Two steps, 1 and 2, and then three steps, 10, 20 and 30, undone from the last.
#guard [0, 1, 2, 3, 4].map (fun r => thereAndBack (fun t (_ : Nat) => (t : Fraction) + 1) (fun t _ => 10 * ((t : Fraction) + 1)) 2 3 r 0) =
  [1, 2, -30, -20, -10]
-- 1, 1 + 1, times 1 + 2, times 1 + 3.
#guard [0, 1, 2, 3].map (growth fun r => (r : Fraction) + 1) = [1, 2, 6, 24]

example : EveryFineEnough fun n => 3 ≤ n := ⟨3, fun _ h => h⟩
example : ¬ EveryFineEnough fun n => n = 3 := fun ⟨start, always⟩ =>
  Nat.succ_ne_self start ((always (start + 1) (Nat.le_succ start)).trans (always start (Nat.le_refl start)).symm)
-- True again and again isn't enough: after every even stage comes an odd one.
example : ¬ EveryFineEnough fun n => n % 2 = 0 := fun ⟨start, always⟩ =>
  have even : start % 2 = 0 := always start (Nat.le_refl start);
  absurd (always (start + 1) (Nat.le_succ start)) (by show ¬ (start + 1) % 2 = 0; rw [Nat.add_mod, even]; decide)

-- t² from 0 to 2 in two steps: 1 across each time, and up 1, then 3.
#guard [0, 1].map (fun t => (squareCurve.stepsAt 1 t false, squareCurve.stepsAt 1 t true)) = [(1, 1), (1, 3)]
-- From 1/2 to 1 in four steps: 1/8 across, and up from 16/64 to 25/64, 36/64, 49/64 and 1.
#guard [0, 1, 2, 3].map (fun t => (middlePart.stepsAt 2 t false, middlePart.stepsAt 2 t true)) =
  [(1 / 8, 9 / 64), (1 / 8, 11 / 64), (1 / 8, 13 / 64), (1 / 8, 15 / 64)]

-- Totals 0, 1, 4, 9: 1 is reached at stop 1 and 2 at stop 2, 4 exactly there too, 0 at once, and 100 never,
-- which gives the last stop allowed.
#guard [0, 1, 2, 3].map (firstPast (fun t => (t : Fraction) * t) 1) = [0, 1, 1, 1]
#guard [0, 1, 2, 3].map (firstPast (fun t => (t : Fraction) * t) 2) = [0, 1, 2, 2]
#guard [0, 4, 100].map (firstPast (fun t => (t : Fraction) * t) · 3) = [0, 2, 3]
-- Totals 0, 10, 20, 30: 15 is reached at stop 2.
#guard [0, 1, 2, 3].map (firstPast (fun t => 10 * (t : Fraction)) 15) = [0, 1, 2, 2]

/-- A point that climbs at a steady rate from time `start` to time `stop`: how high it is at time t is the rate
    times t, and some more to begin with. -/
private def steadyRise {start stop : Fraction} (rate more : Fraction) (in_order : start ≤ stop) (up : 0 ≤ rate) :
    Curve (Fin 1) start stop where
  le := in_order
  place _ t := rate * t + more
  speed := rate
  speed_nonneg := up
  steady _ x y _ hxy _ := by
    have := OrderedFieldFacts.mul_nonneg up (show 0 ≤ y - x by constructive_linarith)
    exact ⟨show rate * y + more - (rate * x + more) ≤ rate * (y - x) by constructive_linarith,
      show rate * x + more - (rate * y + more) ≤ rate * (y - x) by constructive_linarith⟩

/-- From time 2 to 4 at rate 2, starting high: 4 in all. -/
private def longRise : Curve (Fin 1) (2 : Fraction) 4 := steadyRise 2 7 (by decide) (by decide)

-- From time 7 to 8 at rate 4 it climbs 4 too, so each time t of the long rise is met at 7 + (t − 2)/2.
example : longRise.Follows (steadyRise (start := 7) (stop := 8) 4 1 (by decide) (by decide)) [0] := fun ε positive =>
  ⟨fun t => 7 + 1 / 2 * (t - 2), by decide, fun s t h => show 7 + 1 / 2 * (s - 2) ≤ 7 + 1 / 2 * (t - 2) by constructive_linarith,
    fun t h h' => ⟨show 7 ≤ 7 + 1 / 2 * (t - 2) by constructive_linarith, show 7 + 1 / 2 * (t - 2) ≤ 8 by constructive_linarith,
      show (2 * t + 7 - (2 * 2 + 7) - (4 * (7 + 1 / 2 * (t - 2)) + 1 - (4 * 7 + 1))) *
        (2 * t + 7 - (2 * 2 + 7) - (4 * (7 + 1 / 2 * (t - 2)) + 1 - (4 * 7 + 1))) + 0 ≤ ε by constructive_linarith⟩⟩
-- At rate 3 it climbs 3 at most, so at the end it is 1 short, whatever the times.
example : ¬ longRise.Follows (steadyRise (start := 7) (stop := 8) 3 1 (by decide) (by decide)) [0] := fun follows => by
  obtain ⟨clock, _, _, near⟩ := follows (1 / 2) (by decide);
  obtain ⟨_, last, close⟩ := near 4 (by decide) (by decide);
  have close : (2 * 4 + 7 - (2 * 2 + 7) - (3 * clock 4 + 1 - (3 * 7 + 1))) *
    (2 * 4 + 7 - (2 * 2 + 7) - (3 * clock 4 + 1 - (3 * 7 + 1))) + 0 ≤ 1 / 2 := close;
  have := OrderedFieldFacts.mul_nonneg (show 0 ≤ 8 - clock 4 by constructive_linarith) (show 0 ≤ 8 - clock 4 by constructive_linarith);
  constructive_linarith

/-- Up from 0 to 1 at time 1, and back down to 0 at time 2: at time t it is t·(2 − t) high. -/
private def upAndBack : Curve (Fin 1) (0 : Fraction) 2 where
  le := by decide
  place _ t := t * (2 - t)
  speed := 2
  speed_nonneg := by decide
  steady _ x y hx hxy hy := by
    have below := OrderedFieldFacts.mul_nonneg (show 0 ≤ y - x by constructive_linarith) (show 0 ≤ x + y by constructive_linarith)
    have above := OrderedFieldFacts.mul_nonneg (show 0 ≤ y - x by constructive_linarith) (show 0 ≤ 4 - (x + y) by constructive_linarith)
    exact ⟨show y * (2 - y) - x * (2 - x) ≤ 2 * (y - x) by constructive_linarith,
      show x * (2 - x) - y * (2 - y) ≤ 2 * (y - x) by constructive_linarith⟩

-- A curve that only goes up from 0 to 1 passes every height it has, but not in the same order: the time for the top would have to be
-- 3/4 at least, and the later time for the way back 1/4 at most.
example : ¬ upAndBack.Follows (steadyRise (start := 0) (stop := 1) 1 0 (by decide) (by decide)) [0] := fun follows => by
  obtain ⟨clock, _, rises, near⟩ := follows (1 / 16) (by decide);
  obtain ⟨_, _, top⟩ := near 1 (by decide) (by decide);
  obtain ⟨_, _, back⟩ := near 2 (by decide) (by decide);
  have top : (1 * (2 - 1) - 0 * (2 - 0) - (1 * clock 1 + 0 - (1 * 0 + 0))) *
    (1 * (2 - 1) - 0 * (2 - 0) - (1 * clock 1 + 0 - (1 * 0 + 0))) + 0 ≤ 1 / 16 := top;
  have back : (2 * (2 - 2) - 0 * (2 - 0) - (1 * clock 2 + 0 - (1 * 0 + 0))) *
    (2 * (2 - 2) - 0 * (2 - 0) - (1 * clock 2 + 0 - (1 * 0 + 0))) + 0 ≤ 1 / 16 := back;
  have later := rises 1 2 (by decide);
  have := OrderedFieldFacts.mul_self_nonneg (clock 2 - clock 1);
  have := OrderedFieldFacts.mul_self_nonneg (1 - clock 1 - clock 2);
  constructive_linarith
