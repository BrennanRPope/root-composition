/-
  Tests of Lean_9_2_5_4_20__ChainRule: curves read along a rising curve, and e^(−u^q). How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallNumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_20__ChainRule

open Moves Moves.Limits Moves.Limits.NumberCurves Moves.Limits.ChainRule SmallNumberCurves

/-- |t|: it falls up to 0 and rises from there. -/
private def distance (t : Fraction) : Fraction := if t < 0 then -t else t

/-- t up to 2, and falling from there. -/
private def risesToTwo (t : Fraction) : Fraction := if t ≤ 2 then t else 4 - t

-- Rising is asked between the ends only. A flat curve counts, and one that falls anywhere doesn't.
example : RisesOn distance 0 2 := fun x y _ inOrder _ => by
  unfold distance; rw [ite_eq_right (fun h => by constructive_linarith), ite_eq_right (fun h => by constructive_linarith)]; exact inOrder
example : RisesOn risesToTwo (-1) 2 := fun x y _ inOrder below => by
  unfold risesToTwo; rw [ite_eq_left (OrderedFieldFacts.le_trans inOrder below), ite_eq_left below]; exact inOrder
example : RisesOn (fun _ : Fraction => 7) 0 2 := fun _ _ _ _ _ => OrderedFieldFacts.le_refl
example : ¬ RisesOn distance (-1) 2 := fun h => absurd (h (-1) 0 (by decide) (by decide) (by decide)) (by decide)
-- Past 2 this one falls, and never below where it started.
example : ¬ RisesOn risesToTwo (-1) 3 := fun h => absurd (h 2 3 (by decide) (by decide) (by decide)) (by decide)
example : ¬ RisesOn (fun t => -distance t) 0 2 := fun h => absurd (h 1 2 (by decide) (by decide) (by decide)) (by decide)

-- 2t − 1 sends 1 to 2 into 1 to 3, both ends reached, and not into anything shorter.
example : MapsInto (fun t : Fraction => 2 * t - 1) 1 2 1 3 := fun t _ _ => by dsimp only; constructor <;> constructive_linarith
example : ¬ MapsInto (fun t : Fraction => 2 * t - 1) 1 2 (3 / 2) 3 := fun h => absurd (h 1 (by decide) (by decide)).1 (by decide)
example : ¬ MapsInto (fun t : Fraction => 2 * t - 1) 1 2 1 (5 / 2) := fun h => absurd (h 2 (by decide) (by decide)).2 (by decide)

/-- `settledLine` read at 2t − 1 for t from 2 to 3, which is from 3 to 5. -/
private def lineAlongDouble : NumberCurve (2 : Fraction) 3 :=
  settledLine.along (fun t => 2 * t - 1) (G := 4) (by decide) (fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith)
    (fun x y _ _ _ => by dsimp only; constructive_linarith) (fun t _ _ => by dsimp only; constructor <;> constructive_linarith)

-- At 5/2 it reads the line at 4: 12, 14 and 15, with the same gaps. We only say that 2t − 1 rises no faster than 4t,
-- so the slope bound is 4 times 4.
#guard [0, 1, 2].map (fun k => lineAlongDouble.approx k (5 / 2)) = [12, 14, 15]
#guard [0, 1, 2].map lineAlongDouble.gap = [4, 1, 0]
#guard lineAlongDouble.slope = 16

/-! ## e^(−u²) from 0 to 1/2

It is e^(−t) from 0 to 1/4, whose series starts with three terms, read at t = u². -/

/-- e^(−u²) between 0 and 1/2. -/
private def bell : NumberCurve (0 : Fraction) (1 / 2) := expNegPowCurve 1 (1 / 2) (by decide)

-- At 1/2: 1 − 1/4 + 1/32, and then −1/384 with it.
#guard [0, 1].map (fun k => bell.approx k (1 / 2)) = [25 / 32, 299 / 384]
-- Twice 1/384 and twice 1/6144.
#guard [0, 1].map bell.gap = [1 / 192, 1 / 3072]
-- The sums of e^(1/4) stay under 1 + 1/4 + 1/32 and 1/192 more, and u² rises no faster than 2·(1/2).
#guard bell.slope = 247 / 192

/-- 2u·e^(−u²) between 0 and 1/2. -/
private def bellTimesDouble : NumberCurve (0 : Fraction) (1 / 2) := substCheckCurve 1 (1 / 2) (by decide)

-- At 1/2 that is 1 times the bell. At 1/4 it is 1/2 times 1 − 1/16 + 1/512, which is 481/512.
#guard (bellTimesDouble.approx 0 (1 / 2), bellTimesDouble.approx 0 (1 / 4)) = (25 / 32, 481 / 1024)
#guard bellTimesDouble.gap 0 = 1 / 192
-- 1 times the bell's 247/192, and 2 times 1 + (247/192)/4 for the factor 2u.
#guard bellTimesDouble.slope = 503 / 128
-- 3u²·e^(−u³) between 0 and 1/2: 3/4 times twice 1/3072.
#guard (substCheckCurve 2 (1 / 2 : Fraction) (by decide)).gap 0 = 1 / 2048
