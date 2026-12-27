/-
  A small curve whose heights are numbers, for the tests of the number-curve pages (9.2.5.4.16 and on). It is exact by its third
  step, so every step can be worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_16__NumberCurves

namespace SmallNumberCurves

open Moves Moves.Limits Moves.Limits.NumberCurves

/-- The line 3t + 3 between 2 and 5: first 3t, then 3t + 2, and from step 2 on the line itself. The slope bound is 4, more than it
    has to be, and so is the first gap. -/
def settledLine : NumberCurve (2 : Fraction) 5 where
  approx
    | 0, t => 3 * t
    | 1, t => 3 * t + 2
    | _ + 2, t => 3 * t + 3
  slope := 4
  slope_nonneg := by decide
  approx_slope
    | 0 => fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith
    | 1 => fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith
    | _ + 2 => fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith
  gap
    | 0 => 4
    | 1 => 1
    | _ + 2 => 0
  gap_half
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => (by decide : (0 : Fraction) * 2 ≤ 0)
  close
    | 0, 0, _ | 0, 1, _ | 0, _ + 2, _ | 1, 1, _ | 1, _ + 2, _ | _ + 2, _ + 2, _ => fun t _ _ => by
      dsimp only; constructor <;> constructive_linarith
    | 1, 0, h => absurd h (by decide)
    | _ + 2, 0, h => absurd h (Nat.not_succ_le_zero _)
    | _ + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

end SmallNumberCurves
