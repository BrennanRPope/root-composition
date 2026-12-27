/-
  Tests of Lean_9_2_5_4_50__BetaTimesGamma: a number above every area by shells, and the height over the quarter plane behind
  B(a, b)·Γ(a + b). How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallShells
import FusedAlgebra.Foundations.Lean_9_2_5_4_50__BetaTimesGamma

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.GammaOfNumber Moves.Limits.SwapRisingFalling
open Moves.Limits.BetaTimesGamma SmallShells

/-- The flat shells with bounds larger than they need, 3 and 4. -/
private def shellsWithRoom : ShellBounds Fraction :=
  { flatShells with
    nearC := 3
    farC := 4
    nearC_nonneg := by decide
    farC_nonneg := by decide
    near_shell := fun k _ => by
      have := overNext_anti (𝕜 := Fraction) (Nat.le_succ k)
      show (overNext k - overNext (k + 1) : Fraction) ≤ 3 * (overNext k - overNext (k + 1)); constructive_linarith
    far_shell := fun k _ => by
      have := overNext_anti (𝕜 := Fraction) (Nat.le_succ k)
      show 3 - 2 * overNext (k + 1) - (3 - 2 * overNext k) ≤ (4 * (overNext k - overNext (k + 1)) : Fraction); constructive_linarith }

-- They start at 0 with 7 missing, and 7 more is added. A step later they would be known to 5.
#guard shellTop shellsWithRoom = 14

-- 1/3 of e^(−2)·e^(−3), which is about 0.0022460.
#guard 224 / 100000 < (swapFalling 2 (3 / 2 : Fraction)).lo 1 ∧ (swapFalling 2 (3 / 2 : Fraction)).hi 1 < 225 / 100000

/-- t²·w^(1/2) times e^(−t)·e^(−tw)/(tw), for t from 1 to 3 and w from 1 to 5. The powers are a = 1/2 and b = 3/2. -/
private def rootAndSquare : RisingFallingSurface (1 : Fraction) 3 1 5 :=
  betaGammaSurface (ofRat (1 / 2)) (ofRat (3 / 2)) (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2))
    (fun _ => (by decide : (0 : Fraction) ≤ 3 / 2)) (by decide) (by decide) (by decide) (by decide)

-- At t = 2 and w = 4: 4 times 2. At t = 1 and w = 3: 1/3 of e^(−1)·e^(−3), which is about 0.0061052.
#guard 7 < (rootAndSquare.rising 2 4 (by decide) (by decide)).lo 8 ∧ (rootAndSquare.rising 2 4 (by decide) (by decide)).hi 8 < 9
#guard 610 / 100000 < (rootAndSquare.falling 1 3 (by decide) (by decide)).lo 1 ∧
  (rootAndSquare.falling 1 3 (by decide) (by decide)).hi 1 < 611 / 100000
