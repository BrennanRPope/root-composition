/-
  Tests of Lean_0_3_3__ClosingRate: the bounds for log 2 and 1/log 4, against the usual decimals. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_3_3__ClosingRate

open Moves Moves.Limits Moves.Limits.NegativePowers

-- log 4 = 1.38629…, so 1/log 4 = 0.72134…: twenty terms of the series put it between 0.7213 and 0.7214.
#guard (7213 / 10000 : Fraction) ≤ ((log (4 : Fraction) (by decide)).hi 20)⁻¹
#guard ((log (4 : Fraction) (by decide)).lo 20)⁻¹ ≤ (7214 / 10000 : Fraction)

-- log 2 = 0.693147…, so 2(log 2)² = 0.96090…: under 0.962, and not under 0.96.
#guard 2 * ((log (2 : Fraction) (by decide)).hi 9 * (log (2 : Fraction) (by decide)).hi 9) ≤ (962 / 1000 : Fraction)
#guard (960 / 1000 : Fraction) < 2 * ((log (2 : Fraction) (by decide)).lo 9 * (log (2 : Fraction) (by decide)).lo 9)
