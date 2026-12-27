/-
  Tests of Lean_9_2_5_4_28__GammaTForm: Γ's heights in u and in t = u^q. The second number given is one less than q. How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_28__GammaTForm

open Moves Moves.Limits Moves.Limits.NumberCurves Moves.Limits.BoxAreas Moves.Limits.GammaTForm SmallBrackets

/-! ## In u -/

/-- u²·e^(−u²) between 1/2 and 1, as u³ times e^(−u²)/u. -/
private def squareInParts : RisingFalling (1 / 2 : Fraction) 1 := uSide 2 1 (by decide) (by decide)

-- 1/8, and twice e^(−1/4), whose first six and seven terms add up to 95699/122880 and 2296777/2949120.
#guard (firstThree (squareInParts.rising (1 / 2) (by decide))).take 1 = [(1 / 8, 1 / 8)]
#guard (firstThree (squareInParts.falling (1 / 2) (by decide))).take 1 = [(95699 / 61440, 2296777 / 1474560)]
-- At 3/4, 27/64. At 1, once e^(−1).
#guard (firstThree (squareInParts.rising (3 / 4) (by decide))).take 1 = [(27 / 64, 27 / 64)]
#guard (firstThree (squareInParts.falling 1 (by decide))).take 1 = [(103 / 280, 14833 / 40320)]

/-- u·e^(−u³) between 1/2 and 1, as u³ times e^(−u³)/u². -/
private def cubeInParts : RisingFalling (1 / 2 : Fraction) 1 := uSide 1 2 (by decide) (by decide)

-- 1/8, and four times e^(−1/8), whose first six and seven terms add up to 3470119/3932160 and 166565713/188743680.
#guard (firstThree (cubeInParts.rising (1 / 2) (by decide))).take 1 = [(1 / 8, 1 / 8)]
#guard (firstThree (cubeInParts.falling (1 / 2) (by decide))).take 1 = [(3470119 / 983040, 166565713 / 47185920)]

/-- u·e^(−u²) between 1/2 and 1. -/
private def tiltedBellFromHalf : NumberCurve (1 / 2 : Fraction) 1 := uCurve 1 1 (by decide) (by decide)

-- At 1/2: 1/2 times 1 − 1/4 + 1/32 − 1/384. At 1: 1 − 1 + 1/2 − 1/6. The gap is twice 1/24.
#guard (tiltedBellFromHalf.approx 0 (1 / 2), tiltedBellFromHalf.approx 0 1, tiltedBellFromHalf.gap 0) = (299 / 768, 1 / 3, 1 / 12)
-- Twice 11/4 for the bell, and 15/4 for the factor u.
#guard tiltedBellFromHalf.slope = 37 / 4

/-- u·e^(−u³) between 1/2 and 1. -/
private def cubeFromHalf : NumberCurve (1 / 2 : Fraction) 1 := uCurve 1 2 (by decide) (by decide)

-- At 1/2: 1/2 times 1 − 1/8 + 1/128 − 1/3072. At 1 and in the gap, the same as before. Three times 11/4 for the bell now.
#guard (cubeFromHalf.approx 0 (1 / 2), cubeFromHalf.approx 0 1, cubeFromHalf.gap 0) = (2711 / 6144, 1 / 3, 1 / 12)
#guard cubeFromHalf.slope = 12

/-! ## Cut points -/

-- Cut at 0, 1, 4, 9 and so on, with heights 10, 11, 12: the pieces from 1 to 4 and from 4 to 9.
#guard mapPieces (fun i => ((i * i : Nat) : Fraction)) (fun i => ((10 + i : Nat) : Fraction)) 1 2 = [(4, 1, 4, 11), (9, 4, 9, 12)]
#guard mapPieces (fun i => ((i * i : Nat) : Fraction)) (fun i => ((10 + i : Nat) : Fraction)) 1 0 = []

/-! ## A height read at u² -/

/-- The height t·(top − t) from `left` to `right`. -/
private def bumpBetween {left right : Fraction} (top : Fraction) (nonneg : 0 ≤ left) (inOrder : left ≤ right) (below : right ≤ top) :
    RisingFalling left right where
  le := inOrder
  rising t _ := Bracket.ofRat t
  falling t _ := Bracket.ofRat (top - t)
  rising_nonneg t inside := fun _ => (by have := inside.1; constructive_linarith : 0 ≤ t)
  falling_nonneg t inside := fun _ => (by have := inside.2; constructive_linarith : 0 ≤ top - t)
  rises x y _ _ inOrder := fun _ => inOrder
  falls x y _ _ inOrder := fun _ => (by constructive_linarith : top - y ≤ top - x)

/-- u times the height t·(5 − t) at t = u², from 1 to 2. -/
private def pulledBack : RisingFalling (1 : Fraction) 2 :=
  powerPullback 1 (by decide) (by decide) (bumpBetween 5 (by decide) (by decide) (by decide))

-- 3/2 times 9/4, and 5 − 9/4. At 2: 2 times 4, and 1.
#guard (firstThree (pulledBack.rising (3 / 2) (by decide))).take 1 = [(27 / 8, 27 / 8)]
#guard (firstThree (pulledBack.falling (3 / 2) (by decide))).take 1 = [(11 / 4, 11 / 4)]
#guard (firstThree (pulledBack.rising 2 (by decide))).take 1 = [(8, 8)]
#guard (firstThree (pulledBack.falling 2 (by decide))).take 1 = [(1, 1)]

/-- u² times the height t·(9 − t) at t = u³, from 1 to 2. -/
private def pulledBackByCube : RisingFalling (1 : Fraction) 2 :=
  powerPullback 2 (by decide) (by decide) (bumpBetween 9 (by decide) (by decide) (by decide))

-- 9/4 times 27/8, and 9 − 27/8.
#guard (firstThree (pulledBackByCube.rising (3 / 2) (by decide))).take 1 = [(243 / 32, 243 / 32)]
#guard (firstThree (pulledBackByCube.falling (3 / 2) (by decide))).take 1 = [(45 / 8, 45 / 8)]

/-! ## In t -/

/-- t·e^(−t) from 1² to 2², as t^(3/2) times e^(−t)/t^(1/2). -/
private def lineTimesExp : RisingFalling ((1 : Fraction) ^ 2) (2 ^ 2) := tSide 3 1 (by decide) (by decide)

-- At 4: the root is first between 0 and 5, then 5/2, then from 5/4, and each end is cubed.
#guard firstThree (lineTimesExp.rising 4 (by decide)) = [(0, 125), (0, 125 / 8), (125 / 64, 125 / 8)]
-- One halving more: 15/8, whose square 225/64 is under 4, so the lower end moves up to its cube.
#guard (lineTimesExp.rising 4 (by decide)).lo 3 = 3375 / 512
-- At 9/4 the root is first between 0 and 13/4.
#guard (firstThree (lineTimesExp.rising (9 / 4) (by decide))).take 1 = [(0, 2197 / 64)]
-- Half of e^(−4), which is between 91/10000 and 92/10000.
#guard (lineTimesExp.falling 4 (by decide)).lo 12 < 92 / 10000 ∧ 91 / 10000 < (lineTimesExp.falling 4 (by decide)).hi 12
#guard (lineTimesExp.falling 4 (by decide)).hi 12 - (lineTimesExp.falling 4 (by decide)).lo 12 < 1 / 1000

/-- e^(−t)/t^(1/3) from 1³ to 2³, as t^(1/3) times e^(−t)/t^(2/3). -/
private def cubeRootParts : RisingFalling ((1 : Fraction) ^ 3) (2 ^ 3) := tSide 1 2 (by decide) (by decide)

-- The root of 8 is first between 0 and 9, then 9/2, then 9/4.
#guard firstThree (cubeRootParts.rising 8 (by decide)) = [(0, 9), (0, 9 / 2), (0, 9 / 4)]
-- At 27/8 the root is 3/2, so 4/9 of e^(−27/8), which is between 152/10000 and 153/10000.
#guard (cubeRootParts.falling (27 / 8) (by decide)).lo 10 < 153 / 10000 ∧ 152 / 10000 < (cubeRootParts.falling (27 / 8) (by decide)).hi 10
#guard (cubeRootParts.falling (27 / 8) (by decide)).hi 10 - (cubeRootParts.falling (27 / 8) (by decide)).lo 10 < 1 / 1000

/-- The area under t·e^(−t) from 1² to 2², which is 2·e^(−1) − 5·e^(−4). -/
private def areaToFour : Bracket Fraction := tArea 3 1 (α := 1) (β := 2) (by decide) (by decide)

-- One box 3 wide: 5³ for the rising part at 4, and at 1 four times 14833/40320, the first upper end of e^(−1). The four is one over
-- the root of 1, which starts between 0 and 2 and is held up to 1/4.
#guard areaToFour.hi 0 = 52975 / 96
-- The area is between 6441/10000 and 6442/10000.
#guard areaToFour.lo 14 < 6442 / 10000 ∧ 6441 / 10000 < areaToFour.hi 14
#guard 0 < areaToFour.lo 14 ∧ areaToFour.hi 14 < 3
