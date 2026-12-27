/-
  Tests of Lean_9_2_5_4_47__GammaWithRate: heights times a number, a height read at c·u, and Γ's area with e^(−c·t). How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallHeights
import FusedAlgebraTest.SmallShells
import FusedAlgebra.Foundations.Lean_9_2_5_4_47__GammaWithRate

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.GammaOfNumber
open Moves.Limits.GammaWithRate SmallBrackets SmallHeights SmallShells

/-! ## Heights times a number, and a height read at c·u -/

/-- 2, given by its bracket, times the height t·(9 − t) from 1 to 5. -/
private def twiceBump : BoxHeights (1 : Fraction) 5 :=
  scaledHeights two ofRat_zero_le_two
    (bumpBetween 9 (by decide) (by decide) (by decide))

-- From 2 to 4 the height is at least 2·5 and at most 4·7, times the ends 1 to 4, 3/2 to 3, and 2.
#guard [0, 1, 2].map (fun m => (twiceBump.floor m 2 4, twiceBump.ceiling m 2 4)) = [(10, 112), (15, 84), (20, 56)]
#guard ((twiceBump.height 3 (by decide)).lo 2, (twiceBump.height 3 (by decide)).hi 2) = (36, 36)

/-- 1/2, whose bracket starts at −1, times the same height. The floor starts at 0 and not below it. -/
private def halfBump : BoxHeights (1 : Fraction) 5 :=
  scaledHeights half ofRat_zero_le_half
    (bumpBetween 9 (by decide) (by decide) (by decide))

#guard [0, 1, 2].map (fun m => (halfBump.floor m 2 4, halfBump.ceiling m 2 4)) = [(0, 56), (0, 28), (5, 14)]

/-- 2 times the flat height 5, each given by its bracket. -/
private def twiceFive : BoxHeights (1 : Fraction) 5 :=
  scaledHeights two ofRat_zero_le_two
    { le := by decide
      rising := fun _ _ => five
      falling := fun _ _ => ofRat 1
      rising_nonneg := fun _ _ => fun | 0 => (by decide : (0 : Fraction) ≤ 7) | 1 => (by decide : (0 : Fraction) ≤ 6)
                                      | _ + 2 => (by decide : (0 : Fraction) ≤ 5)
      falling_nonneg := fun _ _ _ => (by decide : (0 : Fraction) ≤ 1)
      rises := fun _ _ _ _ _ => le_refl _
      falls := fun _ _ _ _ _ => le_refl _ }

-- Both are read at the same step: 1·2 and 4·7, then 3/2·4 and 3·6, then 2·5.
#guard [0, 1, 2].map (fun m => (twiceFive.floor m 2 4, twiceFive.ceiling m 2 4)) = [(2, 28), (6, 18), (10, 10)]

/-- The height t·(9 − t) at t = 3u, for u from 1 to 2. -/
private def bumpAtThree : RisingFalling (1 : Fraction) 2 :=
  linearPullback (c := 3) (by decide) (by decide) (bumpBetween 9 (by decide) (by decide) (by decide))

#guard ((bumpAtThree.rising (3 / 2) (by decide)).lo 0, (bumpAtThree.falling (3 / 2) (by decide)).lo 0) = (9 / 2, 9 / 2)
#guard ((bumpAtThree.rising 2 (by decide)).lo 0, (bumpAtThree.falling 2 (by decide)).lo 0) = (6, 3)

/-- The flat areas closing in on 3, times 2. -/
private def twiceFlat : ToInfinity.OutwardAreas Fraction :=
  scaledOutward two ofRat_zero_le_two
    flatShells.outward (fun j => mul two (flatShells.outward.area j)) (fun _ => equal_refl _)

-- The upper end 4 times 3, 3/2 and 1. The area at step 1 is 2 times 3/2.
#guard [0, 1, 2].map twiceFlat.tail = [12, 6, 4]
#guard ((twiceFlat.area 1).lo 2, (twiceFlat.area 1).hi 2) = (3, 3)

/-! ## Γ's area with a rate -/

-- 2/3 of e^(−3).
#guard ((rateFalling 2 (3 / 2 : Fraction)).lo 0, (rateFalling 2 (3 / 2 : Fraction)).hi 0) =
  (2 / 3 * (exp (-3)).lo 0, 2 / 3 * (exp (-3)).hi 0)

/-- t^(1/2)·e^(−2t)/t from 3 to 5. -/
private def rootWithRate : RisingFalling (3 : Fraction) 5 :=
  gammaRateShape (ofRat (1 / 2)) (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2)) (c := 2) (by decide) (by decide) (by decide)

-- At 4: 2, and a quarter of e^(−8).
#guard 19 / 10 < (rootWithRate.rising 4 (by decide)).lo 6 ∧ (rootWithRate.rising 4 (by decide)).hi 6 < 21 / 10
#guard (rootWithRate.falling 4 (by decide)).hi 0 = 1 / 4 * (exp (-8)).hi 0

/-- The area under e^(−2t)/t from 3 to 5, which is what is left at the power 0. -/
private def powerZeroWithRate : Bracket Fraction :=
  gammaRatePiece (ofRat 0) (fun _ => OrderedFieldFacts.le_refl) (c := 2) (by decide) (a := 3) (b := 5) (by decide) (by decide)

-- One box 2 wide: at least e^(−10)/5 high and at most e^(−6)/3.
#guard (powerZeroWithRate.lo 0, powerZeroWithRate.hi 0) = (2 / 5 * (exp (-10)).lo 0, 2 / 3 * (exp (-6)).hi 0)

-- 4^(1/2) over 4.
#guard 48 / 100 < (rateConst (ofRat (1 / 2)) (c := (4 : Fraction)) (by decide)).lo 6 ∧
  (rateConst (ofRat (1 / 2)) (c := (4 : Fraction)) (by decide)).hi 6 < 52 / 100

/-- The steps toward the area under t²·e^(−2t)/t, each end over 2. -/
private def rateTwoStep (j : Nat) : Bracket Fraction :=
  gammaRateStep (ofRat 2) (σ := 1) (by decide) (fun _ => (by decide : (1 : Fraction) ≤ 2)) (c := 2) (by decide) j

-- At step 1 from 1/8 to 1, where the power is at most 1: one box 7/8 wide and at most 8·e^(−1/4) high.
#guard (rateTwoStep 1).hi 0 = 7 * (exp (-1 / 4)).hi 0

-- What is missing at first is 32 and 192, as for Γ(2), times 2^(−2)'s first upper end.
#guard (gammaRateOfNumber (ofRat 2) (σ := 1) (by decide) (fun _ => (by decide : (1 : Fraction) ≤ 2)) (c := 2) (by decide)).lo 0 =
  0 - 224 * (powOfNumber (2 : Fraction) (by decide) (neg (ofRat 2))).hi 0
-- The upper end reads the first step too, from 1/4 to 1/2.
#guard (gammaRateOfNumber (ofRat 2) (σ := 1) (by decide) (fun _ => (by decide : (1 : Fraction) ≤ 2)) (c := 2) (by decide)).hi 0 =
  (rateTwoStep 0).hi 0 + 224 * (powOfNumber (2 : Fraction) (by decide) (neg (ofRat 2))).hi 0
-- With 2 given by its bracket, the first upper ends of 2^(−2) and 2² differ. The whole number above is 4 now: 32 and 32·6!.
#guard (gammaRateOfNumber two (σ := 1) (by decide) ofRat_one_le_two (c := 2) (by decide)).lo 0 =
  0 - 23072 * (powOfNumber (2 : Fraction) (by decide) (neg two)).hi 0
