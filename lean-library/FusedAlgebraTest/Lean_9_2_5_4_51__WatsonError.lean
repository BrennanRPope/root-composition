/-
  Tests of Lean_9_2_5_4_51__WatsonError: areas kept under other areas, stretched shells, sums and multiples of heights, and an
  area out to both ends given by a few terms and an error. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallHeights
import FusedAlgebraTest.SmallShells
import FusedAlgebra.Foundations.Lean_9_2_5_4_51__WatsonError

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.GammaOfNumber
open Moves.Limits.GammaWithRate Moves.Limits.WatsonError
open Moves.Limits.WatsonError.LaplaceExpansionSetting SmallBrackets SmallHeights SmallShells

/-! ## Shells -/

/-- The height −1/2, which stays between −1 and 1. -/
private def underFlat : DominatedPieces flatShells where
  piece p q _ _ := ofRat (-(q - p) / 2)
  piece_join {x y z} _ _ _ := ⟨fun _ => (by constructive_linarith : -(z - x) / 2 ≤ -(y - x) / 2 + -(z - y) / 2),
    fun _ => (by constructive_linarith : -(y - x) / 2 + -(z - y) / 2 ≤ -(z - x) / 2)⟩
  above_neg p q _ inOrder := fun _ => (by constructive_linarith : -(q - p) ≤ -(q - p) / 2)
  below p q _ inOrder := fun _ => (by constructive_linarith : -(q - p) / 2 ≤ q - p)

-- −1/2 times the widths 0, 3/2 and 2, with the same amounts missing as for the height 1.
#guard [0, 1, 2].map (fun j => (underFlat.step j).lo 0) = [0, -3 / 4, -1]
#guard [0, 1, 2].map (fun j => (underFlat.outward.area j).hi 0) = [0, -3 / 4, -1]
#guard [0, 1, 2].map underFlat.outward.tail = [3, 3 / 2, 1]

/-- The flat shells read at 3 times each place, and taken 2 times, with 2 given by its bracket. -/
private def scaledFlat : ShellBounds Fraction :=
  Stretch.stretch flatShells (c := 3) (by decide) two ofRat_zero_le_two (fun p q _ _ => mul two (ofRat (3 * q - 3 * p)))
    (fun _ _ _ _ => equal_refl _)

-- A third of 1, 1/2 and 1/3, and of 1, 2 and 7/3. The bounds are 4 times 1 and 2, by the first upper end of 2.
#guard [0, 1, 2].map scaledFlat.inner = [1 / 3, 1 / 6, 1 / 9]
#guard [0, 1, 2].map scaledFlat.outer = [1 / 3, 2 / 3, 7 / 9]
#guard (scaledFlat.nearC, scaledFlat.farC) = (4, 8)
-- 2 times the width 3/2.
#guard ((scaledFlat.step 1).lo 2, (scaledFlat.step 1).hi 2) = (3, 3)

/-! ## Sums and multiples of heights -/

/-- The height t·(9 − t) from 1 to 5, times a number given by its bracket. -/
private def timesBump (number : Bracket Fraction) (nonneg : ofRat 0 ≤ number) : BoxHeights (1 : Fraction) 5 :=
  scaledHeights number nonneg (bumpBetween 9 (by decide) (by decide) (by decide))

/-- The floor and the ceiling from 2 to 4 at that step. -/
private def endsAt (heights : BoxHeights (1 : Fraction) 5) (m : Nat) : Fraction × Fraction := (heights.floor m 2 4, heights.ceiling m 2 4)

/-- 2 times it, and 1/2 times it. -/
private def bumpTwice : BoxHeights (1 : Fraction) 5 := timesBump two ofRat_zero_le_two
private def bumpByHalf : BoxHeights (1 : Fraction) 5 := timesBump half ofRat_zero_le_half

-- Between 10 and 28, times the ends 1 to 4, 3/2 to 3 and 2, and times 0 to 2, 0 to 1 and 1/2.
#guard ([0, 1, 2].map (endsAt bumpTwice), [0, 1, 2].map (endsAt bumpByHalf)) =
  ([(10, 112), (15, 84), (20, 56)], [(0, 56), (0, 28), (5, 14)])
-- The sum reads the pairs of steps (0, 0), (1, 0), (0, 1) and (0, 2).
#guard [0, 1, 2, 5].map (endsAt (addHeights bumpTwice bumpByHalf)) = [(10, 168), (15, 140), (10, 140), (15, 126)]
-- 36 and 9.
#guard ((addHeights bumpTwice bumpByHalf).height 3 (by decide)).lo 2 = 45
-- Turned round: the floor is minus the ceiling.
#guard endsAt (negHeights bumpTwice) 1 = (-84, -15)
#guard ((negHeights bumpTwice).height 3 (by decide)).lo 2 = -36
-- 3 times each, and with −3 the two ends change places.
#guard endsAt (scaleHeights 3 (by decide) bumpTwice) 1 = (45, 252)
#guard ((scaleHeights 3 (by decide) bumpTwice).height 3 (by decide)).lo 2 = 108
#guard [3, 0, -3].map (fun number => endsAt (smulHeights number bumpTwice) 1) = [(45, 252), (0, 0), (-252, -45)]
#guard [3, 0, -3].map (fun number => ((smulHeights number bumpTwice).height 3 (by decide)).lo 2) = [108, 0, -108]

/-! ## Within -/

-- 5 and 3 are within 2 of each other and not within 1, either way round.
example : Within (ofRat (5 : Fraction)) (ofRat 3) 2 :=
  ⟨fun _ => (by decide : (5 : Fraction) ≤ 3 + 2), fun _ => (by decide : (3 : Fraction) ≤ 5 + 2)⟩
example : ¬ Within (ofRat (5 : Fraction)) (ofRat 3) 1 := fun near => absurd (near.1 0) (by decide : ¬ (5 : Fraction) ≤ 3 + 1)
example : ¬ Within (ofRat (3 : Fraction)) (ofRat 5) 1 := fun near => absurd (near.2 0) (by decide : ¬ (5 : Fraction) ≤ 3 + 1)
-- Within the number 2, given by its bracket, and not within 1/2, whose upper end is 1 at step 1.
example : WithinNumber (ofRat (5 : Fraction)) (ofRat 3) two :=
  ⟨fun
    | 0 => (by decide : (5 : Fraction) ≤ 3 + 4)
    | 1 => (by decide : (5 : Fraction) ≤ 3 + 3)
    | _ + 2 => (by decide : (5 : Fraction) ≤ 3 + 2),
  fun
    | 0 => (by decide : (3 : Fraction) ≤ 5 + 4)
    | 1 => (by decide : (3 : Fraction) ≤ 5 + 3)
    | _ + 2 => (by decide : (3 : Fraction) ≤ 5 + 2)⟩
example : ¬ WithinNumber (ofRat (5 : Fraction)) (ofRat 3) half := fun near => absurd (near.1 1) (by decide : ¬ (5 : Fraction) ≤ 3 + 1)
example : ¬ WithinNumber (ofRat (3 : Fraction)) (ofRat 5) half := fun near => absurd (near.2 1) (by decide : ¬ (5 : Fraction) ≤ 3 + 1)

#guard [3, -3, 0].map (absValue (α := Fraction)) = [3, 3, 0]

/-! ## A curve on t > 0 -/

/-- The curve 1/t. -/
private def reciprocalCurve : HalfLineCurve Fraction where
  height t _ := mul (ofRat 1) (ofRat t⁻¹)
  box {p q} above inOrder := RisingFalling.toBoxHeights {
    le := inOrder
    rising := fun _ _ => ofRat 1
    falling := fun t _ => ofRat t⁻¹
    rising_nonneg := fun _ _ _ => (by decide : (0 : Fraction) ≤ 1)
    falling_nonneg := fun _ inside _ =>
      OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos (OrderedFieldFacts.lt_of_lt_of_le above inside.1))
    rises := fun _ _ _ _ _ => le_refl _
    falls := fun _ _ inside _ inOrder _ => OrderedFieldFacts.inv_le_inv_of_le (OrderedFieldFacts.lt_of_lt_of_le above inside.1) inOrder }
  box_height _ _ _ _ _ := equal_refl _

/-- From 2 to 5 with one box: 3 wide, at least 1/5 and at most 1/2 high. -/
private def reciprocalFromTwo : Bracket Fraction := reciprocalCurve.piece 2 5 (by decide) (by decide)
#guard (reciprocalFromTwo.lo 0, reciprocalFromTwo.hi 0) = (3 / 5, 3 / 2)

/-! ## A few terms and an error -/

/-- The terms 3·t·e^(−2t)/t and −5·t²·e^(−2t)/t, with the error 4·t³·e^(−2t)/t. -/
private def twoTerms : LaplaceExpansionSetting Fraction where
  L := ofRat 1
  σ := 1 / 2
  σ_pos := by decide
  σ_le _ := (by decide : (1 / 2 : Fraction) ≤ 1)
  x := 2
  x_pos := by decide
  a n := [3, -5].getD n 7
  N := 2
  K := 4
  K_nonneg := by decide

-- The powers are 1 + n.
#guard [0, 1, 2].map (fun n => (twoTerms.expo n).lo 0) = [1, 2, 3]
-- At 1 every power is 1, which leaves e^(−2), about 0.1353. At 2 the powers 1 and 2 give 2 and 4 times e^(−4)/2, about 0.0183 and 0.0366.
#guard ((twoTerms.rateHeight 1 1 (by decide)).lo 0, (twoTerms.rateHeight 1 1 (by decide)).hi 0) = ((exp (-2)).lo 0, (exp (-2)).hi 0)
#guard 17 / 1000 < (twoTerms.rateHeight 0 2 (by decide)).lo 7 ∧ (twoTerms.rateHeight 0 2 (by decide)).hi 7 < 19 / 1000
#guard 35 / 1000 < (twoTerms.rateHeight 1 2 (by decide)).lo 7 ∧ (twoTerms.rateHeight 1 2 (by decide)).hi 7 < 38 / 1000
-- Nothing, then 3 times it, then 5 times it less.
#guard (twoTerms.mainAt 1 (by decide) 0).lo 0 = 0
#guard 405 / 1000 < (twoTerms.mainAt 1 (by decide) 1).lo 2 ∧ (twoTerms.mainAt 1 (by decide) 1).hi 2 < 407 / 1000
#guard -272 / 1000 < (twoTerms.mainAt 1 (by decide) 2).lo 2 ∧ (twoTerms.mainAt 1 (by decide) 2).hi 2 < -270 / 1000
#guard 541 / 1000 < (twoTerms.errorAt 1 (by decide)).lo 2 ∧ (twoTerms.errorAt 1 (by decide)).hi 2 < 542 / 1000

-- At 2 the powers differ: 3·e^(−4) less 5·2·e^(−4), about −0.1282, and 4·2²·e^(−4), about 0.2930.
#guard -129 / 1000 < (twoTerms.mainAt 2 (by decide) 2).lo 5 ∧ (twoTerms.mainAt 2 (by decide) 2).hi 5 < -127 / 1000
#guard 292 / 1000 < (twoTerms.errorAt 2 (by decide)).lo 5 ∧ (twoTerms.errorAt 2 (by decide)).hi 5 < 294 / 1000

-- From 1/2 to 1 every power is at most 1, so one box is at most 2·e^(−1) high and 1/2 wide.
#guard (twoTerms.rateBox 1 (p := 1 / 2) (q := 1) (by decide) (by decide)).ceiling 0 (1 / 2) 1 = 2 * (exp (-1)).hi 0
#guard (twoTerms.ratePiece 1 (p := 1 / 2) (q := 1) (by decide) (by decide)).hi 0 = (exp (-1)).hi 0

-- From 1 to 2 one box is at most 2² high at the right end, times e^(−2) at the left end, and 1 wide.
#guard ((twoTerms.rateBox 1 (p := 1) (q := 2) (by decide) (by decide)).ceiling 0 1 2,
    (twoTerms.ratePiece 1 (p := 1) (q := 2) (by decide) (by decide)).hi 0) =
  ((powOfNumber (2 : Fraction) (by decide) (ofRat 2)).hi 0 * (exp (-2)).hi 0,
    (powOfNumber (2 : Fraction) (by decide) (ofRat 2)).hi 0 * (exp (-2)).hi 0)

/-- The terms' area from 1/2 to 1, and their boxes there. -/
private def termsPiece : Nat → Bracket Fraction := twoTerms.mainPiece (p := 1 / 2) (q := 1) (by decide) (by decide)
private def termsBoxes : Nat → BoxHeights (1 / 2 : Fraction) 1 := twoTerms.mainHeights (by decide) (by decide)

-- 3 times that at most, and then −5 times it at least.
#guard [0, 1, 2].map (fun k => ((termsPiece k).lo 0, (termsPiece k).hi 0)) =
  [(0, 0), (0, 3 * (exp (-1)).hi 0), (-5 * (exp (-1)).hi 0, 3 * (exp (-1)).hi 0)]
/-- The area under the power n + 1 from 1 to 2, where the powers differ. -/
private def pieceToTwo (n : Nat) : Bracket Fraction := twoTerms.ratePiece n (p := 1) (q := 2) (by decide) (by decide)

-- 3 times the first power's area less 5 times the second's.
#guard ((twoTerms.mainPiece (p := 1) (q := 2) (by decide) (by decide) 2).lo 0,
    (twoTerms.mainPiece (p := 1) (q := 2) (by decide) (by decide) 2).hi 0) =
  (3 * (pieceToTwo 0).lo 0 - 5 * (pieceToTwo 1).hi 0, 3 * (pieceToTwo 0).hi 0 - 5 * (pieceToTwo 1).lo 0)
-- From 1/2 to 1 again, the boxes are twice as high as the pieces there, since they are 1/2 wide.
#guard [0, 1, 2].map (fun k => ((termsBoxes k).floor 0 (1 / 2) 1, (termsBoxes k).ceiling 0 (1 / 2) 1)) =
  [(0, 0), (0, 6 * (exp (-1)).hi 0), (-10 * (exp (-1)).hi 0, 6 * (exp (-1)).hi 0)]

/-- The box of the power n + 1 from 1 to 2, and both terms' boxes there. -/
private def boxToTwo (n : Nat) : BoxHeights (1 : Fraction) 2 := twoTerms.rateBox n (by decide) (by decide)
private def termsToTwo : BoxHeights (1 : Fraction) 2 := twoTerms.mainHeights (by decide) (by decide) 2

#guard (termsToTwo.floor 0 1 2, termsToTwo.ceiling 0 1 2) =
  (3 * (boxToTwo 0).floor 0 1 2 - 5 * (boxToTwo 1).ceiling 0 1 2, 3 * (boxToTwo 0).ceiling 0 1 2 - 5 * (boxToTwo 1).floor 0 1 2)
-- A sum walks the pairs of steps (0, 0), (1, 0), (0, 1). The boxes before the second term move first, and their own sum then starts
-- with the empty one, so both terms still stand at step 0. At the third step the second term alone goes on to its step 1.
#guard [1, 2].map (fun k => (termsToTwo.floor k 1 2, termsToTwo.ceiling k 1 2)) = [0, 1].map fun step =>
  (3 * (boxToTwo 0).floor 0 1 2 - 5 * (boxToTwo 1).ceiling step 1 2, 3 * (boxToTwo 0).ceiling 0 1 2 - 5 * (boxToTwo 1).floor step 1 2)

/-- 2^(−n), by its first upper end. -/
private def firstEnd (n : Fraction) : Fraction := (powOfNumber (2 : Fraction) (by decide) (neg (ofRat n))).hi 0

-- Each end is over 2. The bounds are Γ's, 128 for a power at least 1/2, and 192 and 1920 for the powers 2 and 3.
#guard ([0, 1, 2].map (twoTerms.termShells 1).inner, [0, 1, 2].map (twoTerms.termShells 1).outer) =
  ([1 / 4, 1 / 8, 1 / 16], [1 / 2, 1, 3 / 2])
#guard ((twoTerms.termShells 1).nearC, (twoTerms.termShells 1).farC) = (firstEnd 2 * 128, firstEnd 2 * 192)
#guard (twoTerms.errorShells.nearC, twoTerms.errorShells.farC) = (4 * firstEnd 3 * 128, 4 * firstEnd 3 * 1920)
-- The error's piece from 1/2 to 1 with one box: 4 times e^(−1), as for the terms above.
#guard (twoTerms.errorShells.piece (1 / 2) 1 (by decide) (by decide)).hi 0 = 4 * (exp (-1)).hi 0

/-- The same terms from the power 2, given by its bracket. The number below it is 1. -/
private def fromTwo : LaplaceExpansionSetting Fraction :=
  { twoTerms with
    L := two
    σ := 1
    σ_pos := by decide
    σ_le := ofRat_one_le_two }

-- The whole number above it is 4: 32 and 32·6!, times the first upper end of 2^(−2), which isn't that of 2² here.
#guard ((fromTwo.termShells 0).nearC, (fromTwo.termShells 0).farC) =
  ((powOfNumber (2 : Fraction) (by decide) (neg two)).hi 0 * 32, (powOfNumber (2 : Fraction) (by decide) (neg two)).hi 0 * 23040)

-- For the power 1 it is 128 and 24, so 3 times 152, then 5 times 320 more, and 4 times 2048 more for the error.
#guard [0, 1, 2].map twoTerms.mainConst = [0, 456 * firstEnd 1, 456 * firstEnd 1 + 1600 * firstEnd 2]
#guard twoTerms.tailConst = 456 * firstEnd 1 + 1600 * firstEnd 2 + 8192 * firstEnd 3

/-! ## A curve that the terms give -/

/-- The two terms themselves, as a curve. -/
private def termsCurve : HalfLineCurve Fraction where
  height t above := twoTerms.mainAt t above 2
  box above inOrder := twoTerms.mainHeights above inOrder 2
  box_height above inOrder t inside aboveAt := twoTerms.mainHeights_height above inOrder t inside aboveAt 2

/-- The terms are within any error at least 0 of themselves. -/
private theorem hugs_termsCurve : twoTerms.Hugs termsCurve := fun _ above =>
  have error_nonneg := GammaTForm.zero_le_mul (fun _ => (by decide : (0 : Fraction) ≤ 4))
    (GammaTForm.zero_le_mul (expOfNumber_nonneg _) (rateFalling_nonneg twoTerms.x_pos above))
  ⟨GammaFractions.le_add_of_zero_le error_nonneg, GammaFractions.le_add_of_zero_le error_nonneg⟩

-- What is left between 1/2 and 1 is 0, first with 8·e^(−1) to each side.
#guard ((remainder hugs_termsCurve).piece (1 / 2) 1 (by decide) (by decide)).hi 0 = 8 * (exp (-1)).hi 0
#guard ((remainder hugs_termsCurve).piece (1 / 2) 1 (by decide) (by decide)).lo 0 = -8 * (exp (-1)).hi 0

-- One step out the ends are 1/8 and 1: one box 7/8 wide, 8·e^(−1/4) high at most for each term.
#guard ((curveStep (W := twoTerms) (F := termsCurve) 1).lo 0, (curveStep (W := twoTerms) (F := termsCurve) 1).hi 0) =
  (-35 * (exp (-1 / 4)).hi 0, 21 * (exp (-1 / 4)).hi 0)
#guard ((curveOutward hugs_termsCurve).area 1).hi 0 = 21 * (exp (-1 / 4)).hi 0
-- Twice the bound above, over 1, 2 and 3.
#guard [0, 1, 2].map (curveOutward hugs_termsCurve).tail = [2 * twoTerms.tailConst, twoTerms.tailConst, 2 / 3 * twoTerms.tailConst]

/-! ## A curve off its terms -/

section AnyField
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽] [OrderedFieldFacts.WholeNumbersUnbounded 𝔽]

/-- The terms and all of the error, as a curve. In any ordered field, so that Lean needn't work out fractions to match them. -/
private def termsAndError (terms : LaplaceExpansionSetting 𝔽) : HalfLineCurve 𝔽 where
  height t above := add (terms.mainAt t above terms.N) (terms.errorAt t above)
  box above inOrder := addHeights (terms.mainHeights above inOrder terms.N)
    (scaleHeights terms.K terms.K_nonneg (terms.rateBox terms.N above inOrder))
  box_height above inOrder t inside aboveAt :=
    add_congr (terms.mainHeights_height above inOrder t inside aboveAt terms.N) (equal_refl _)

/-- It is off its terms by the error, which is as far as the terms allow. -/
private theorem hugs_termsAndError (terms : LaplaceExpansionSetting 𝔽) : terms.Hugs (termsAndError terms) := fun _ above =>
  have error_nonneg := GammaTForm.zero_le_mul (fun _ => terms.K_nonneg)
    (GammaTForm.zero_le_mul (expOfNumber_nonneg _) (rateFalling_nonneg terms.x_pos above))
  ⟨le_refl _, le_trans (GammaFractions.le_add_of_zero_le error_nonneg) (GammaFractions.le_add_of_zero_le error_nonneg)⟩

end AnyField

-- What is left between 1/2 and 1: the curve from −5 to 3 + 4 times e^(−1), less the terms from −5 to 3 times it.
#guard ((remainder (hugs_termsAndError twoTerms)).piece (1 / 2) 1 (by decide) (by decide)).hi 0 = 12 * (exp (-1)).hi 0
#guard ((remainder (hugs_termsAndError twoTerms)).piece (1 / 2) 1 (by decide) (by decide)).lo 0 = -8 * (exp (-1)).hi 0

-- One step out the ends are 1/8 and 1: one box 7/8 wide, 8·e^(−1/4) high at most for each term, so −35, and 21 and 28 for the error.
#guard ((curveStep (W := twoTerms) (F := termsAndError twoTerms) 1).lo 0,
    (curveStep (W := twoTerms) (F := termsAndError twoTerms) 1).hi 0) =
  (-35 * (exp (-1 / 4)).hi 0, 49 * (exp (-1 / 4)).hi 0)

/-! ## Out to both ends -/

/-- The area under that term out to both ends, without its number a. -/
private def wholeTerm (n : Nat) : Bracket Fraction := (twoTerms.termShells n).outward.toInfinity

-- 3 times the first, less 5 times the second.
#guard [0, 1, 2].map (fun k => ((twoTerms.mainToInfinity k).lo 0, (twoTerms.mainToInfinity k).hi 0)) =
  [(0, 0), (3 * (wholeTerm 0).lo 0, 3 * (wholeTerm 0).hi 0),
    (3 * (wholeTerm 0).lo 0 - 5 * (wholeTerm 1).hi 0, 3 * (wholeTerm 0).hi 0 - 5 * (wholeTerm 1).lo 0)]
-- What is left of the curve is added to both terms.
#guard (settleValue hugs_termsCurve).hi 0 = (twoTerms.mainToInfinity 2).hi 0 + (remainder hugs_termsCurve).outward.toInfinity.hi 0
#guard (settleValue (hugs_termsAndError twoTerms)).hi 0 =
  (twoTerms.mainToInfinity 2).hi 0 + (remainder (hugs_termsAndError twoTerms)).outward.toInfinity.hi 0

/-- The same terms at the rate 1, where x^(−n) is exactly 1. -/
private def atRateOne : LaplaceExpansionSetting Fraction := { twoTerms with x := 1, x_pos := by decide }

/-- Γ(n) as the terms read it, with 1/2 as the number below n. -/
private def gammaFrom (n : Fraction) (above : 1 / 2 ≤ n) : Bracket Fraction := gammaOfNumber (ofRat n) (by decide) (fun _ => above)

-- 3·Γ(1) less 5·Γ(2), and 4·Γ(3).
#guard (atRateOne.mainValue.lo 0, atRateOne.mainValue.hi 0) =
  (3 * (gammaFrom 1 (by decide)).lo 0 - 5 * (gammaFrom 2 (by decide)).hi 0,
    3 * (gammaFrom 1 (by decide)).hi 0 - 5 * (gammaFrom 2 (by decide)).lo 0)
#guard atRateOne.errorValue.hi 0 = 4 * (gammaFrom 3 (by decide)).hi 0

/-- 2^(−n)·Γ(n), the same at the rate 2. -/
private def gammaOverPower (n : Fraction) (above : 1 / 2 ≤ n) : Bracket Fraction :=
  mul (powOfNumber 2 (by decide) (neg (ofRat n))) (gammaFrom n above)

-- Read at step 1, since at step 0 the power's bracket is the same for n and −n.
#guard twoTerms.mainValue.lo 1 = 3 * (gammaOverPower 1 (by decide)).lo 1 - 5 * (gammaOverPower 2 (by decide)).hi 1
#guard (twoTerms.errorValue.lo 1, twoTerms.errorValue.hi 1) =
  (4 * (gammaOverPower 3 (by decide)).lo 1, 4 * (gammaOverPower 3 (by decide)).hi 1)
