/-
  Tests of Lean_9_2_5_4_18__Gamma: antiderivatives to second order, the curve tⁿ·e^(−t), and Γ at whole numbers. How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallNumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma

open Moves Moves.Limits Moves.Limits.NumberCurves Moves.Limits.Gamma SmallBrackets SmallNumberCurves

/-! ## Bounds and antiderivatives -/

-- Between −2 and 2, t stays between −2 and 2, both ends counted, and not between −3/2 and 3/2.
example : BoundedBy (fun t : Fraction => t) (-2) 2 2 := fun t _ _ => by constructor <;> constructive_linarith
example : ¬ BoundedBy (fun t : Fraction => t) (-1) 2 (3 / 2) := fun h => absurd (h 2 (by decide) (by decide)).2 (by decide)
example : ¬ BoundedBy (fun t : Fraction => t) (-2) 1 (3 / 2) := fun h => absurd (h (-2) (by decide) (by decide)).1 (by decide)
-- t·(3 − t) is 0 at 0 and at 3, and goes over 2 in between. Turned over, it goes below −2.
example : ¬ BoundedBy (fun t : Fraction => t * (3 - t)) 0 3 2 := fun h => absurd (h (3 / 2) (by decide) (by decide)).2 (by decide)
example : ¬ BoundedBy (fun t : Fraction => t * (t - 3)) 0 3 2 := fun h => absurd (h (3 / 2) (by decide) (by decide)).1 (by decide)

-- t² rises like 2t: over a step d it rises by 2t·d and d² more.
example : CloseAntiderivative (fun t : Fraction => t * t) (fun t => 2 * t) 1 3 := ⟨1, by decide, fun x y _ inOrder _ => by
  have rise : y * y - x * x - 2 * x * (y - x) = 1 * (y - x) * (y - x) := by constructive_ring;
  have := OrderedFieldFacts.mul_nonneg (show 0 ≤ y - x by constructive_linarith) (show 0 ≤ y - x by constructive_linarith);
  dsimp only; rw [rise]; constructor <;> constructive_linarith⟩
/-- 0 from 0 to 1, and 7 on either side. -/
private def flatInside (t : Fraction) : Fraction := if t < 0 then 7 else if t ≤ 1 then 0 else 7

/-- 0 before 1, and 5 at 1 and past it. -/
private def fiveFromOne (t : Fraction) : Fraction := if t < 1 then 0 else 5

-- Between the ends only, and with the slope read at the left point of each pair: the 7s and the 5 at 1 do no harm.
example : CloseAntiderivative flatInside fiveFromOne 0 1 := ⟨0, by decide, fun x y first inOrder last => by
  have atRight : flatInside y = 0 := by
    unfold flatInside; rw [ite_eq_right (fun h => by constructive_linarith), ite_eq_left last];
  have atLeft : flatInside x = 0 := by
    unfold flatInside; rw [ite_eq_right (fun h => by constructive_linarith), ite_eq_left (by constructive_linarith)];
  have slope : fiveFromOne x * (y - x) = 0 := by
    unfold fiveFromOne; split;
    · constructive_ring
    · next late => rw [show y - x = 0 by constructive_linarith]; constructive_ring;
  rw [atRight, atLeft, slope]; constructor <;> constructive_linarith⟩

-- t doesn't rise like 0. For any M, over a step s of 1/(1 + M) it rises by s, and M·s² is only s − s².
example : ¬ CloseAntiderivative (fun t : Fraction => t) (fun _ => 0) 0 1 := fun ⟨M, positive, close⟩ => by
  have above : 0 < 1 + M := by constructive_linarith;
  have inverse := OrderedFieldFacts.mul_inv_cancel (1 + M) (OrderedFieldFacts.ne_of_gt above);
  have step := OrderedFieldFacts.inv_pos_of_pos above;
  generalize (1 + M)⁻¹ = s at inverse step;
  have short := OrderedFieldFacts.mul_nonneg positive (OrderedFieldFacts.le_of_lt step);
  have rise := (close 0 s (by decide) (OrderedFieldFacts.le_of_lt step) (by constructive_linarith)).1;
  have square := OrderedFieldFacts.mul_pos step step;
  have less : M * (s - 0) * (s - 0) = (1 + M) * s * s - s * s := by constructive_ring;
  dsimp only at rise; rw [less, inverse] at rise; constructive_linarith
-- And −t doesn't fall like 0.
example : ¬ CloseAntiderivative (fun t : Fraction => -t) (fun _ => 0) 0 1 := fun ⟨M, positive, close⟩ => by
  have above : 0 < 1 + M := by constructive_linarith;
  have inverse := OrderedFieldFacts.mul_inv_cancel (1 + M) (OrderedFieldFacts.ne_of_gt above);
  have step := OrderedFieldFacts.inv_pos_of_pos above;
  generalize (1 + M)⁻¹ = s at inverse step;
  have short := OrderedFieldFacts.mul_nonneg positive (OrderedFieldFacts.le_of_lt step);
  have rise := (close 0 s (by decide) (OrderedFieldFacts.le_of_lt step) (by constructive_linarith)).2;
  have square := OrderedFieldFacts.mul_pos step step;
  have less : M * (s - 0) * (s - 0) = (1 + M) * s * s - s * s := by constructive_ring;
  dsimp only at rise; rw [less, inverse] at rise; constructive_linarith

/-- 0 up to and at 1, and 1 past it. -/
private def jumpAfterOne (t : Fraction) : Fraction := if t ≤ 1 then 0 else 1

-- A jump in the middle can't be made up for: just past 1 the height is 1 and M·s² is again only s − s².
example : ¬ CloseAntiderivative jumpAfterOne (fun _ => 0) 0 2 := fun ⟨M, positive, close⟩ => by
  have above : 0 < 1 + M := by constructive_linarith;
  have inverse := OrderedFieldFacts.mul_inv_cancel (1 + M) (OrderedFieldFacts.ne_of_gt above);
  have step := OrderedFieldFacts.inv_pos_of_pos above;
  generalize (1 + M)⁻¹ = s at inverse step;
  have short := OrderedFieldFacts.mul_nonneg positive (OrderedFieldFacts.le_of_lt step);
  have rise := (close 1 (1 + s) (by decide) (by constructive_linarith) (by constructive_linarith)).1;
  have before : jumpAfterOne 1 = 0 := by decide;
  have after : jumpAfterOne (1 + s) = 1 := ite_eq_right (fun h => by constructive_linarith);
  have square := OrderedFieldFacts.mul_pos step step;
  have less : M * (1 + s - 1) * (1 + s - 1) = (1 + M) * s * s - s * s := by constructive_ring;
  dsimp only at rise; rw [before, after, less, inverse] at rise; constructive_linarith

-- The slope bound of tⁿ up to 3 is n·3ⁿ⁻¹.
#guard [0, 1, 2, 3].map (powSlope (3 : Fraction)) = [0, 1, 6, 27]
-- 3, then 3/2 and 1.
#guard [0, 1, 2].map (overOnePlus (3 : Fraction)) = [3, 3 / 2, 1]

/-! ## A number curve times a fraction curve -/

/-- `settledLine` times 4 − 2t, which stays within 6 between 2 and 5. Its slope bound is given as 3, where 2 would do. The heights of the
    line stay within 18. -/
private def lineTimesFactor : NumberCurve (2 : Fraction) 5 :=
  timesFraction settledLine (fun t => 4 - 2 * t) 3 6 18 (by decide) (by decide) (by decide)
    (fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith)
    (fun t _ _ => by dsimp only; constructor <;> constructive_linarith)
    fun
      | 0 => fun t _ _ => by show -18 ≤ 3 * t ∧ 3 * t ≤ 18; constructor <;> constructive_linarith
      | 1 => fun t _ _ => by show -18 ≤ 3 * t + 2 ∧ 3 * t + 2 ≤ 18; constructor <;> constructive_linarith
      | _ + 2 => fun t _ _ => by show -18 ≤ 3 * t + 3 ∧ 3 * t + 3 ≤ 18; constructor <;> constructive_linarith

-- At 4 the factor is −4 and the line reads 12, 14 and 15.
#guard [0, 1, 2].map (fun k => lineTimesFactor.approx k 4) = [-48, -56, -60]
-- 6 times the line's bound 4, and 18 times the factor's bound 3. The gaps, 4, 1 and 0, grow by 6.
#guard lineTimesFactor.slope = 78
#guard [0, 1, 2].map lineTimesFactor.gap = [24, 6, 0]

/-! ## tⁿ·e^(−t) -/

-- 1 and 1/2 times 5/3, and 1 and 1 times 11/4: a bound on every partial sum of e^(−t).
#guard [1 / 2, 1].map (negSumBound (α := Fraction)) = [11 / 6, 15 / 4]

/-- t²·e^(−t) between 0 and 1/2. -/
private def squareTimesExp : NumberCurve (0 : Fraction) (1 / 2) := gammaCurve 2 (1 / 2) (by decide)

-- At 1/2: 1/4 times 5/8 and times 29/48, the first sums of e^(−1/2).
#guard [0, 1].map (fun k => squareTimesExp.approx k (1 / 2)) = [5 / 32, 29 / 192]
-- 1/4 times 5/3 and 11/6 times 1. The gaps are 1/4 of those of e^(−t), 1/24 and 1/192.
#guard squareTimesExp.slope = 9 / 4
#guard [0, 1].map squareTimesExp.gap = [1 / 96, 1 / 768]

-- With one term of e^(−t) at t = 2, whose sums are 1, −1, 1 and −1/3: 1, then 2 − 1, then 4 and twice 1/3 − 2.
#guard [0, 1, 2].map (fun n => gammaAnti n 1 (2 : Fraction)) = [1, 1, 2 / 3]
#guard [0, 1].map (fun n => gammaAnti n 0 (2 : Fraction)) = [-1, -1]
-- At t = 3 the sums are 1, −2, 5/2, −2 and 11/8: 2, then 6 − 5/2, then 18 and twice 2 − 15/2, then 54 and three times 37/4 − 45/2.
#guard [0, 1, 2, 3].map (fun n => gammaAnti n 1 (3 : Fraction)) = [2, 7 / 2, 7, 57 / 4]

-- At X = 1/2 the far end is −1, −3/2 and −13/4 times e^(−1/2), which lies from 2329/3840 to 27949/46080 at step 0.
#guard [0, 1, 2].map (fun n => ((gammaEnd n (1 / 2 : Fraction)).lo 0, (gammaEnd n (1 / 2 : Fraction)).hi 0)) =
  [(-27949 / 46080, -2329 / 3840), (-27949 / 30720, -2329 / 2560), (-363337 / 184320, -30277 / 15360)]
-- At n = 3 it is −(1/8 + 3·13/4) = −79/8 times e^(−1/2).
#guard ((gammaEnd 3 (1 / 2 : Fraction)).lo 0, (gammaEnd 3 (1 / 2 : Fraction)).hi 0) = (-2207971 / 368640, -183991 / 30720)

/-! ## Γ at whole numbers -/

-- 2, then 2·2! + 2, 2·3! + 2·6 and 2·4! + 3·24.
#guard [0, 1, 2, 3].map (gammaConst (α := Fraction)) = [2, 6, 24, 120]

-- e^(−t) up to 1: 1 high at 0, with an error bar of 11/8 and a gap of 1/12.
#guard ((gammaArea 0 0).lo 0, (gammaArea 0 0).hi 0) = ((-11 / 24, 59 / 24) : Fraction × Fraction)
-- t·e^(−t) up to 1: 0 high at 0, with an error bar of 13/4, half of 11/4 + 15/4, and the same gap.
#guard ((gammaArea 1 0).lo 0, (gammaArea 1 0).hi 0) = ((-10 / 3, 10 / 3) : Fraction × Fraction)
-- e^(−t) up to 2: a box of 2, with a slope bound of 109/15 + 8/45 = 67/9 and a gap of 8/45, each times 2.
#guard ((gammaArea 0 1).lo 0, (gammaArea 0 1).hi 0) = ((-596 / 45, 776 / 45) : Fraction × Fraction)
-- What is missing past 1, 2 and 3 is at most twice 24, over 1, 2 and 3.
#guard [0, 1, 2].map (gammaOutward (α := Fraction) 2).tail = [48, 24, 16]
#guard [((0, 1) : Nat × Nat), (1, 0)].map (fun (n, j) => ((gammaOutward (α := Fraction) n).area j).lo 0) = [-596 / 45, -10 / 3]
-- So Γ(1) starts from the first area less 4 to that area plus 4, and Γ(2) with 12 for 4.
#guard ((gammaAtSucc 0).lo 0, (gammaAtSucc 0).hi 0) = ((-107 / 24, 155 / 24) : Fraction × Fraction)
#guard ((gammaAtSucc 1).lo 0, (gammaAtSucc 1).hi 0) = ((-46 / 3, 46 / 3) : Fraction × Fraction)
