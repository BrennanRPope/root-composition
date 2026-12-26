/-
  Tests of Lean_9_2_5_4_1__ExpLogCos: exp, log(1 + x) and cos of a fraction, each as a number given by shrinking brackets.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos

open Moves Moves.Limits SmallBrackets

/-- The first four values of a run of fractions. -/
private def firstFour (a : Nat → Fraction) : List Fraction := [a 0, a 1, a 2, a 3]

/-! ## Shifting a number, and sums with turning signs -/

-- 2, from 1 to 4 and then from 3/2 to 3, shifted down by 3.
#guard firstThree (addRat (-3) two) = [(-2, 1), (-3 / 2, 0), (-1, -1)]

/-- 3, 2, 1, and then nothing. -/
private def threeTwoOne : Nat → Fraction
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _ => 0

-- The cuts of 3 − 2 + 1 are 0, 3, 1, 2, 2, 2: the even ones climb and the odd ones come down.
#guard firstThree (ofAlternating threeTwoOne
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => (by decide : (0 : Fraction) ≤ 0))
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => (by decide : (0 : Fraction) ≤ 0))
    (fun _ positive => ⟨3, OrderedFieldFacts.le_of_lt positive⟩)) = [(0, 3), (1, 2), (2, 2)]

/-- 1, 5, 3, 7, 4, 2, 1, and then nothing: from the fifth on, each is at most half the one before. -/
private def halvingFromTheFifth : Nat → Fraction
  | 0 => 1
  | 1 => 5
  | 2 => 3
  | 3 => 7
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | _ => 0

-- 1 − 5 + 3 − 7 = −8 is added exactly. The cuts after that are −8, −4, −6, −5, −5, −5.
#guard firstThree (ofAlternatingFrom halvingFromTheFifth 2
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => by
          rw [Nat.add_comm (2 * 2)]; exact (by decide : (0 : Fraction) ≤ 0))
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => by
          rw [Nat.add_comm (2 * 2), Nat.add_comm (2 * 2)]; exact (by decide : (0 : Fraction) * 2 ≤ 0))) =
  [(-8, -4), (-6, -5), (-5, -5)]

-- With nothing to add first, 4 − 2 + 1 has the cuts 0, 4, 2, 3, 3, 3.
#guard firstThree (ofAlternatingFrom (fun i => halvingFromTheFifth (i + 4)) 0
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => by
          rw [Nat.add_comm (2 * 0)]; exact (by decide : (0 : Fraction) ≤ 0))
    (fun | 0 => by decide | 1 => by decide | 2 => by decide | _ + 3 => by
          rw [Nat.add_comm (2 * 0), Nat.add_comm (2 * 0)]; exact (by decide : (0 : Fraction) * 2 ≤ 0))) =
  [(0, 4), (2, 3), (3, 3)]

/-! ## exp -/

-- The terms of exp 3 are 1, 3, 9/2 and 27/6. Below 0 the signs turn: 1, −2, 4/2 and −8/6.
#guard firstFour (expTerm 3) = [1, 3, 9 / 2, 9 / 2]
#guard firstFour (expTerm (-2)) = [1, -2, 2, -4 / 3]
#guard firstFour (expTerm 0) = [1, 0, 0, 0]
#guard firstFour (expSum 3) = [0, 1, 4, 17 / 2]
#guard firstFour (expSum (-2)) = [0, 1, -1, 1]

-- Twice the number, rounded up, and 2 more. Below 0 it is 2.
#guard [3, 3 / 4, 0, -5].map (expStart (α := Fraction)) = [8, 4, 2, 2]

-- exp 1 starts with four terms, 1 + 1 + 1/2 + 1/6 = 8/3. The upper end adds twice the next term, 1/24.
#guard firstThree (exp 1) = [(8 / 3, 11 / 4), (65 / 24, 109 / 40), (163 / 60, 979 / 360)]
-- exp (1/2) starts with three, 1 + 1/2 + 1/8 = 13/8, and the next one is 1/48.
#guard firstThree (exp (1 / 2)) = [(13 / 8, 5 / 3), (79 / 48, 317 / 192), (211 / 128, 1583 / 960)]
#guard firstThree (exp 0) = [(1, 1), (1, 1), (1, 1)]
-- exp (−1) starts with eight, 1 − 1 + 1/2 − 1/6 + … − 1/5040, and the ends are the cuts from there on.
#guard firstThree (exp (-1)) =
  [(1854 / 5040, 14833 / 40320), (133496 / 362880, 1334961 / 3628800), (14684570 / 39916800, 176214841 / 479001600)]
#guard ((exp (-1 / 2)).lo 0, (exp (-1 / 2)).hi 0) = ((2329 / 3840, 27949 / 46080) : Fraction × Fraction)
-- The two halves of exp, each asked by name. The second takes the number without its minus sign.
#guard firstThree (expOfNonneg (1 / 2) (by decide)) = [(13 / 8, 5 / 3), (79 / 48, 317 / 192), (211 / 128, 1583 / 960)]
#guard ((expOfNonpos (1 / 2) (by decide)).lo 0, (expOfNonpos (1 / 2) (by decide)).hi 0) =
  ((2329 / 3840, 27949 / 46080) : Fraction × Fraction)

/-! ## log(1 + x) -/

-- x, x²/2, x³/3 and x⁴/4, before the signs.
#guard firstFour (logTerm (1 / 2)) = [1 / 2, 1 / 8, 1 / 24, 1 / 64]
#guard firstFour (logTerm 3) = [3, 9 / 2, 9, 81 / 4]

-- log(3/2) is between 0 and 1/2, then between 1/2 − 1/8 and that plus 1/24. log 2 is 1 − 1/2 + 1/3 − 1/4 + …, and log 1 is 0.
#guard firstThree (logOnePlus (1 / 2) (by decide) (by decide)) = [(0, 1 / 2), (3 / 8, 5 / 12), (77 / 192, 391 / 960)]
#guard firstThree (logOnePlus 1 (by decide) (by decide)) = [(0, 1), (1 / 2, 5 / 6), (7 / 12, 47 / 60)]
#guard firstThree (logOnePlus 0 (by decide) (by decide)) = [(0, 0), (0, 0), (0, 0)]

/-! ## cos -/

-- t⁰/0!, t²/2!, t⁴/4! and t⁶/6!, before the signs. A minus sign on t is lost in the squares.
#guard firstFour (cosTerm 2) = [1, 2, 2 / 3, 4 / 45]
#guard firstFour (cosTerm (-2)) = [1, 2, 2 / 3, 4 / 45]
#guard firstFour (cosTerm 0) = [1, 0, 0, 0]

-- The square, rounded up.
#guard [2, -2, 3 / 2, 1 / 2, 0].map (cosStart (α := Fraction)) = [4, 4, 3, 1, 0]

-- cos 1 starts with two terms, 1 − 1/2, then adds 1/24, and so on. cos 0 has nothing to add first, so its first cut is empty.
#guard firstThree (cos 1) =
  [(1 / 2, 13 / 24), (389 / 720, 21785 / 40320), (1960649 / 3628800, 258805669 / 479001600)]
-- cos (3/2) starts with six, since 9/4 is rounded up to 3. The next one is 2187/8074035200.
#guard ((cos (3 / 2)).lo 0, (cos (3 / 2)).hi 0) = ((3245071 / 45875200, 81590669 / 1153433600) : Fraction × Fraction)
#guard ((cos (-1 / 2)).lo 0, (cos (-1 / 2)).hi 0) = ((7 / 8, 337 / 384) : Fraction × Fraction)
#guard firstThree (cos 0) = [(0, 1), (1, 1), (1, 1)]
