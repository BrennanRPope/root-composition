/-
  Tests of Lean_9_2_5_4_34__GammaStepOfNumber: t^s·e^(−t) without the 1/t, sums of brackets, and the gap in integrating by parts.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.GammaStepOfNumber SmallBrackets

/-! ## The heights -/

/-- t^(1/2)·e^(−t) from 3 to 5. -/
private def rootTimesExp : RisingFalling (3 : Fraction) 5 :=
  stepShape (ofRat (1 / 2)) (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2)) (by decide) (by decide)

-- At 4: 2, and e^(−4), which is between 183/10000 and 184/10000.
#guard 19 / 10 < (rootTimesExp.rising 4 (by decide)).lo 6 ∧ (rootTimesExp.rising 4 (by decide)).hi 6 < 21 / 10
#guard 183 / 10000 < (rootTimesExp.falling 4 (by decide)).lo 1 ∧ (rootTimesExp.falling 4 (by decide)).hi 1 < 184 / 10000

/-- The area under e^(−t) from 3 to 5, which is what is left at the power 0. -/
private def expFromThreeToFive : Bracket Fraction :=
  stepPiece (ofRat 0) (fun _ => OrderedFieldFacts.le_refl) (a := 3) (b := 5) (by decide) (by decide)

-- One box 2 wide: at least e^(−5) high and at most e^(−3), each read at its first step.
#guard (expFromThreeToFive.lo 0, expFromThreeToFive.hi 0) = (2 * (exp (-5)).lo 0, 2 * (exp (-3)).hi 0)

-- 3²·e^(−3) is about 0.4481.
#guard 447 / 1000 < (cornerTerm (ofRat (2 : Fraction)) (t := 3) (by decide)).lo 9 ∧
  (cornerTerm (ofRat (2 : Fraction)) (t := 3) (by decide)).hi 9 < 449 / 1000

/-! ## Sums and grids -/

-- Nothing, then 2, then −3 with it, then 2 again.
#guard [0, 1, 2, 3].map (fun k => firstThree (bsum (fun i => [two, minusThree].getD i two) k)) =
  [[(0, 0), (0, 0), (0, 0)], [(1, 4), (3 / 2, 3), (2, 2)], [(-4, 3), (-5 / 2, 1), (-1, -1)], [(-3, 7), (-1, 4), (1, 1)]]
#guard [0, 1, 3].map (gridAt (2 : Fraction) (3 / 4)) = [2, 11 / 4, 17 / 4]

/-! ## The gap in integrating by parts -/

/-- top·t²/2 − t³/3, which rises at the rate t·(top − t). -/
private def grown (top t : Fraction) : Fraction := top * t * t / 2 - t * t * t / 3

/-- From 1 to 3: the rising curve 6·(5t²/2 − t³/3), whose rate is 6 times t times 5 − t, and the falling curve
    12 − (2t² − t³/3), which drops at the rate 2t times (4 − t)/2. -/
private def risingAndFalling : ByPartsCurves (1 : Fraction) 3 :=
  -- Between x and y the growth is at least x·(top − y) times the distance, and at most y·(top − x) times it.
  have between (top x y : Fraction) (inOrder : x ≤ y) (short : y - x ≤ top) (nonneg : 0 ≤ top) :
      x * (top - y) * (y - x) ≤ grown top y - grown top x ∧ grown top y - grown top x ≤ y * (top - x) * (y - x) := by
    have square : 0 ≤ (y - x) * (y - x) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    have low := OrderedFieldFacts.mul_nonneg square (by constructive_linarith : 0 ≤ top / 2 - (y - x) / 3)
    have high := OrderedFieldFacts.mul_nonneg square (by constructive_linarith : 0 ≤ top / 2 + (y - x) / 3)
    have lowRoom : grown top y - grown top x - x * (top - y) * (y - x) = (y - x) * (y - x) * (top / 2 - (y - x) / 3) := by
      unfold grown; constructive_field
    have highRoom : y * (top - x) * (y - x) - (grown top y - grown top x) = (y - x) * (y - x) * (top / 2 + (y - x) / 3) := by
      unfold grown; constructive_field
    constructor <;> constructive_linarith
  have leByValues {x y : Bracket Fraction} (p q : Fraction) (left : ∀ n, x.Holds n p) (right : ∀ n, y.Holds n q) (inOrder : p ≤ q) :
      x ≤ y := fun n => OrderedFieldFacts.le_trans (left n).1 (OrderedFieldFacts.le_trans inOrder (right n).2)
  have short {x y : Fraction} (hx : 1 ≤ x ∧ x ≤ 3) (hy : 1 ≤ y ∧ y ≤ 3) : y - x ≤ 2 := by
    have := hx.1; have := hy.2; constructive_linarith
  { le := by decide
    scale := ofRat 6
    scale_nonneg := fun _ => (by decide : (0 : Fraction) ≤ 6)
    rising := fun t _ => ofRat (6 * grown 5 t)
    falling := fun t _ => ofRat (12 - grown 4 t)
    rate_rising := fun t _ => ofRat t
    rate_falling := fun t _ => ofRat (5 - t)
    drop_rising := fun t _ => ofRat (2 * t)
    drop_falling := fun t _ => ofRat ((4 - t) / 2)
    rising_nonneg := fun t inside _ => by
      show 0 ≤ 6 * grown 5 t
      have fromOne := (between 5 1 t inside.1 (by have := inside.2; constructive_linarith) (by decide)).1
      have grows : 0 ≤ 1 * (5 - t) * (t - 1) :=
        OrderedFieldFacts.mul_nonneg (by have := inside.2; constructive_linarith) (by have := inside.1; constructive_linarith)
      have atOne : 0 ≤ grown 5 1 := by decide
      constructive_linarith
    falling_nonneg := fun t inside _ => by
      show 0 ≤ 12 - grown 4 t
      have toThree := (between 4 t 3 inside.2 (by have := inside.1; constructive_linarith) (by decide)).1
      have grows : 0 ≤ t * (4 - 3) * (3 - t) :=
        OrderedFieldFacts.mul_nonneg (by have := inside.1; constructive_linarith) (by have := inside.2; constructive_linarith)
      have atThree : grown 4 3 = 9 := by decide
      constructive_linarith
    rate_rising_nonneg := fun t inside _ => (by have := inside.1; constructive_linarith : 0 ≤ t)
    rate_falling_nonneg := fun t inside _ => (by have := inside.2; constructive_linarith : 0 ≤ 5 - t)
    drop_rising_nonneg := fun t inside _ => (by have := inside.1; constructive_linarith : 0 ≤ 2 * t)
    drop_falling_nonneg := fun t inside _ => (by have := inside.2; constructive_linarith : 0 ≤ (4 - t) / 2)
    rate_rising_rises := fun _ _ _ _ inOrder _ => inOrder
    rate_falling_falls := fun x y _ _ inOrder _ => (by constructive_linarith : 5 - y ≤ 5 - x)
    drop_rising_rises := fun x y _ _ inOrder _ => (by constructive_linarith : 2 * x ≤ 2 * y)
    drop_falling_falls := fun x y _ _ inOrder _ => (by constructive_linarith : (4 - y) / 2 ≤ (4 - x) / 2)
    rise_between := fun x y hx hy inOrder =>
      have rate (p q : Fraction) (n : Nat) :
          (add (ofRat (6 * grown 5 x)) (mul (mul (ofRat 6) (mul (ofRat p) (ofRat q))) (ofRat (y - x)))).Holds n
            (6 * grown 5 x + 6 * (p * q) * (y - x)) :=
        add_holds (ofRat_holds _ n)
          (mul_holds (mul_holds (ofRat_holds _ n) (mul_holds (ofRat_holds _ n) (ofRat_holds _ n))) (ofRat_holds _ n))
      have := between 5 x y inOrder (by have := short hx hy; constructive_linarith) (by decide)
      ⟨leByValues _ _ (rate x (5 - y)) (ofRat_holds _) (by constructive_linarith),
        leByValues _ _ (ofRat_holds _) (rate y (5 - x)) (by constructive_linarith)⟩
    drop_between := fun x y hx hy inOrder =>
      have rate (p q : Fraction) (n : Nat) :
          (add (ofRat (12 - grown 4 y)) (mul (mul (ofRat p) (ofRat q)) (ofRat (y - x)))).Holds n (12 - grown 4 y + p * q * (y - x)) :=
        add_holds (ofRat_holds _ n) (mul_holds (mul_holds (ofRat_holds _ n) (ofRat_holds _ n)) (ofRat_holds _ n))
      have := between 4 x y inOrder (by have := short hx hy; constructive_linarith) (by decide)
      have halve (p q : Fraction) : 2 * p * (q / 2) = p * q := by constructive_field
      ⟨leByValues _ _ (rate (2 * x) ((4 - y) / 2)) (ofRat_holds _) (by rw [halve]; constructive_linarith),
        leByValues _ _ (ofRat_holds _) (rate (2 * y) ((4 - x) / 2)) (by rw [halve]; constructive_linarith)⟩ }

-- At 1, 3/2, 2, 5/2 and 3 the first is 13, 27, 44, 125/2 and 81, and the second 31/3, 69/8, 20/3, 113/24 and 3.
#guard ([1, 3 / 2, 2, 5 / 2, 3].map fun t => 6 * grown 5 t) = [13, 27, 44, 125 / 2, 81]
#guard ([1, 3 / 2, 2, 5 / 2, 3].map fun t => 12 - grown 4 t) = [31 / 3, 69 / 8, 20 / 3, 113 / 24, 3]

-- 44 times 20/3.
#guard (firstThree (risingAndFalling.cornerAt 2 (by decide))).take 1 = [(880 / 3, 880 / 3)]
-- 44·4·3/2 − 13·2·1, which is 238, and 6 times 2·4·31/3 − 1·3·20/3, which is 376.
#guard (firstThree (risingAndFalling.crossPair 1 2 (by decide) (by decide))).take 1 = [(614, 614)]
-- 81·6·1 − 44·4·1/2, which is 398, and 6 times 3·3·20/3 − 2·2·3, which is 288.
#guard (firstThree (risingAndFalling.crossPair 2 3 (by decide) (by decide))).take 1 = [(686, 686)]

-- Steps of 3/4 from 1, stopped at 3. The last two are 5/2 and 3: 81·6·3/4 − 125/2·5·1/2, and 6 times 3·5/2·113/24 − 5/2·2·3.
#guard [0, 1, 2, 3, 4].map (risingAndFalling.gridIn (3 / 4)) = [1, 7 / 4, 5 / 2, 3, 3]
#guard (firstThree (risingAndFalling.gridCross (w := 3 / 4) (by decide) 2)).take 1 = [(2641 / 8, 2641 / 8)]
-- The first two are 1 and 7/4: 1127/32·7/2·3/2 − 13·2·9/8, and 6 times 7/4·4·31/3 − 1·13/4·1471/192.
#guard (firstThree (risingAndFalling.gridCross (w := 3 / 4) (by decide) 0)).take 1 = [(1761 / 4, 1761 / 4)]

/-- The first curve times the rate of the second, from 1 to 2. -/
private def across : RisingFalling (1 : Fraction) 2 := risingAndFalling.acrossOn (by decide) (by decide) (by decide)

/-- The rate of the first curve times the second, from 1 to 2. -/
private def down : RisingFalling (1 : Fraction) 2 := risingAndFalling.downOn (by decide) (by decide) (by decide)

-- At 3/2: 27·3 and 5/4, and then 3/2 and 7/2·69/8.
#guard ((across.rising (3 / 2) (by decide)).lo 0, (across.falling (3 / 2) (by decide)).lo 0) = (81, 5 / 4)
#guard ((down.rising (3 / 2) (by decide)).lo 0, (down.falling (3 / 2) (by decide)).lo 0) = (3 / 2, 483 / 16)

-- From 1 to 2 with one box, the first area is between 13·2·1 and 44·4·3/2, and 6 times the second between 120 and 496. The corners
-- are 403/3 and 880/3, so 159 is added. The two ends are 614 apart, which is the cross pair above.
#guard ((risingAndFalling.gapOn (x := 1) (y := 2) (by decide) (by decide) (by decide)).lo 0,
  (risingAndFalling.gapOn (x := 1) (y := 2) (by decide) (by decide) (by decide)).hi 0) = (26 - 496 + 159, 264 - 120 + 159)

/-! ## t^s and e^(−t) -/

/-- t³ and e^(−t) from 3/2 to 5. -/
private def cubeAndExp : ByPartsCurves (3 / 2 : Fraction) 5 :=
  powerTimesExp (ofRat 3) (fun _ => (by decide : (0 : Fraction) ≤ 3)) (by decide) (by decide)

-- At 2: t³ is 8, rising at 3 times 8 times 1/2, and e^(−2) is about 0.1353, dropping at 1 times itself.
#guard cubeAndExp.scale.lo 0 = 3
#guard [cubeAndExp.rising 2 (by decide), cubeAndExp.rate_rising 2 (by decide)].all fun cube => 79 / 10 < cube.lo 9 ∧ cube.hi 9 < 81 / 10
#guard ((cubeAndExp.rate_falling 2 (by decide)).lo 0, (cubeAndExp.drop_rising 2 (by decide)).lo 0) = (1 / 2, 1)
#guard [cubeAndExp.falling 2 (by decide), cubeAndExp.drop_falling 2 (by decide)].all fun drop =>
  1353 / 10000 < drop.lo 1 ∧ drop.hi 1 < 1354 / 10000
