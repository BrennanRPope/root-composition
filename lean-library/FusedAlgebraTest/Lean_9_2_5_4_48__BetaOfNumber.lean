/-
  Tests of Lean_9_2_5_4_48__BetaOfNumber: the heights w^a·(1 + w)^(−(a + b))/w, the ends and bounds, and Beta at two numbers. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_48__BetaOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.GammaOfNumber
open Moves.Limits.BetaOfNumber

-- At 3 to the power 0 it is 1/3, and to the power 1/2 half of that.
#guard ((betaFalling (ofRat 0) (w := (3 : Fraction)) (by decide)).lo 0, (betaFalling (ofRat 0) (w := (3 : Fraction)) (by decide)).hi 0) =
  (1 / 3, 1 / 3)
#guard 16 / 100 < (betaFalling (ofRat (1 / 2)) (w := (3 : Fraction)) (by decide)).lo 7 ∧
  (betaFalling (ofRat (1 / 2)) (w := (3 : Fraction)) (by decide)).hi 7 < 17 / 100

/-- w^(1/2)·(1 + w)^(−1/2)/w from 2 to 5. -/
private def rootsOverWidth : RisingFalling (2 : Fraction) 5 :=
  betaShape (ofRat (1 / 2)) (ofRat (1 / 2)) (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2))
    (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2)) (by decide) (by decide)

-- At 4 the rising part is 2, and at 3 the falling part is 1/6, as above.
#guard 19 / 10 < (rootsOverWidth.rising 4 (by decide)).lo 6 ∧ (rootsOverWidth.rising 4 (by decide)).hi 6 < 21 / 10
#guard 16 / 100 < (rootsOverWidth.falling 3 (by decide)).lo 7 ∧ (rootsOverWidth.falling 3 (by decide)).hi 7 < 17 / 100

/-- The area under 1/w from 2 to 5, which is what is left when both powers are 0. -/
private def reciprocalArea : Bracket Fraction :=
  betaPiece (ofRat 0) (ofRat 0) (fun _ => OrderedFieldFacts.le_refl) (fun _ => OrderedFieldFacts.le_refl)
    (x := 2) (y := 5) (by decide) (by decide)

-- One box 3 wide: at least 1/5 high and at most 1/2.
#guard (reciprocalArea.lo 0, reciprocalArea.hi 0) = (3 / 5, 3 / 2)

#guard [0, 1, 2].map (doublingEnd (𝔽 := Fraction)) = [2, 4, 8]
-- 8·16/9, and 1·16·4.
#guard (betaFarConst 3 (3 : Fraction), betaFarConst 0 (1 / 2 : Fraction)) = (128 / 9, 64)

/-- The shells for B(2, 3/2), with 2 between 1 and 2 and 3/2 at least 1/2. -/
private def betaExample : ShellBounds Fraction :=
  betaShells (ofRat 2) (ofRat (3 / 2)) (σa := 1) (σb := 1 / 2) (K := 2) (by decide) (fun _ => (by decide : (1 : Fraction) ≤ 2)) (by decide)
    (fun _ => (by decide : (1 / 2 : Fraction) ≤ 3 / 2)) (fun _ => (by decide : (2 : Fraction) ≤ 2))

#guard [0, 1, 2].map betaExample.inner = [1 / 2, 1 / 4, 1 / 8]
#guard [0, 1, 2].map betaExample.outer = [2, 4, 8]
-- 32 over 1, and 4·16 times 4.
#guard (betaExample.nearC, betaExample.farC) = (32, 256)
-- The first step from 1/2 to 2 with one box 3/2 wide: at most 2² high, times the falling part at 1/2 to the power 2 + 3/2.
#guard (betaExample.piece (1 / 2) 2 (by decide) (by decide)).hi 0 =
  3 / 2 * ((powOfNumber (2 : Fraction) (by decide) (ofRat 2)).hi 0 *
    (betaFalling (ofRat (7 / 2)) (w := (1 / 2 : Fraction)) (by decide)).hi 0)

-- The area under w^1/w from 1/2 to 1 with one box: at most 1 at the right end, times 2 at the left end, 1/2 wide.
#guard (betaPiece (ofRat 1) (ofRat 0) (fun _ => (by decide : (0 : Fraction) ≤ 1)) (fun _ => OrderedFieldFacts.le_refl) (x := 1 / 2) (y := 1)
  (by decide) (by decide)).hi 0 = 1

-- B(1, 1): 32 is missing at first toward 0, and 2·16 outward.
#guard (betaOfNumber (ofRat 1) (ofRat 1) (σa := (1 : Fraction)) (σb := 1) (by decide) (fun _ => OrderedFieldFacts.le_refl) (by decide)
  (fun _ => OrderedFieldFacts.le_refl)).lo 0 = 0 - 64
-- B(2, 1), with 2 at least 2: 32/4 is missing at first toward 0, and 4·16 outward.
#guard (betaOfNumber (ofRat 2) (ofRat 1) (σa := (2 : Fraction)) (σb := 1) (by decide) (fun _ => OrderedFieldFacts.le_refl) (by decide)
  (fun _ => OrderedFieldFacts.le_refl)).lo 0 = 0 - 72
-- The upper end adds the first step from 1/2 to 2: one box 3/2 wide, at most 2² high, times the falling part to the power 2 + 1.
#guard (betaOfNumber (ofRat 2) (ofRat 1) (σa := (2 : Fraction)) (σb := 1) (by decide) (fun _ => OrderedFieldFacts.le_refl) (by decide)
  (fun _ => OrderedFieldFacts.le_refl)).hi 0 =
  3 / 2 * ((powOfNumber (2 : Fraction) (by decide) (ofRat 2)).hi 0 *
    (betaFalling (ofRat 3) (w := (1 / 2 : Fraction)) (by decide)).hi 0) + 72
