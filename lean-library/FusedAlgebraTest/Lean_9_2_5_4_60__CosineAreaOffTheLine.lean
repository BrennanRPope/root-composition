/-
  Unit tests for 9.2.5.4.60, the pair of waves e^(tζ) + e^(−tζ): worked by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_60__CosineAreaOffTheLine

open Moves Moves.Limits SmallBrackets Moves.Limits.Bracket Moves.Limits.CosineAreaOffTheLine

-- ζ = 1, t = 1: e + 1/e = 3.0861…, and no imaginary part.
#guard closesBetween (waveRe (ofRat (1 : Fraction)) (ofRat 0) 1) 8 (30861 / 10000) (30862 / 10000)
#guard closesBetween (waveIm (ofRat (1 : Fraction)) (ofRat 0) 1) 8 (-1 / 100) (1 / 100)
-- ζ = i, t = 1: 2·cos 1 = 1.0806…. ζ = 1 + i: the imaginary part is (e − 1/e)·sin 1 = 1.9778…, not (e + 1/e)·sin 1.
#guard closesBetween (waveRe (ofRat (0 : Fraction)) (ofRat 1) 1) 8 (10806 / 10000) (10807 / 10000)
#guard closesBetween (waveIm (ofRat (1 : Fraction)) (ofRat 1) 1) 8 (19777 / 10000) (19779 / 10000)
-- For ζ = 1 the bound on the change is the first upper cut of 4·e² = 29.55…, and 1 more, so from 30.55 up. Its square root is
-- not taken, which is why it is well above the 2·e = 5.43… it stands for.
#guard 3055 / 100 ≤ twoWavesChangeBound (ofRat (1 : Fraction)) (ofRat 0) && twoWavesChangeBound (ofRat (1 : Fraction)) (ofRat 0) ≤ 35
