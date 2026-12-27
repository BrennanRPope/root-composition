/-
  Tests of Lean_9_2_5_4_10__CosOfNumber: cos and sin of a number that is itself given by shrinking brackets. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_10__CosOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.Trig Moves.Limits.CosOfNumber SmallBrackets

-- cos 2 to five terms is 1 − 2 + 2/3, with every other term nothing, and sin 2 to four is 2 − 4/3.
#guard [0, 1, 3, 5].map (seriesAt cw (2 : Fraction)) = [0, 1, -1, -1 / 3]
#guard [0, 1, 2, 4].map (seriesAt sw (2 : Fraction)) = [0, 0, 2, 2 / 3]

-- The sizes of the two first ends, added up.
#guard [two, half, minusThree].map cutBound = [5, 3, 6]

/-! Every end is the series at the lower end, less or plus two things: twice the next term at the bound, and the width of the
bracket times a ceiling for exp at the bound. For 1/4 the bound is 1/2, where exp starts with three terms: the next one is 1/48
and the ceiling is 13/8 + 1/24 = 5/3. So the first ends are 1/24 + 5/3·1/2 = 7/8 to each side. One step on, the width is 0 and
twice the next term is 1/192. -/

-- cos: 1, and then 1 − 1/32 = 31/32.
#guard [trigLo cw quarter 0, trigHi cw quarter 0] = [1 / 8, 15 / 8]
#guard [trigLo cw quarter 1, trigHi cw quarter 1] = [31 / 32 - 1 / 192, 31 / 32 + 1 / 192]
-- The step after that adds 1/(256·24), and twice the next term is 1/1920.
#guard [trigLo cw quarter 2, trigHi cw quarter 2] = [31 / 32 + 1 / 6144 - 1 / 1920, 31 / 32 + 1 / 6144 + 1 / 1920]
-- sin: 0, and then 1/4 − 1/384 = 95/384.
#guard [trigLo sw quarter 0, trigHi sw quarter 0] = [-7 / 8, 7 / 8]
#guard [trigLo sw quarter 1, trigHi sw quarter 1] = [95 / 384 - 1 / 192, 95 / 384 + 1 / 192]

#guard firstThree (trigOfNumber cw neg_one_le_cw_and_le_one quarter) =
  [(1 / 8, 15 / 8), (185 / 192, 187 / 192), (31 / 32 + 1 / 6144 - 1 / 1920, 31 / 32 + 1 / 6144 + 1 / 1920)]
#guard (firstThree (cosOfNumber quarter)).take 2 = [(1 / 8, 15 / 8), (185 / 192, 187 / 192)]
#guard (firstThree (sinOfNumber quarter)).take 2 = [(-7 / 8, 7 / 8), (31 / 128, 97 / 384)]
-- 1 as a fraction has zero width. The bound is 2, exp 2 starts with six terms, and twice its next one, 4/45, is 8/45.
#guard ((cosOfNumber (ofRat 1)).lo 0, (cosOfNumber (ofRat 1)).hi 0) = ((13 / 24 - 8 / 45, 13 / 24 + 8 / 45) : Fraction × Fraction)
#guard ((sinOfNumber (ofRat 1)).lo 0, (sinOfNumber (ofRat 1)).hi 0) = ((101 / 120 - 8 / 45, 101 / 120 + 8 / 45) : Fraction × Fraction)
#guard firstThree (cosOfNumber (ofRat 0)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (sinOfNumber (ofRat 0)) = [(0, 0), (0, 0), (0, 0)]
