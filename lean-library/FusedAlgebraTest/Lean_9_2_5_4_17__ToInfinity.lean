/-
  Tests of Lean_9_2_5_4_17__ToInfinity: the walk through every pair of whole numbers, and areas out to farther and farther ends.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_17__ToInfinity

open Moves Moves.Limits Moves.Limits.ToInfinity SmallBrackets

/-! ## The walk -/

-- Down a diagonal the first number falls and the second rises. From the end of a diagonal it goes on to the start of the next.
#guard [(3, 0), (1, 2), (0, 3), (0, 0)].map diagonalStep = [(2, 1), (0, 3), (4, 0), (1, 0)]
#guard [0, 1, 2, 3, 4, 5, 6].map diagonalPair = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0)]

/-! ## The area out to infinity -/

/-- The areas 3, 5 and then 6 for good. What is missing is at most 4, then 1, then 0. -/
private def areasClosingOnSix : OutwardAreas Fraction where
  area
    | 0 => closingEvenly 3
    | 1 => closingEvenly 5
    | _ + 2 => closingEvenly 6
  tail
    | 0 => 4
    | 1 => 1
    | _ + 2 => 0
  tail_nonneg
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => (by decide : (0 : Fraction) ≤ 0)
  tail_small ε positive := ⟨2, OrderedFieldFacts.le_of_lt positive⟩
  settle :=
    have near {p q missing : Fraction} (h : p ≤ q + missing) :
        closingEvenly p ≤ Bracket.add (closingEvenly q) (Bracket.ofRat missing) := fun
      | 0 => (by constructive_linarith : p - 2 ≤ q + 2 + missing)
      | 1 => (by constructive_linarith : p - 1 ≤ q + 1 + missing)
      | _ + 2 => h
    fun
    | 0, 0, _ | 0, 1, _ | 1, 1, _ => ⟨near (by decide), near (by decide)⟩
    | 0, _ + 2, _ => ⟨near (p := 3) (q := 6) (missing := 4) (by decide), near (p := 6) (q := 3) (missing := 4) (by decide)⟩
    | 1, _ + 2, _ => ⟨near (p := 5) (q := 6) (missing := 1) (by decide), near (p := 6) (q := 5) (missing := 1) (by decide)⟩
    | _ + 2, _ + 2, _ => ⟨near (p := 6) (q := 6) (missing := 0) (by decide), near (p := 6) (q := 6) (missing := 0) (by decide)⟩
    | 1, 0, h => absurd h (by decide)
    | _ + 2, 0, h => absurd h (Nat.not_succ_le_zero _)
    | _ + 2, 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

-- The walk reads (area, step): the lower end less what is missing, 1 − 4, 3 − 1, 2 − 4, 4 − 0, 4 − 1 and 3 − 4.
#guard [0, 1, 2, 3, 4, 5].map areasClosingOnSix.cutLo = [-3, 2, -2, 4, 3, -1]
-- The upper end and what is missing: 5 + 4, 7 + 1, 4 + 4, 8 + 0, 6 + 1 and 3 + 4.
#guard [0, 1, 2, 3, 4, 5].map areasClosingOnSix.cutHi = [9, 8, 8, 8, 7, 7]
-- The best so far. Step 6 reads area 3 at step 0, up to 8 + 0, which doesn't undo 7. Step 12 of
-- the walk reaches area 2 at step 2, which is 6 with nothing missing.
#guard [0, 1, 2, 3, 4, 5, 6, 12].map areasClosingOnSix.toInfinity.lo = [-3, 2, 2, 4, 4, 4, 4, 6]
#guard [0, 1, 2, 3, 4, 5, 6, 12].map areasClosingOnSix.toInfinity.hi = [9, 8, 8, 8, 7, 7, 7, 6]

/-! ## e^(−t) -/

-- What is missing past 0, 1 and 2 is at most 2/(1 + j).
#guard [0, 1, 2].map (expNegTailBound (α := Fraction)) = [2, 1, 2 / 3]
-- The area from 0 out to 0 is 0. Out to 1 the first left sum is 1, the error bar 11/8 and the gap 1/12.
#guard firstThree (expNegArea (α := Fraction) 0) = [(0, 0), (0, 0), (0, 0)]
#guard ((expNegArea 1).lo 0, (expNegArea 1).hi 0) = ((-11 / 24, 59 / 24) : Fraction × Fraction)
-- Counted twice over, since two areas can each be off by that much.
#guard [0, 1, 2].map (expNegOutward (α := Fraction)).tail = [4, 2, 4 / 3]
-- Out to 2 the first left sum is 2, the error bar 2·67/9 and the gap 2·8/45.
#guard [0, 1, 2].map (fun j => ((expNegOutward (α := Fraction)).area j).hi 0) = [0, 59 / 24, 776 / 45]
