/-
  Small numbers given by shrinking brackets, for the tests of the number pages (9.2.5.4 and below). Each is exact by its
  third step, so every step can be worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4__Limits

namespace SmallBrackets

open Moves Moves.Limits

/-- The number q, first between two ends, then between two closer ones, and from step 2 on exactly q. -/
def closingOn (q low high closerLow closerHigh : Fraction)
    (inOrder : low ≤ closerLow ∧ closerLow ≤ q ∧ q ≤ closerHigh ∧ closerHigh ≤ high) :
    Bracket Fraction where
  lo
    | 0 => low
    | 1 => closerLow
    | _ => q
  hi
    | 0 => high
    | 1 => closerHigh
    | _ => q
  lo_le_hi
    | 0 => OrderedFieldFacts.le_trans (OrderedFieldFacts.le_trans inOrder.1 inOrder.2.1)
        (OrderedFieldFacts.le_trans inOrder.2.2.1 inOrder.2.2.2)
    | 1 => OrderedFieldFacts.le_trans inOrder.2.1 inOrder.2.2.1
    | _ + 2 => OrderedFieldFacts.le_refl
  lo_up
    | 0 => inOrder.1
    | 1 => inOrder.2.1
    | _ + 2 => OrderedFieldFacts.le_refl
  hi_down
    | 0 => inOrder.2.2.2
    | 1 => inOrder.2.2.1
    | _ + 2 => OrderedFieldFacts.le_refl
  narrows ε hε := ⟨2, by show q - q ≤ ε; constructive_linarith⟩

/-- The number q, first within 2, then within 1, and then exactly. -/
def closingEvenly (q : Fraction) : Bracket Fraction :=
  closingOn q (q - 2) (q + 2) (q - 1) (q + 1)
    ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩

/-- 2, both ends above 0: from 1 to 4, then from 3/2 to 3. -/
def two : Bracket Fraction := closingOn 2 1 4 (3 / 2) 3 (by decide)

/-- `two` is at least 0, which some definitions ask of their input. -/
theorem ofRat_zero_le_two : Bracket.ofRat (0 : Fraction) ≤ two
  | 0 => (by decide : (0 : Fraction) ≤ 4)
  | 1 => (by decide : (0 : Fraction) ≤ 3)
  | _ + 2 => (by decide : (0 : Fraction) ≤ 2)

/-- `two` is at least 1. -/
theorem ofRat_one_le_two : Bracket.ofRat (1 : Fraction) ≤ two
  | 0 => (by decide : (1 : Fraction) ≤ 4)
  | 1 => (by decide : (1 : Fraction) ≤ 3)
  | _ + 2 => (by decide : (1 : Fraction) ≤ 2)

/-- 5, both ends above 0: from 2 to 7, then from 4 to 6. -/
def five : Bracket Fraction := closingOn 5 2 7 4 6 (by decide)

/-- 1/2, with 0 between the ends at first: from −1 to 2, then from −1/2 to 1. -/
def half : Bracket Fraction := closingOn (1 / 2) (-1) 2 (-1 / 2) 1 (by decide)

/-- `half` is at least 0. -/
theorem ofRat_zero_le_half : Bracket.ofRat (0 : Fraction) ≤ half
  | 0 => (by decide : (0 : Fraction) ≤ 2)
  | 1 => (by decide : (0 : Fraction) ≤ 1)
  | _ + 2 => (by decide : (0 : Fraction) ≤ 1 / 2)

/-- 1/4, starting at exactly 0: from 0 to 1/2, and then exactly 1/4. -/
def quarter : Bracket Fraction := closingOn (1 / 4) 0 (1 / 2) (1 / 4) (1 / 4) (by decide)

/-- −3, both ends below 0: from −5 to −1, then from −4 to −2. -/
def minusThree : Bracket Fraction := closingOn (-3) (-5) (-1) (-4) (-2) (by decide)

/-- −5, both ends below 0: from −7 to −2, then from −6 to −4. -/
def minusFive : Bracket Fraction := closingOn (-5) (-7) (-2) (-6) (-4) (by decide)

/-- The two ends at the first three steps. -/
def firstThree (x : Bracket Fraction) : List (Fraction × Fraction) := [0, 1, 2].map fun n => (x.lo n, x.hi n)

/-- Both of step n's cuts lie between low and high. For numbers whose cuts are too long to write out. -/
def closesBetween (x : Bracket Fraction) (n : Nat) (low high : Fraction) : Bool := low ≤ x.lo n && x.hi n ≤ high

end SmallBrackets
