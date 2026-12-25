/-
  3.3.3.4.9 Height, not arc
  =========================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_9__height-not-arc/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. `LopsidedLog`: one lopsided tie, read a whole number of tilts away, by a log with a write order.
  B. `one_equation`: an order that never shows gives one equation for each question here.
  C. `height_not_arc`: so shares follow the height of a turning point, h(k + j) + h(k − j) = 2·h(j)·h(k). `doubled_tilt_is_a_square`: f(2k) = h(k)². `misses_never_add_up`: two tilts miss more than twice as often as one.

  Known: d'Alembert's functional equation; nonlinear rules signal (Gisin 1990; Simon, Bužek and Gisin 2001). See the page's Known vs new.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import CausalComposition.Topics.Lean_3_3_3_4_1__WriteOrder

namespace HeightNotArc

open Moves SwapTheReads WriteOrder

/-! ## A. The tie and its log -/

/-- **A log of one lopsided tie, asked k tilts away.** Reading A is far away: setting false asks "along" and leaves the strand here up (share `up`) or down; setting true asks "across" and leaves it one tilt to the right (share `right`) or one to the left.
Reading B is here, k tilts from up. The share of yes is f of the tilt between question and strand; a strand turned upside down swaps yes and no. -/
structure LopsidedLog (f : Int → Fraction) (up right : Fraction) (k : Int) where
  Start : Type
  writer : Writer Start
  runs : List Start
  some_run : runs ≠ []
  /-- the write order never shows -/
  hidden : OrderUnread writer runs
  upYes : (answers runs (fun s => writeAThenB writer s false false) true true : Fraction) = up * f k * runs.length
  downYes : (answers runs (fun s => writeAThenB writer s false false) false true : Fraction) = (1 - up) * (1 - f k) * runs.length
  rightYes : (answers runs (fun s => writeAThenB writer s true false) true true : Fraction) = right * f (k - 1) * runs.length
  leftYes : (answers runs (fun s => writeAThenB writer s true false) false true : Fraction) = (1 - right) * f (k + 1) * runs.length

/-- The height of a share: 1 for a sure yes, 0 for even, −1 for a sure no. -/
def height (f : Int → Fraction) (k : Int) : Fraction := 2 * f k - 1

/-! ## B. One equation for each question -/

/-- **One equation.** The share of yes here is the same whichever question was asked far away. In heights: `up` weighs the height at k, and `right` weighs the heights one tilt to either side. -/
theorem one_equation {f : Int → Fraction} {up right : Fraction} {k : Int} (l : LopsidedLog f up right k) :
    (2 * up - 1) * height f k = right * height f (k - 1) + (1 - right) * height f (k + 1) := by
  have same := (order_unread_gives_no_signal l.hidden).1 false true false true
  rw [countP_snd, countP_snd] at same
  have add : ∀ a b : Nat, ((a + b : Nat) : Fraction) = a + b := fun a b => by rw [← Fraction.intCast_natCast, Int.natCast_add, OrderedFieldFacts.intCast_add]; rfl
  have same := congrArg (Nat.cast : Nat → Fraction) same
  rw [add, add, l.upYes, l.downYes, l.rightYes, l.leftYes] at same
  have some_run : (l.runs.length : Fraction) ≠ 0 := fun h => l.some_run (List.eq_nil_of_length_eq_zero (Int.ofNat.inj (Fraction.intCast_inj h)))
  have zero : ((2 * up - 1) * height f k - (right * height f (k - 1) + (1 - right) * height f (k + 1))) * l.runs.length = 0 := by
    unfold height
    rw [show ((2 * up - 1) * (2 * f k - 1) - (right * (2 * f (k - 1) - 1) + (1 - right) * (2 * f (k + 1) - 1))) * (l.runs.length : Fraction) =
      2 * (((1 - up) * (1 - f k) * l.runs.length + up * f k * l.runs.length) - ((1 - right) * f (k + 1) * l.runs.length + right * f (k - 1) * l.runs.length)) by constructive_ring, same]
    constructive_ring
  exact OrderedFieldFacts.eq_of_sub_eq_zero ((OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero zero).resolve_right some_run)

/-! ## C. Height, not arc -/

variable {f : Int → Fraction} {up right : Fraction}

/-- **Height, not arc.**
Plain words: suppose the order of the two readings never shows, however far the question here is tilted. Then yes-shares don't fall off evenly with the tilt. They follow the height of a point turning on a circle.
Shape: turn a point by k + j and by k − j; the middle of the two heights is the height at k, shrunk by the height at j.
Formal: with f(0) = 1, f(−k) = f(k), f(1) neither 0 nor 1, and a `LopsidedLog` for every whole k, h = 2f − 1 satisfies h(k + j) + h(k − j) = 2·h(j)·h(k) for all whole k and j; and the two answers of "across" are fifty-fifty. -/
theorem height_not_arc (sure : f 0 = 1) (mirror : ∀ k, f (-k) = f k) (some_yes : f 1 ≠ 0) (some_no : f 1 ≠ 1) (log : ∀ k, LopsidedLog f up right k) :
    2 * right = 1 ∧ ∀ k j : Int, height f (k + j) + height f (k - j) = 2 * height f j * height f k := by
  have eqs := fun k => one_equation (log k)
  have h0 : height f 0 = 1 := by unfold height; rw [sure]; constructive_ring
  have mir : ∀ k, height f (-k) = height f k := fun k => by unfold height; rw [mirror]
  have e0 := eqs 0; have e1 := eqs 1; have e2 := eqs (-1)
  rw [show (0 : Int) - 1 = -1 from rfl, show (0 : Int) + 1 = 1 from rfl, h0, mir] at e0
  rw [show (1 : Int) - 1 = 0 from rfl, show (1 : Int) + 1 = 2 from rfl, h0] at e1
  rw [show (-1 : Int) - 1 = -2 from rfl, show (-1 : Int) + 1 = 0 from rfl, h0, mir, mir] at e2
  have weigh : 2 * up - 1 = height f 1 := by rw [← Fraction.mul_one (2 * up - 1), e0]; constructive_ring
  rw [weigh] at e1 e2
  have even : 2 * right - 1 = 0 := by
    have z : (2 * right - 1) * (1 - height f 2) = 0 := by
      rw [show (2 * right - 1) * (1 - height f 2) = (right * 1 + (1 - right) * height f 2) - (right * height f 2 + (1 - right) * 1) by constructive_ring, ← e1, ← e2]; constructive_ring
    refine (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z).resolve_right fun h => ?_
    have two : height f 2 = 1 := (OrderedFieldFacts.eq_of_sub_eq_zero h).symm
    have z' : 4 * f 1 * (1 - f 1) = 0 := by
      rw [show 4 * f 1 * (1 - f 1) = 1 - height f 1 * height f 1 by unfold height; constructive_ring, e1, two]; constructive_ring
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z' with z | z
    · exact some_yes ((OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z).resolve_left (by decide))
    · exact some_no (OrderedFieldFacts.eq_of_sub_eq_zero z).symm
  have half : 2 * right = 1 := OrderedFieldFacts.eq_of_sub_eq_zero even
  -- one tilt further and one tilt back
  have step : ∀ k, height f (k + 1) + height f (k - 1) = 2 * height f 1 * height f k := fun k => by
    rw [← weigh, Fraction.mul_assoc, eqs k, show 2 * (right * height f (k - 1) + (1 - right) * height f (k + 1)) = 2 * right * height f (k - 1) + (2 - 2 * right) * height f (k + 1) by constructive_ring, half]; constructive_ring
  have both : ∀ n : Nat, (∀ k, height f (k + n) + height f (k - n) = 2 * height f n * height f k) ∧ ∀ k, height f (k + (n + 1)) + height f (k - (n + 1)) = 2 * height f (n + 1) * height f k := fun n => by
    induction n with
    | zero => refine ⟨fun k => ?_, step⟩; rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, Int.sub_zero, h0]; constructive_ring
    | succ n ih =>
      refine ⟨ih.2, fun k => ?_⟩
      show height f (k + (n + 1 + 1)) + height f (k - (n + 1 + 1)) = 2 * height f (n + 1 + 1) * height f k
      have a := step (k + (n + 1)); have b := step (k - (n + 1)); have c := step (n + 1)
      rw [show k + ((n : Int) + 1) + 1 = k + (n + 1 + 1) by constructive_ring, show k + ((n : Int) + 1) - 1 = k + n by constructive_ring] at a
      rw [show k - ((n : Int) + 1) + 1 = k - n by constructive_ring, show k - ((n : Int) + 1) - 1 = k - (n + 1 + 1) by constructive_ring] at b
      rw [show ((n : Int) + 1) - 1 = n by constructive_ring] at c
      generalize height f (k + (n + 1 + 1)) = p at *; generalize height f (k - (n + 1 + 1)) = q at *; generalize height f (n + 1 + 1) = r at *
      rw [show p + q = (p + height f (k + n)) + (height f (k - n) + q) - (height f (k + n) + height f (k - n)) by constructive_ring, a, b, ih.1 k, ← Fraction.left_distrib, ih.2 k,
        show r = (r + height f n) - height f n by constructive_ring, c]
      constructive_ring
  refine ⟨half, fun k j => ?_⟩
  rcases Int.natAbs_eq j with e | e
  · rw [e]; exact (both _).1 k
  · rw [e, mir, ← (both _).1 k, Fraction.add_comm, Int.sub_neg]; rfl

/-- **The share at a doubled tilt is a square.** Formal: f(k + k) = h(k)². No square was put in. -/
theorem doubled_tilt_is_a_square (sure : f 0 = 1) (mirror : ∀ k, f (-k) = f k) (some_yes : f 1 ≠ 0) (some_no : f 1 ≠ 1) (log : ∀ k, LopsidedLog f up right k) (k : Int) :
    f (k + k) = height f k * height f k := by
  have h := (height_not_arc sure mirror some_yes some_no log).2 k k
  rw [Int.sub_self, show height f 0 = 1 by unfold height; rw [sure]; constructive_ring, show height f (k + k) = 2 * f (k + k) - 1 from rfl] at h
  have two : 2 * (f (k + k) - height f k * height f k) = 0 := by
    rw [show 2 * (f (k + k) - height f k * height f k) = (2 * f (k + k) - 1 + 1) - 2 * height f k * height f k by constructive_ring, h]; constructive_ring
  exact OrderedFieldFacts.eq_of_sub_eq_zero ((OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero two).resolve_left (by decide))

/-- **Misses never just add up.** For answers fixed ahead, two tilts miss at most twice as often as one. A hidden order makes them miss 4·f(1) times as often: 1 − f(2) = 4·f(1)·(1 − f(1)). That is more than twice whenever one tilt gets yes more than half the time. -/
theorem misses_never_add_up (sure : f 0 = 1) (mirror : ∀ k, f (-k) = f k) (some_yes : f 1 ≠ 0) (some_no : f 1 ≠ 1) (log : ∀ k, LopsidedLog f up right k) :
    1 - f 2 = 4 * f 1 * (1 - f 1) := by
  rw [show (2 : Int) = 1 + 1 from rfl, doubled_tilt_is_a_square sure mirror some_yes some_no log 1]; unfold height; constructive_ring

end HeightNotArc
