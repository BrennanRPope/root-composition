/-
  FusedAlgebra.Topics.Lean_2_2_4__CompoundingLimit: face power turns into temperature (tree 2.2.4)
  =================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/2__shapes/2_2_4__shape-dials/README.md.

  A face-power term (1 + y/a)^(β·a) becomes the temperature term e^(β·y) as the offset a grows. Here is that fact with its
  error, at every whole number of steps: for a step s between −1 and 1 and x = n·s,

      e^x·(1 − n·s²) ≤ (1 + s)ⁿ ≤ e^x.

  With x fixed the step is s = x/n, so n·s² = x²/n and the two sides close in. On the shape page n = β·a and s = y/a, so
  x = β·y.

  **The view.** The operation at dial 1 is stepping by s, n times: (1 + s)ⁿ − 1. Each step stays under the exponential's own
  step, 1 + s ≤ e^s, on both sides of zero. The upper bound is that, n times. The lower bound is the same fact for −s:
  (1 − s)ⁿ ≤ e^(−x), and (1 + s)ⁿ·(1 − s)ⁿ = (1 − s²)ⁿ ≥ 1 − n·s² (Bernoulli). Shape: a chain of chords under a curve,
  squeezed by its own mirror image.

  Known: (1 + x/n)ⁿ → e^x (Euler 1748), and these bounds are textbook. The Mathlib version in the page's folder is a limit
  over real numbers; this one names the error and works over the constructive reals.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber
import FusedAlgebra.Topics.Lean_0_9__FractionCore

namespace CompoundingLimit

open Lean.Grind CircleOp Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals
open Moves.Limits.PowerOfNumber
open OrderedFieldFacts (WholeNumbersUnbounded)

attribute [local instance] Semiring.natCast Ring.intCast

section
variable {R : Type} [CommRing R] (P : NonnegPart R)

theorem pow_nonneg {a : R} (h : P.nonneg a) : ∀ n : Nat, P.nonneg (a ^ n)
  | 0 => by rw [Semiring.pow_zero]; exact P.one
  | n + 1 => by rw [Semiring.pow_succ]; exact P.mul (pow_nonneg h n) h

/-- If 0 ≤ b ≤ a then bⁿ ≤ aⁿ, for any notion of not negative. -/
theorem pow_sub_pow_nonneg {a b : R} (hb : P.nonneg b) (h : P.nonneg (a - b)) : ∀ n : Nat, P.nonneg (a ^ n - b ^ n)
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, show (1 : R) - 1 = 0 by constructive_ring]; exact P.zero
  | n + 1 => by
    have ha : P.nonneg a := by have := P.add hb h; rwa [show b + (a - b) = a by constructive_ring] at this
    have := P.add (P.mul (pow_nonneg P ha n) h) (P.mul hb (pow_sub_pow_nonneg hb h n))
    rw [Semiring.pow_succ, Semiring.pow_succ]
    rwa [show a ^ n * (a - b) + b * (a ^ n - b ^ n) = a ^ n * a - b ^ n * b by constructive_ring] at this

/-- **The squeeze, in any ring with a notion of not negative.** Let E and E' be exponentials of a step and its mirror, E·E' = 1,
    with 1 + s ≤ E, 1 − s ≤ E', −1 ≤ s ≤ 1. Then (1 + s)ⁿ ≤ Eⁿ and Eⁿ·(1 − s²)ⁿ ≤ (1 + s)ⁿ. -/
theorem squeeze {s E E' : R} (hE : E * E' = 1) (h0 : P.nonneg E) (up : P.nonneg (E - (1 + s))) (dn : P.nonneg (E' - (1 - s)))
    (lo : P.nonneg (1 + s)) (hi : P.nonneg (1 - s)) (n : Nat) :
    P.nonneg (E ^ n - (1 + s) ^ n) ∧ P.nonneg ((1 + s) ^ n - E ^ n * (1 - s * s) ^ n) := by
  refine ⟨pow_sub_pow_nonneg P lo up n, ?_⟩
  have mulpow : ∀ (a b : R) (n : Nat), a ^ n * b ^ n = (a * b) ^ n := by
    intro a b n; induction n with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; constructive_ring
    | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ← ih]; constructive_ring
  have onepow : ∀ n : Nat, (1 : R) ^ n = 1 := by
    intro n; induction n with
    | zero => exact Semiring.pow_zero _
    | succ n ih => rw [Semiring.pow_succ, ih]; constructive_ring
  have := P.mul (P.mul (pow_nonneg P h0 n) (pow_nonneg P lo n)) (pow_sub_pow_nonneg P hi dn n)
  have e1 : E ^ n * E' ^ n = 1 := by rw [mulpow, hE, onepow]
  have e2 : (1 + s) ^ n * (1 - s) ^ n = (1 - s * s) ^ n := by
    rw [mulpow, show (1 + s) * (1 - s) = 1 - s * s by constructive_ring]
  rw [show (1 + s) ^ n - E ^ n * (1 - s * s) ^ n = E ^ n * (1 + s) ^ n * (E' ^ n - (1 - s) ^ n) by
    calc (1 + s) ^ n - E ^ n * (1 - s * s) ^ n = (E ^ n * E' ^ n) * (1 + s) ^ n - E ^ n * ((1 + s) ^ n * (1 - s) ^ n) := by
          rw [e1, e2]; constructive_ring
      _ = _ := by constructive_ring]
  exact this

end

section
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [WholeNumbersUnbounded α]

/-- "Not negative" of y − x and "x ≤ y" say the same about brackets. -/
theorem nonneg_sub_iff (x y : Bracket α) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.mk y - BracketConstructiveReal.mk x) ↔ x ≤ y := by
  constructor
  · rintro ⟨z, hz, h0⟩ n
    have e : z ≈ sub y x := BracketConstructiveReal.exact hz
    refine if h : x.lo n ≤ y.hi n then h else ?_
    have h := OrderedFieldFacts.lt_of_not_le h
    obtain ⟨m, hm⟩ := z.narrows ((x.lo n - y.hi n) * (1 / 2)) (OrderedFieldFacts.mul_pos (by constructive_linarith)
      (OrderedFieldFacts.one_div_pos (by constructive_linarith)))
    obtain ⟨p, hp, hq⟩ := shared_point_of_equal e (n + m)
    have h1 : z.lo m ≤ z.lo (n + m) := (holds_lo_later z (Nat.le_add_left m n)).1
    have h2 : x.lo n ≤ x.lo (n + m) := (holds_lo_later x (Nat.le_add_right n m)).1
    have h3 : p ≤ y.hi (n + m) + -x.lo (n + m) := hq.2
    have h4 := h0 m
    have h5 := hp.1
    have h6 : (y.neg).lo n ≤ (y.neg).lo (n + m) := (holds_lo_later y.neg (Nat.le_add_right n m)).1
    have h6 : -y.hi n ≤ -y.hi (n + m) := h6
    have h7 : (x.lo n - y.hi n) * (1 / 2) + (x.lo n - y.hi n) * (1 / 2) = x.lo n - y.hi n := by
      calc _ = (x.lo n - y.hi n) * (2 * (1 / 2)) := by constructive_ring
        _ = _ := by
          rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt (by constructive_linarith))]; constructive_ring
    constructive_linarith
  · intro h
    exact ⟨sub y x, rfl, fun n => by show 0 ≤ y.hi n + -x.lo n; have := h n; constructive_linarith⟩

/-- 1 + s ≤ e^s on both sides of zero. -/
theorem one_add_le_exp_both_sides (s : α) : ofRat (1 + s) ≤ exp s := by
  refine if h : 0 ≤ s then one_add_le_exp s h else ?_
  have h := OrderedFieldFacts.lt_of_not_le h
  have k := GammaStepOfNumber.one_sub_le_expOfNumber_neg (Z := ofRat (-s)) (fun _ => show (0 : α) ≤ -s by constructive_linarith)
  have e1 : sub (ofRat (1 : α)) (ofRat (-s)) ≈ ofRat (1 + s) :=
    equal_of_points fun n => ⟨_, _, sub_holds (ofRat_holds 1 n) (ofRat_holds (-s) n), ofRat_holds _ n, by constructive_ring⟩
  have e2 : neg (ofRat (-s)) ≈ ofRat s :=
    equal_of_points fun n => ⟨_, _, neg_holds (ofRat_holds (-s) n), ofRat_holds _ n, by constructive_ring⟩
  exact le_of_equal_le e1 (equal_trans (expOfNumber_congr e2) (expOfNumber_ofRat_equal s)) k

/-- e^(n·s) is e^s multiplied by itself n times. -/
theorem exp_natCast_mul (s : α) : ∀ n : Nat, (exp ((n : α) * s) : BracketConstructiveReal α) = (exp s : BracketConstructiveReal α) ^ n
  | 0 => by
    rw [Semiring.natCast_zero, Semiring.zero_mul, Semiring.pow_zero]
    exact BracketConstructiveReal.sound exp_zero_equal_one
  | n + 1 => by
    rw [Semiring.natCast_succ, show ((n : α) + 1) * s = n * s + s by constructive_ring, SeriesProduct.exp_add_equal_mul,
      exp_natCast_mul s n, Semiring.pow_succ]

theorem ofQ_pow (a : α) : ∀ n : Nat, BracketConstructiveReal.ofQ (a ^ n) = (BracketConstructiveReal.ofQ a) ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ, ← ofQ_pow a n]
    exact (BracketConstructiveReal.sound (mul_ofRat_equal (a ^ n) a)).symm

/-- **Compounding n times is within a factor 1 − n·s² of the exponential**: for −1 ≤ s ≤ 1,
    (1 + s)ⁿ ≤ e^(n·s) and e^(n·s)·(1 − n·s²) ≤ (1 + s)ⁿ.
    Plain words: interest added n times a year falls short of interest added all the time, by a share that shrinks like 1/n.
    Formal: inequalities between constructive reals, for every whole number n, with s in any ordered field whose whole numbers
    are unbounded. With s = x/n the factor is 1 − x²/n.
    Shape: a chain of chords under the exponential curve, squeezed by its mirror image. -/
theorem compounding_between {s : α} (h1 : -1 ≤ s) (h2 : s ≤ 1) (n : Nat) :
    ofRat ((1 + s) ^ n) ≤ exp ((n : α) * s) ∧
      mul (exp ((n : α) * s)) (ofRat (1 - n * (s * s))) ≤ ofRat ((1 + s) ^ n) := by
  have q : ∀ a b : α, BracketConstructiveReal.ofQ a - BracketConstructiveReal.ofQ b = BracketConstructiveReal.ofQ (a - b) := by
    intro a b
    exact BracketConstructiveReal.sound (equal_of_points fun n => ⟨_, _, sub_holds (ofRat_holds a n) (ofRat_holds b n), ofRat_holds _ n, rfl⟩)
  have qn : ∀ a : α, 0 ≤ a → (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ a) :=
    fun a h => ⟨ofRat a, rfl, fun _ => h⟩
  have p1 : (1 : BracketConstructiveReal α) + BracketConstructiveReal.ofQ s = BracketConstructiveReal.ofQ (1 + s) :=
    BracketConstructiveReal.sound (equal_of_points fun n => ⟨_, _, add_holds (ofRat_holds 1 n) (ofRat_holds s n), ofRat_holds _ n, rfl⟩)
  have p2 : (1 : BracketConstructiveReal α) - BracketConstructiveReal.ofQ s = BracketConstructiveReal.ofQ (1 + -s) :=
    (q 1 s).trans (by rw [show 1 - s = 1 + -s by constructive_ring])
  have p3 : (1 : BracketConstructiveReal α) - BracketConstructiveReal.ofQ s * BracketConstructiveReal.ofQ s =
      BracketConstructiveReal.ofQ (1 - s * s) := by
    rw [show BracketConstructiveReal.ofQ s * BracketConstructiveReal.ofQ s = BracketConstructiveReal.ofQ (s * s) from
      BracketConstructiveReal.sound (mul_ofRat_equal s s)]
    exact q 1 (s * s)
  have E0 : (NonnegPart.ofConstructiveReals (α := α)).nonneg (exp s : BracketConstructiveReal α) := by
    have := (nonneg_sub_iff _ _).2 (one_add_le_exp_both_sides s)
    have := NonnegPart.add _ this (qn (1 + s) (by constructive_linarith))
    rwa [show (exp s : BracketConstructiveReal α) - BracketConstructiveReal.mk (ofRat (1 + s)) + BracketConstructiveReal.ofQ (1 + s) =
      exp s by show _ - BracketConstructiveReal.ofQ (1 + s) + _ = _; constructive_ring] at this
  obtain ⟨u, l⟩ := squeeze (NonnegPart.ofConstructiveReals (α := α)) (s := BracketConstructiveReal.ofQ s)
    (SeriesProduct.exp_mul_exp_neg_equal_one s) E0
    (by rw [p1]; exact (nonneg_sub_iff _ _).2 (one_add_le_exp_both_sides s))
    (by rw [p2]; exact (nonneg_sub_iff _ _).2 (one_add_le_exp_both_sides (-s)))
    (by rw [p1]; exact qn _ (by constructive_linarith)) (by rw [p2]; exact qn _ (by constructive_linarith)) n
  rw [p1, ← ofQ_pow, ← exp_natCast_mul] at u l
  rw [p3, ← ofQ_pow] at l
  refine ⟨(nonneg_sub_iff _ _).1 u, (nonneg_sub_iff _ _).1 ?_⟩
  -- Bernoulli: 1 − n·s² ≤ (1 − s²)ⁿ
  have b := FractionCore.bernoulli (-(s * s)) (by
    have := OrderedFieldFacts.mul_nonneg (show 0 ≤ 1 + s by constructive_linarith) (show 0 ≤ 1 - s by constructive_linarith)
    rw [show (1 + s) * (1 - s) = 1 - s * s by constructive_ring] at this; constructive_linarith) n
  rw [show 1 + (n : α) * -(s * s) = 1 - n * (s * s) by constructive_ring, show 1 + -(s * s) = 1 - s * s by constructive_ring] at b
  have En : (NonnegPart.ofConstructiveReals (α := α)).nonneg (exp ((n : α) * s) : BracketConstructiveReal α) := by
    rw [exp_natCast_mul]; exact pow_nonneg _ E0 n
  have g := NonnegPart.add _ l (NonnegPart.mul _ En (qn ((1 - s * s) ^ n - (1 - n * (s * s))) (by constructive_linarith)))
  rw [← q] at g
  have fin : ∀ A E B C : BracketConstructiveReal α, A - E * B + E * (B - C) = A - E * C := by intro A E B C; constructive_ring
  rw [fin] at g
  exact g

end
end CompoundingLimit
