import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Topics.Lean_0_1_6__OsgoodInverse
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.9.2 Continued fractions: exact numbers you can compare and stream
  ===================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/0_9_2__continued-fractions/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no use of the axiom of choice. Values live in any ordered
  field; the terms are whole numbers.

  The question this page asks: can continued fractions serve as the numbering system itself, a way to write and
  compare exact numbers without decimal expansions, and does the operation stream through them term by term?

  `cfv a r` is the value of [a; r₁, r₂, ...] = a + 1/(r₁ + 1/(r₂ + ...)). A tail is `good` when every term is at
  least 1 and the last at least 2 (the canonical form).

    A. The shift is free. Raising the first term by one adds 1 (`shift_bumps`): on dial 1 the slope 1 + a is a's
       expansion with its first term raised. Every dial reads as dial 1, k·(a ∘ₖ b) = (k·a) ∘₁ (k·b)
       (`dial_reads_one`), so writing each element by k·a makes the shift free on any dial.
    B. Comparing term by term. A good tail is above 1 (`tail_gt_one`), so [a; r] sits in [a, a + 1) (`at_least`,
       `below_next`) and the first terms decide when they differ (`first_term_decides`). When they agree, the larger
       tail gives the smaller number (`inv_flip`), an empty tail counting as infinite. Together: `compare_rule`.
    C. Euclid. Every fraction p/q has a finite expansion, its Euclid quotients (`euclid_value`), in canonical form
       (`euclid_good`, `euclid_tail_good`), and two fractions compare by those terms alone (`fractions_compare`).
    D. Composing as a stream (Gosper 1972). With x = p/q and y = r/s a state is eight numbers,
       z = (a·pr + b·ps + c·qr + d·qs)/(e·pr + f·ps + g·qr + h·qs). The operation starts at (k, 1, 1, 0 | 0, 0, 0, 1)
       (`start_is_op`). Reading a term of x or y and writing a term of z are each a fixed linear move on the eight
       numbers that keeps the value (`read_x`, `read_y`, `write_z`), and an input that ends keeps only its far corners
       (`x_ends`). So a ∘ₖ b's terms come out while a's and b's terms go in, with no decimals. When a term is safe to
       write (all corners agree) is the algorithm's rule, run in checks.py, not proved here.
    E. Square roots. In ℚ(√w, √v) the operation's coefficients are (`compose_coeffs`); two numbers of one class ℚ(√w)
       compose inside it (`same_class`), a fraction keeps a number's class (`fraction_keeps_class`), and two numbers
       of different classes land in a quadratic field only when both slopes are pure roots, the classes then
       multiplying (`pure_roots`, the "only when" being field theory, checked). Repeating expansions are exactly the
       quadratic numbers (Lagrange, known, cited). `stall_example`: two endless expansions can compose to a fraction,
       which a stream can never finish writing.

  Known vs new: continued fractions, Euclid's algorithm, the comparison rule and convergents (Euclid; Euler 1737;
  Lagrange 1770; Khinchin, Continued Fractions, 1935/1964); Gosper's algorithm (HAKMEM item 101, 1972); periodic
  expansions are quadratic irrationals (Euler, Lagrange 1770). Ours: the reading in the theory (the shift a ↦ 1 + k·a
  is a bump of the first term; the operation's tensor; which composites repeat, tied to the pull classes of
  0.4.4.5.1).
-/

namespace ContinuedFractions

open FractionCore (opk)

set_option linter.unusedVariables false

section OrderedField
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (div_def mul_inv_cancel mul_ne_zero one_div_pos mul_one_div_cancel div_eq_of_eq_mul
  div_mul_cancel intCast_add_one intCast_le_intCast_of_le intCast_lt_intCast_of_lt)

/-! ## A. The shift is free; B. comparing term by term -/

def cfv : Int → List Int → α
  | a, [] => a
  | a, t :: r => a + 1 / cfv t r

theorem shift_bumps (a : Int) (r : List Int) : cfv (α := α) (a + 1) r = 1 + cfv a r := by
  cases r <;> simp only [cfv] <;> rw [intCast_add_one] <;> constructive_ring

theorem dial_reads_one (k a b : α) : k * opk k a b = opk 1 (k * a) (k * b) := by
  exact (CircleOp.circK_scale k a b).trans (CircleOp.circK_one (k * a) (k * b)).symm

-- `inv_pos`: same statement as `OrderedFieldFacts.one_div_pos`, kept there (one proof per fact, Dec 17, 2026).

private theorem one_div_mul_self {x : α} (hx : x ≠ 0) : 1 / x * x = 1 := by
  rw [OrderedFieldFacts.mul_comm]; exact mul_one_div_cancel hx

theorem inv_lt_one (x : α) (hx : 1 < x) : 1 / x < 1 := by
  have hx0 : 0 < x := by constructive_linarith
  apply OrderedFieldFacts.lt_of_le_imp_false
  intro h
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt hx0)
  rw [one_div_mul_self (OrderedFieldFacts.ne_of_gt hx0)] at this
  constructive_linarith

theorem inv_flip (x y : α) (hx : 0 < x) (hy : 0 < y) : 1 / x < 1 / y ↔ y < x := by
  have hx0 := OrderedFieldFacts.ne_of_gt hx; have hy0 := OrderedFieldFacts.ne_of_gt hy
  have ex : 1 / x * (x * y) = y := by
    calc 1 / x * (x * y) = y * (1 / x * x) := by constructive_ring
      _ = y := by rw [one_div_mul_self hx0]; constructive_ring
  have ey : 1 / y * (x * y) = x := by
    calc 1 / y * (x * y) = x * (1 / y * y) := by constructive_ring
      _ = x := by rw [one_div_mul_self hy0]; constructive_ring
  constructor
  · intro h
    have := OrderedFieldFacts.mul_lt_mul_of_pos_right h (OrderedFieldFacts.mul_pos hx hy)
    rw [ex, ey] at this; exact this
  · intro h
    have hp := OrderedFieldFacts.mul_pos (one_div_pos hx) (one_div_pos hy)
    have := OrderedFieldFacts.mul_lt_mul_of_pos_right h hp
    have e1 : y * (1 / x * (1 / y)) = 1 / x := by
      calc y * (1 / x * (1 / y)) = 1 / x * (1 / y * y) := by constructive_ring
        _ = 1 / x := by rw [one_div_mul_self hy0]; constructive_ring
    have e2 : x * (1 / x * (1 / y)) = 1 / y := by
      calc x * (1 / x * (1 / y)) = 1 / y * (1 / x * x) := by constructive_ring
        _ = 1 / y := by rw [one_div_mul_self hx0]; constructive_ring
    rw [e1, e2] at this; exact this

/-- A good tail: every term at least 1, the last at least 2 (the canonical form). -/
def good : List Int → Prop
  | [] => True
  | [t] => 2 ≤ t
  | t :: s :: r => 1 ≤ t ∧ good (s :: r)

private theorem one_le_cast {t : Int} (h : 1 ≤ t) : (1 : α) ≤ (t : α) := by
  have := intCast_le_intCast_of_le (α := α) h; rw [Ring.intCast_one] at this; exact this

theorem tail_gt_one : ∀ (t : Int) (r : List Int), good (t :: r) → (1 : α) < cfv t r
  | t, [], h => by
    have := intCast_lt_intCast_of_lt (α := α) (Int.lt_of_lt_of_le (by decide : (1 : Int) < 2) h)
    rw [Ring.intCast_one] at this; exact this
  | t, s :: r, h => by
    have h1 : (1 : α) < cfv s r := tail_gt_one s r h.2
    have h2 := one_le_cast (α := α) h.1
    have := one_div_pos (by constructive_linarith : (0 : α) < cfv s r)
    show 1 < (t : α) + 1 / cfv s r
    constructive_linarith

theorem below_next (a : Int) (r : List Int) (h : good r) : cfv (α := α) a r < a + 1 := by
  cases r with
  | nil => show (a : α) < a + 1; constructive_linarith
  | cons t r =>
    have := inv_lt_one _ (tail_gt_one (α := α) t r h)
    show (a : α) + 1 / cfv t r < a + 1; constructive_linarith

theorem at_least (a : Int) (r : List Int) (h : good r) : (a : α) ≤ cfv a r := by
  cases r with
  | nil => exact OrderedFieldFacts.le_refl
  | cons t r =>
    have := one_div_pos (by have := tail_gt_one (α := α) t r h; constructive_linarith : (0 : α) < cfv t r)
    show (a : α) ≤ a + 1 / cfv t r; constructive_linarith

/-- The first term decides when the first terms differ. -/
theorem first_term_decides (a a' : Int) (r r' : List Int) (hr : good r) (hr' : good r') (h : a < a') :
    cfv (α := α) a r < cfv a' r' := by
  have h1 := below_next (α := α) a r hr; have h2 := at_least (α := α) a' r' hr'
  have h3 := intCast_le_intCast_of_le (α := α) (Int.lt_iff_add_one_le.mp h)
  rw [intCast_add_one] at h3
  constructive_linarith

/-- Tails compared as values, an empty tail standing for infinity: the first tail is smaller. -/
def tless : List Int → List Int → Prop
  | [], _ => False
  | _ :: _, [] => True
  | t :: r, t' :: r' => t < t' ∨ (t = t' ∧ tless r' r)
termination_by s s' => s.length + s'.length
decreasing_by all_goals simp_wf; constructive_linarith

theorem good_tail (t : Int) (r : List Int) (h : good (t :: r)) : good r := by
  cases r with
  | nil => trivial
  | cons s r => exact h.2

theorem gap_pos (t : Int) (r : List Int) (h : good (t :: r)) : (0 : α) < 1 / cfv t r :=
  one_div_pos (by have := tail_gt_one (α := α) t r h; constructive_linarith)

/-- The term rule. The first terms decide when they differ; when they agree, the number with the larger tail is the
    smaller, and an empty tail counts as infinite. Repeated down the expansion, this is the rule "the first differing
    term decides, read the other way round at every odd position". -/
theorem compare_rule : ∀ (n : Nat) (a a' : Int) (r r' : List Int), r.length + r'.length ≤ n → good r → good r' →
    (cfv (α := α) a r < cfv a' r' ↔ a < a' ∨ (a = a' ∧ tless r' r))
  | n, a, a', r, r', hn, hr, hr' => by
    rcases Int.lt_trichotomy a a' with h | h | h
    · exact ⟨fun _ => Or.inl h, fun _ => first_term_decides a a' r r' hr hr' h⟩
    · subst h
      cases r with
      | nil =>
        cases r' with
        | nil =>
          simp only [tless]
          constructor
          · intro h; exact absurd h (OrderedFieldFacts.lt_irrefl _)
          · rintro (h | ⟨_, h⟩)
            · exact absurd h (Int.lt_irrefl a)
            · exact h.elim
        | cons t' q' =>
          have := gap_pos (α := α) t' q' hr'
          constructor
          · intro _; exact Or.inr ⟨rfl, by simp only [tless]⟩
          · intro _; show (a : α) < a + 1 / cfv t' q'; constructive_linarith
      | cons t q =>
        cases r' with
        | nil =>
          have := gap_pos (α := α) t q hr
          simp only [tless]
          constructor
          · intro h; exfalso
            have h' : (a : α) + 1 / cfv t q < a := h
            constructive_linarith
          · rintro (h | ⟨_, h⟩)
            · exact absurd h (Int.lt_irrefl a)
            · exact h.elim
        | cons t' q' =>
          match n, hn with
          | 0, hn => exfalso; simp only [List.length_cons] at hn; constructive_linarith
          | m + 1, hn =>
            have g := good_tail t q hr; have g' := good_tail t' q' hr'
            have ih : cfv (α := α) t' q' < cfv t q ↔ t' < t ∨ (t' = t ∧ tless q q') := compare_rule m t' t q' q
              (by simp only [List.length_cons] at hn; constructive_linarith) g' g
            have p1 := tail_gt_one (α := α) t q hr; have p2 := tail_gt_one (α := α) t' q' hr'
            have fl := inv_flip (α := α) (cfv t q) (cfv t' q') (by constructive_linarith) (by constructive_linarith)
            rw [show tless (t' :: q') (t :: q) = (t' < t ∨ (t' = t ∧ tless q q')) by rw [tless]]
            show (a : α) + 1 / cfv t q < a + 1 / cfv t' q' ↔ _
            constructor
            · intro h; exact Or.inr ⟨rfl, ih.mp (fl.mp (by constructive_linarith))⟩
            · rintro (h | ⟨_, h⟩)
              · exact absurd h (Int.lt_irrefl a)
              · have := fl.mpr (ih.mpr h); constructive_linarith
    · have := first_term_decides (α := α) a' a r' r hr' hr h
      constructor
      · intro h2
        exact absurd (OrderedFieldFacts.lt_of_lt_of_le h2 (OrderedFieldFacts.le_of_lt this)) (OrderedFieldFacts.lt_irrefl _)
      · rintro (h2 | ⟨h2, _⟩)
        · exact absurd (Int.lt_trans h2 h) (Int.lt_irrefl a)
        · subst h2; exact absurd h (Int.lt_irrefl a)

end OrderedField

/-! ## C. Euclid: a fraction's expansion ends -/

private theorem emod_cast (p : Int) (q : Nat) (hq : 0 < q) : (((p % (q : Int)).toNat : Nat) : Int) = p % q :=
  Int.toNat_of_nonneg (Int.emod_nonneg p (fun h => Nat.ne_of_gt hq (Int.ofNat.inj h)))

private theorem emod_toNat_lt (p : Int) (q : Nat) (hq : 0 < q) : (p % (q : Int)).toNat < q := by
  have := Int.emod_lt_of_pos p (Int.natCast_pos.mpr hq)
  rw [← emod_cast p q hq] at this
  exact Int.ofNat_lt.mp this

private theorem emod_zero_of_toNat (p : Int) (q : Nat) (hq : 0 < q) (h : (p % (q : Int)).toNat = 0) :
    p % (q : Int) = 0 := by
  rw [← emod_cast p q hq, h]; rfl

/-- Euclid's quotients of p/q: the first term and the rest. -/
def euclid (p : Int) (q : Nat) : Int × List Int :=
  if h : q = 0 then (p, []) else
  if hr : (p % (q : Int)).toNat = 0 then (p / q, []) else
    have : (p % (q : Int)).toNat < q := emod_toNat_lt p q (Nat.pos_of_ne_zero h)
    let e := euclid q (p % (q : Int)).toNat
    (p / q, e.1 :: e.2)
termination_by q

theorem two_le (p q : Int) (hq : 0 < q) (hqp : q < p) (h : p % q = 0) : 2 ≤ p / q := by
  have hdm := Int.mul_ediv_add_emod p q
  rw [h] at hdm
  have : 1 < p / q := by
    rcases Int.lt_or_le 1 (p / q) with h1 | h1
    · exact h1
    · exfalso
      have : q * (p / q) ≤ q * 1 := Int.mul_le_mul_of_nonneg_left h1 (by constructive_linarith)
      constructive_linarith
  constructive_linarith
theorem one_le (p q : Int) (hq : 0 < q) (hqp : q < p) : 1 ≤ p / q := by
  have := Int.mul_ediv_add_emod p q
  have := Int.emod_lt_of_pos p hq
  rcases Int.lt_or_le 0 (p / q) with h1 | h1
  · constructive_linarith
  · exfalso
    have : q * (p / q) ≤ q * 0 := Int.mul_le_mul_of_nonneg_left h1 (by constructive_linarith)
    constructive_linarith
theorem euclid_good : ∀ (q : Nat) (p : Int), 0 < q → (q : Int) < p → good ((euclid p q).1 :: (euclid p q).2)
  | q, p, hq, hqp => by
    have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    rw [euclid]; simp only [hq0, dite_false]
    by_cases hr : (p % (q : Int)).toNat = 0
    · simp only [hr, dite_true, good]
      exact two_le p q (Int.natCast_pos.mpr hq) hqp (emod_zero_of_toNat p q hq hr)
    · simp only [hr, dite_false]
      have ih := euclid_good (p % (q : Int)).toNat q (Nat.pos_of_ne_zero hr) (by
        rw [emod_cast p q hq]; exact Int.emod_lt_of_pos p (Int.natCast_pos.mpr hq))
      have : 1 ≤ p / q := one_le p q (Int.natCast_pos.mpr hq) hqp
      simp only [good]; exact ⟨this, ih⟩
termination_by q _ _ _ => q
decreasing_by all_goals (simp_wf; exact emod_toNat_lt p q hq)

theorem euclid_tail_good (q : Nat) (p : Int) (hq : 0 < q) : good (euclid p q).2 := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [euclid]; simp only [hq0, dite_false]
  by_cases hr : (p % (q : Int)).toNat = 0
  · simp only [hr, dite_true]; trivial
  · simp only [hr, dite_false]
    exact euclid_good (p % (q : Int)).toNat q (Nat.pos_of_ne_zero hr) (by
      rw [emod_cast p q hq]; exact Int.emod_lt_of_pos p (Int.natCast_pos.mpr hq))

section OrderedFieldC
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (div_def mul_inv_cancel div_eq_of_eq_mul div_mul_cancel)

/-- 1/(a/b) = b/a for nonzero a and b. -/
private theorem one_div_div' {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : 1 / (a / b) = b / a := by
  have hab : a / b ≠ 0 := by
    rw [div_def]; exact OrderedFieldFacts.mul_ne_zero ha (OrderedFieldFacts.inv_ne_zero hb)
  apply div_eq_of_eq_mul hab
  apply Eq.symm
  rw [div_def, div_def]
  calc b * a⁻¹ * (a * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by constructive_ring
    _ = 1 := by rw [mul_inv_cancel a ha, mul_inv_cancel b hb]; constructive_ring

theorem euclid_value : ∀ (q : Nat) (p : Int), 0 < q →
    cfv (α := α) (euclid p q).1 (euclid p q).2 = (p : α) / (q : α)
  | q, p, hq => by
    have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    have hqr : (q : α) ≠ 0 := OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.mpr hq)
    -- p = q·(p / q) + p % q, read in α
    have cast : (p : α) = (q : α) * ((p / q : Int) : α) + ((p % q : Int) : α) := by
      have hdm := Int.mul_ediv_add_emod p (q : Int)
      have e : ((q * (p / q) + p % q : Int) : α) = (p : α) := by rw [hdm]
      rw [← e, OrderedFieldFacts.intCast_add, Int.mul_comm, OrderedFieldFacts.intCast_mul_natCast,
        OrderedFieldFacts.mul_comm]
    rw [euclid]; simp only [hq0, dite_false]
    by_cases hr : (p % (q : Int)).toNat = 0
    · simp only [hr, dite_true, cfv]
      have h0 := emod_zero_of_toNat p q hq hr
      rw [h0, Ring.intCast_zero, Semiring.add_zero] at cast
      apply Eq.symm; apply div_eq_of_eq_mul hqr
      rw [cast, OrderedFieldFacts.mul_comm]
    · simp only [hr, dite_false, cfv]
      have hrl := emod_toNat_lt p q hq
      have ih : cfv (α := α) (euclid q (p % (q : Int)).toNat).1 (euclid q (p % (q : Int)).toNat).2 = ((q : Int) : α) / (((p % (q : Int)).toNat : Nat) : α) :=
        euclid_value (p % (q : Int)).toNat q (Nat.pos_of_ne_zero hr)
      rw [ih, OrderedFieldFacts.intCast_natCast]
      have hrr : (((p % (q : Int)).toNat : Nat) : α) = ((p % q : Int) : α) := by
        rw [← OrderedFieldFacts.intCast_natCast, emod_cast p q hq]
      rw [hrr]
      have hr0 : ((p % q : Int) : α) ≠ 0 := by
        rw [← hrr]; exact OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.mpr (Nat.pos_of_ne_zero hr))
      rw [one_div_div' hqr hr0]
      apply Eq.symm; apply div_eq_of_eq_mul hqr
      rw [cast, Semiring.right_distrib, div_mul_cancel hqr]; constructive_ring

theorem fractions_compare (p p' : Int) (q q' : Nat) (hq : 0 < q) (hq' : 0 < q') :
    (p : α) / (q : α) < (p' : α) / (q' : α) ↔
      (euclid p q).1 < (euclid p' q').1 ∨ ((euclid p q).1 = (euclid p' q').1 ∧ tless (euclid p' q').2 (euclid p q).2) := by
  rw [← euclid_value q p hq, ← euclid_value q' p' hq']
  exact compare_rule _ _ _ _ _ (Nat.le_refl _) (euclid_tail_good q p hq) (euclid_tail_good q' p' hq')

end OrderedFieldC

/-! ## D. Gosper: composing as a stream of terms

  Write x = p/q and y = r/s. A state is eight numbers, z = N/D with
  N = a·pr + b·ps + c·qr + d·qs and D = e·pr + f·ps + g·qr + h·qs. -/

section OrderedFieldD
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

structure Ten (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K

def num (T : Ten K) (p q r s : K) : K := T.a * p * r + T.b * p * s + T.c * q * r + T.d * q * s
def den (T : Ten K) (p q r s : K) : K := T.e * p * r + T.f * p * s + T.g * q * r + T.h * q * s

/-- The operation's starting state: z = (k·xy + x + y) / 1. -/
def opT (k : K) : Ten K := ⟨k, 1, 1, 0, 0, 0, 0, 1⟩

theorem start_is_op (k x y : K) : num (opT k) x 1 y 1 = opk k x y ∧ den (opT k) x 1 y 1 = 1 := by
  unfold num den opT opk CircleOp.circK; dsimp only; constructor <;> constructive_ring

/-- Read a term t of x: x = t + 1/x', so (p, q) = (t·p' + q', p'). -/
def inX (T : Ten K) (t : K) : Ten K :=
  ⟨T.a * t + T.c, T.b * t + T.d, T.a, T.b, T.e * t + T.g, T.f * t + T.h, T.e, T.f⟩

/-- Read a term t of y: y = t + 1/y'. -/
def inY (T : Ten K) (t : K) : Ten K :=
  ⟨T.a * t + T.b, T.a, T.c * t + T.d, T.c, T.e * t + T.f, T.e, T.g * t + T.h, T.g⟩

/-- Write a term u of z: z = u + 1/z', so the new state is (D, N − u·D). -/
def outZ (T : Ten K) (u : K) : Ten K :=
  ⟨T.e, T.f, T.g, T.h, T.a - u * T.e, T.b - u * T.f, T.c - u * T.g, T.d - u * T.h⟩

theorem read_x (T : Ten K) (t p q r s : K) :
    num T (t * p + q) p r s = num (inX T t) p q r s ∧ den T (t * p + q) p r s = den (inX T t) p q r s := by
  unfold num den inX; dsimp only; constructor <;> constructive_ring

theorem read_y (T : Ten K) (t p q r s : K) :
    num T p q (t * r + s) r = num (inY T t) p q r s ∧ den T p q (t * r + s) r = den (inY T t) p q r s := by
  unfold num den inY; dsimp only; constructor <;> constructive_ring

theorem write_z (T : Ten K) (u p q r s : K) :
    num T p q r s = u * num (outZ T u) p q r s + den (outZ T u) p q r s ∧ den T p q r s = num (outZ T u) p q r s := by
  unfold num den outZ; dsimp only; constructor <;> constructive_ring

/-- When x's terms run out, x is infinite: only the corners with x = ∞ stay. -/
theorem x_ends (T : Ten K) (p r s : K) :
    num T p 0 r s = num ⟨0, 0, T.a, T.b, 0, 0, T.e, T.f⟩ 0 p r s ∧ den T p 0 r s = den ⟨0, 0, T.a, T.b, 0, 0, T.e, T.f⟩ 0 p r s := by
  unfold num den; dsimp only; constructor <;> constructive_ring

/-! ## E. Square roots: which composites repeat -/

/-- Composing in ℚ(√w, √v): α and β stand for the two roots. -/
theorem compose_coeffs (k p q r s α β : K) :
    opk k (p + q * α) (r + s * β) = (p + r + k * p * r) + q * (1 + k * r) * α + s * (1 + k * p) * β + k * q * s * (α * β) := by
  unfold opk CircleOp.circK; constructive_ring

/-- Same class: composing two numbers of ℚ(√w) stays in ℚ(√w), so a repeating expansion composes to a repeating one
    or a fraction. -/
theorem same_class (k p q r s α w : K) (hα : α * α = w) :
    opk k (p + q * α) (r + s * α) = (p + r + k * p * r + k * q * s * w) + (q * (1 + k * r) + s * (1 + k * p)) * α := by
  unfold opk CircleOp.circK; rw [← hα]; constructive_ring

/-- A fraction composed with a number of ℚ(√w) stays in it. -/
theorem fraction_keeps_class (k c r s α : K) :
    opk k c (r + s * α) = (c + r + k * c * r) + s * (1 + k * c) * α := by
  unfold opk CircleOp.circK; constructive_ring

/-- Different classes, pure-root slopes: if both elements sit at the wall's height (k·p = k·r = −1), their slopes are
    k·q·α and k·s·β, the √w and √v parts vanish, and the composite lies in ℚ(√(wv)): the classes multiply. -/
theorem pure_roots (k p q r s α β : K) (hp : k * p = -1) (hr : k * r = -1) :
    opk k (p + q * α) (r + s * β) = (p + r + k * p * r) + k * q * s * (α * β)
    ∧ 1 + k * (p + q * α) = k * q * α ∧ 1 + k * (r + s * β) = k * s * β := by
  unfold opk; rw [CircleOp.circK_eq_add_add_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc p + q * α + (r + s * β) + k * (p + q * α) * (r + s * β)
          = (p + r + k * p * r) + k * q * s * (α * β) + s * β * (1 + k * p) + q * α * (1 + k * r) := by
            constructive_ring
      _ = (p + r + k * p * r) + k * q * s * (α * β) := by rw [hp, hr]; constructive_ring
  · calc 1 + k * (p + q * α) = (1 + k * p) + k * q * α := by constructive_ring
      _ = k * q * α := by rw [hp]; constructive_ring
  · calc 1 + k * (r + s * β) = (1 + k * r) + k * s * β := by constructive_ring
      _ = k * s * β := by rw [hr]; constructive_ring

/-- The stall: (−1 + √2) ∘₁ (−1 + √2) = 1, a fraction made from two endless expansions. Stated in any ordered field:
    where a square root x of 2 exists, the composite is the fraction 1. On the fractions themselves no x qualifies
    (page 0.9's `no_fraction_root2`); the stall itself is checked in checks.py. -/
theorem stall_example (x : K) (hx : x * x = 2) : opk 1 (-1 + x) (-1 + x) = 1 := by
  unfold opk CircleOp.circK; constructive_linarith

end OrderedFieldD

end ContinuedFractions
