import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Topics.Lean_0_1_6__OsgoodInverse
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.9.2 Continued fractions: exact numbers you can compare and stream
  ===================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/0_9_2__continued-fractions/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Every number is an `Int`, a `Nat` or a `Rat`.

  Brennan, Dec 8, 2026 (math channel, on a voice call): "I was really looking more for a way to avoid writing
  decimals with expansions, as opposed to another way to write fractions", and "I want to look at continued fractions
  as being the numbering system... maybe the one I want to look at using the most." Later the same call: "whatever
  the clearest for the proof is would be the way to go because I'm wanting to show the insight".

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

/-! ## A. The shift is free; B. comparing term by term -/

def cfv : Int → List Int → Rat
  | a, [] => a
  | a, t :: r => a + 1 / cfv t r

theorem shift_bumps (a : Int) (r : List Int) : cfv (a + 1) r = 1 + cfv a r := by
  cases r <;> simp [cfv] <;> constructive_ring

theorem dial_reads_one (k a b : Rat) : k * opk k a b = opk 1 (k * a) (k * b) := by
  unfold opk; constructive_ring

-- `inv_pos`: same statement as `CircleOp.OsgoodInverse.one_div_pos`, kept there (one proof per fact, Dec 17, 2026).

theorem inv_lt_one (x : Rat) (hx : 1 < x) : 1 / x < 1 := by
  rw [Rat.div_lt_iff (by constructive_linarith)]; constructive_linarith

theorem inv_flip (x y : Rat) (hx : 0 < x) (hy : 0 < y) : 1 / x < 1 / y ↔ y < x := by
  rw [Rat.div_lt_iff hx, show 1 / y * x = x / y by constructive_linarith, Rat.lt_div_iff hy]; grind

/-- A good tail: every term at least 1, the last at least 2 (the canonical form). -/
def good : List Int → Prop
  | [] => True
  | [t] => 2 ≤ t
  | t :: s :: r => 1 ≤ t ∧ good (s :: r)

theorem tail_gt_one : ∀ (t : Int) (r : List Int), good (t :: r) → 1 < cfv t r
  | t, [], h => by
    simp [good] at h; simp [cfv]
    have : ((2 : Int) : Rat) ≤ (t : Rat) := Rat.intCast_le_intCast.mpr h
    grind
  | t, s :: r, h => by
    simp only [good] at h
    have h1 := tail_gt_one s r h.2
    have : ((1 : Int) : Rat) ≤ (t : Rat) := Rat.intCast_le_intCast.mpr h.1
    have := CircleOp.OsgoodInverse.one_div_pos _ (by constructive_linarith : (0 : Rat) < cfv s r)
    simp only [cfv]; grind

theorem below_next (a : Int) (r : List Int) (h : good r) : cfv a r < a + 1 := by
  cases r with
  | nil => simp [cfv]; constructive_linarith
  | cons t r =>
    have := inv_lt_one _ (tail_gt_one t r h)
    simp only [cfv]; constructive_linarith

theorem at_least (a : Int) (r : List Int) (h : good r) : (a : Rat) ≤ cfv a r := by
  cases r with
  | nil => simp [cfv]
  | cons t r =>
    have := CircleOp.OsgoodInverse.one_div_pos _ (by have := tail_gt_one t r h; constructive_linarith : (0 : Rat) < cfv t r)
    simp only [cfv]; constructive_linarith

/-- The first term decides when the first terms differ. -/
theorem first_term_decides (a a' : Int) (r r' : List Int) (hr : good r) (hr' : good r') (h : a < a') :
    cfv a r < cfv a' r' := by
  have h1 := below_next a r hr; have h2 := at_least a' r' hr'
  have : ((a + 1 : Int) : Rat) ≤ (a' : Rat) := by
    have : a + 1 ≤ a' := h
    exact Rat.intCast_le_intCast.mpr this
  grind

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

theorem gap_pos (t : Int) (r : List Int) (h : good (t :: r)) : 0 < 1 / cfv t r :=
  CircleOp.OsgoodInverse.one_div_pos _ (by have := tail_gt_one t r h; constructive_linarith)

/-- The term rule. The first terms decide when they differ; when they agree, the number with the larger tail is the
    smaller, and an empty tail counts as infinite. Repeated down the expansion, this is the rule "the first differing
    term decides, read the other way round at every odd position". -/
theorem compare_rule : ∀ (n : Nat) (a a' : Int) (r r' : List Int), r.length + r'.length ≤ n → good r → good r' →
    (cfv a r < cfv a' r' ↔ a < a' ∨ (a = a' ∧ tless r' r))
  | n, a, a', r, r', hn, hr, hr' => by
    rcases Int.lt_trichotomy a a' with h | h | h
    · exact ⟨fun _ => Or.inl h, fun _ => first_term_decides a a' r r' hr hr' h⟩
    · subst h
      cases r with
      | nil =>
        cases r' with
        | nil => simp [cfv, tless]
        | cons t' q' =>
          have := gap_pos t' q' hr'
          simp only [cfv, tless]; constructor
          · intro _; exact Or.inr ⟨by simp, by simp⟩
          · intro _; constructive_linarith
      | cons t q =>
        cases r' with
        | nil =>
          have := gap_pos t q hr
          simp only [cfv, tless]; constructor
          · intro h; grind
          · rintro (h | ⟨_, h⟩) <;> grind
        | cons t' q' =>
          match n, hn with
          | 0, hn => simp at hn
          | m + 1, hn =>
            have g := good_tail t q hr; have g' := good_tail t' q' hr'
            have ih := compare_rule m t' t q' q (by simp at hn; constructive_linarith) g' g
            have p1 := tail_gt_one t q hr; have p2 := tail_gt_one t' q' hr'
            have fl := inv_flip (cfv t q) (cfv t' q') (by constructive_linarith) (by constructive_linarith)
            simp only [cfv, tless]
            constructor
            · intro h; exact Or.inr ⟨by simp, ih.mp (fl.mp (by constructive_linarith))⟩
            · rintro (h | ⟨_, h⟩)
              · constructive_linarith
              · have := fl.mpr (ih.mpr h); constructive_linarith
    · have := first_term_decides a' a r' r hr' hr h
      constructor
      · intro h2; grind
      · rintro (h2 | ⟨h2, _⟩) <;> constructive_linarith

/-! ## C. Euclid: a fraction's expansion ends -/

/-- Euclid's quotients of p/q: the first term and the rest. -/
def euclid (p : Int) (q : Nat) : Int × List Int :=
  if h : q = 0 then (p, []) else
  if hr : (p % (q : Int)).toNat = 0 then (p / q, []) else
    have : (p % (q : Int)).toNat < q := by
      have := Int.emod_lt_of_pos p (show (0 : Int) < q by omega)
      have := Int.emod_nonneg p (show (q : Int) ≠ 0 by omega)
      omega
    let e := euclid q (p % (q : Int)).toNat
    (p / q, e.1 :: e.2)
termination_by q

theorem euclid_value : ∀ (q : Nat) (p : Int), 0 < q → cfv (euclid p q).1 (euclid p q).2 = (p : Rat) / q
  | q, p, hq => by
    have hq0 : q ≠ 0 := by constructive_linarith
    have hdm := Int.mul_ediv_add_emod p (q : Int)
    have hnn := Int.emod_nonneg p (show (q : Int) ≠ 0 by constructive_linarith)
    have hlt := Int.emod_lt_of_pos p (show (0 : Int) < q by constructive_linarith)
    have hqr : (q : Rat) ≠ 0 := by
      intro h0; exact hq0 (by exact_mod_cast h0)
    have cast : (p : Rat) = (q : Rat) * ((p / q : Int) : Rat) + ((p % q : Int) : Rat) := by
      have : ((q * (p / q) + p % q : Int) : Rat) = (p : Rat) := by rw [hdm]
      rw [← this]; push_cast; rfl
    rw [euclid]; simp only [hq0, dite_false]
    by_cases hr : (p % (q : Int)).toNat = 0
    · simp only [hr, dite_true, cfv]
      have : p % (q : Int) = 0 := by omega
      rw [this] at cast; simp at cast
      rw [cast]; grind
    · simp only [hr, dite_false, cfv]
      have hrl : (p % (q : Int)).toNat < q := by omega
      have ih := euclid_value (p % (q : Int)).toNat q (by omega)
      rw [ih]
      have hrr : (((p % (q : Int)).toNat : Nat) : Rat) = ((p % q : Int) : Rat) := by
        have : (((p % (q : Int)).toNat : Nat) : Int) = p % q := by omega
        rw [← this]; rfl
      rw [hrr]
      have hr0 : ((p % q : Int) : Rat) ≠ 0 := by
        intro h0; apply hr; have : p % (q : Int) = 0 := by exact_mod_cast h0
        omega
      rw [cast]; grind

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
    have hq0 : q ≠ 0 := by constructive_linarith
    have hnn := Int.emod_nonneg p (show (q : Int) ≠ 0 by constructive_linarith)
    have hlt := Int.emod_lt_of_pos p (show (0 : Int) < q by constructive_linarith)
    rw [euclid]; simp only [hq0, dite_false]
    by_cases hr : (p % (q : Int)).toNat = 0
    · simp only [hr, dite_true, good]
      exact two_le p q (by constructive_linarith) hqp (by omega)
    · simp only [hr, dite_false]
      have ih := euclid_good (p % (q : Int)).toNat q (by omega) (by omega)
      have : 1 ≤ p / q := one_le p q (by constructive_linarith) hqp
      simp only [good]; exact ⟨this, ih⟩

theorem euclid_tail_good (q : Nat) (p : Int) (hq : 0 < q) : good (euclid p q).2 := by
  have hq0 : q ≠ 0 := by constructive_linarith
  have hnn := Int.emod_nonneg p (show (q : Int) ≠ 0 by constructive_linarith)
  have hlt := Int.emod_lt_of_pos p (show (0 : Int) < q by constructive_linarith)
  rw [euclid]; simp only [hq0, dite_false]
  by_cases hr : (p % (q : Int)).toNat = 0
  · simp only [hr, dite_true]; trivial
  · simp only [hr, dite_false]
    exact euclid_good (p % (q : Int)).toNat q (by omega) (by omega)

/-- Two fractions compare by their Euclid terms under the term rule: exact, and no decimals needed. -/
theorem fractions_compare (p p' : Int) (q q' : Nat) (hq : 0 < q) (hq' : 0 < q') :
    (p : Rat) / q < (p' : Rat) / q' ↔
      (euclid p q).1 < (euclid p' q').1 ∨ ((euclid p q).1 = (euclid p' q').1 ∧ tless (euclid p' q').2 (euclid p q).2) := by
  rw [← euclid_value q p hq, ← euclid_value q' p' hq']
  exact compare_rule _ _ _ _ _ (Nat.le_refl _) (euclid_tail_good q p hq) (euclid_tail_good q' p' hq')

/-! ## D. Gosper: composing as a stream of terms

  Write x = p/q and y = r/s. A state is eight numbers, z = N/D with
  N = a·pr + b·ps + c·qr + d·qs and D = e·pr + f·ps + g·qr + h·qs. -/

structure Ten where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
  f : Rat
  g : Rat
  h : Rat

def num (T : Ten) (p q r s : Rat) : Rat := T.a * p * r + T.b * p * s + T.c * q * r + T.d * q * s
def den (T : Ten) (p q r s : Rat) : Rat := T.e * p * r + T.f * p * s + T.g * q * r + T.h * q * s

/-- The operation's starting state: z = (k·xy + x + y) / 1. -/
def opT (k : Rat) : Ten := ⟨k, 1, 1, 0, 0, 0, 0, 1⟩

theorem start_is_op (k x y : Rat) : num (opT k) x 1 y 1 = opk k x y ∧ den (opT k) x 1 y 1 = 1 := by
  unfold num den opT opk; constructor <;> grind

/-- Read a term t of x: x = t + 1/x', so (p, q) = (t·p' + q', p'). -/
def inX (T : Ten) (t : Rat) : Ten :=
  ⟨T.a * t + T.c, T.b * t + T.d, T.a, T.b, T.e * t + T.g, T.f * t + T.h, T.e, T.f⟩

/-- Read a term t of y: y = t + 1/y'. -/
def inY (T : Ten) (t : Rat) : Ten :=
  ⟨T.a * t + T.b, T.a, T.c * t + T.d, T.c, T.e * t + T.f, T.e, T.g * t + T.h, T.g⟩

/-- Write a term u of z: z = u + 1/z', so the new state is (D, N − u·D). -/
def outZ (T : Ten) (u : Rat) : Ten :=
  ⟨T.e, T.f, T.g, T.h, T.a - u * T.e, T.b - u * T.f, T.c - u * T.g, T.d - u * T.h⟩

theorem read_x (T : Ten) (t p q r s : Rat) :
    num T (t * p + q) p r s = num (inX T t) p q r s ∧ den T (t * p + q) p r s = den (inX T t) p q r s := by
  unfold num den inX; constructor <;> grind

theorem read_y (T : Ten) (t p q r s : Rat) :
    num T p q (t * r + s) r = num (inY T t) p q r s ∧ den T p q (t * r + s) r = den (inY T t) p q r s := by
  unfold num den inY; constructor <;> grind

theorem write_z (T : Ten) (u p q r s : Rat) :
    num T p q r s = u * num (outZ T u) p q r s + den (outZ T u) p q r s ∧ den T p q r s = num (outZ T u) p q r s := by
  unfold num den outZ; constructor <;> grind

/-- When x's terms run out, x is infinite: only the corners with x = ∞ stay. -/
theorem x_ends (T : Ten) (p r s : Rat) :
    num T p 0 r s = num ⟨0, 0, T.a, T.b, 0, 0, T.e, T.f⟩ 0 p r s ∧ den T p 0 r s = den ⟨0, 0, T.a, T.b, 0, 0, T.e, T.f⟩ 0 p r s := by
  unfold num den; constructor <;> constructive_ring

/-! ## E. Square roots: which composites repeat -/

/-- Composing in ℚ(√w, √v): α and β stand for the two roots. -/
theorem compose_coeffs (k p q r s α β : Rat) :
    opk k (p + q * α) (r + s * β) = (p + r + k * p * r) + q * (1 + k * r) * α + s * (1 + k * p) * β + k * q * s * (α * β) := by
  unfold opk; constructive_ring

/-- Same class: composing two numbers of ℚ(√w) stays in ℚ(√w), so a repeating expansion composes to a repeating one
    or a fraction. -/
theorem same_class (k p q r s α w : Rat) (hα : α * α = w) :
    opk k (p + q * α) (r + s * α) = (p + r + k * p * r + k * q * s * w) + (q * (1 + k * r) + s * (1 + k * p)) * α := by
  unfold opk; grind

/-- A fraction composed with a number of ℚ(√w) stays in it. -/
theorem fraction_keeps_class (k c r s α : Rat) :
    opk k c (r + s * α) = (c + r + k * c * r) + s * (1 + k * c) * α := by
  unfold opk; constructive_ring

/-- Different classes, pure-root slopes: if both elements sit at the wall's height (k·p = k·r = −1), their slopes are
    k·q·α and k·s·β, the √w and √v parts vanish, and the composite lies in ℚ(√(wv)): the classes multiply. -/
theorem pure_roots (k p q r s α β : Rat) (hp : k * p = -1) (hr : k * r = -1) :
    opk k (p + q * α) (r + s * β) = (p + r + k * p * r) + k * q * s * (α * β)
    ∧ 1 + k * (p + q * α) = k * q * α ∧ 1 + k * (r + s * β) = k * s * β := by
  unfold opk; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The stall: (−1 + √2) ∘₁ (−1 + √2) = 1, a fraction made from two endless expansions. Note (Dec 8, 2026
    review): α ranges over fractions and no fraction squares to 2, so the hypothesis can't be met and the theorem is
    empty as stated; it records the algebra only. The stall itself is checked in checks.py. -/
theorem stall_example (α : Rat) (hα : α * α = 2) : opk 1 (-1 + α) (-1 + α) = 1 := by
  unfold opk; constructive_linarith

end ContinuedFractions
