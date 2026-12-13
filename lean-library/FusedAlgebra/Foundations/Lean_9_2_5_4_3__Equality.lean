/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality: equality of numbers (tree 9.2.5.4.3)

  Brennan, Dec 12, 2026: "Build equality next". A number is its brackets of fractions (page 9.2.5.4). Two numbers
  are equal when their brackets share a point at every step: x ≤ y and y ≤ x.

  * **Holds**: a fraction p is inside x's bracket at step n.
  * **yield equal by shared point at every step** (candidate move): if at every step some fraction sits inside both
    brackets, the numbers are equal; and equal numbers always share such a point.
  * Every operation of page 9.2.5.4.2 keeps the points: if p is inside x's bracket and q inside y's at step n, then
    p + q is inside the sum's bracket and p · q inside the product's. So any identity of fractions holds of numbers:
    the sum and product swap, regroup and spread, 0 and 1 do nothing, x − x = 0, and equal inputs give equal
    outputs.

  Known math: the equality of Cauchy sequences (Cauchy, Méray, Cantor); nested intervals; interval arithmetic's
  containment property (Moore, 1966). Mathlib: `Real` is a field (`Real.instField`), built as a quotient of Cauchy
  sequences. Ours: the same on brackets of fractions in core Lean, with no quotient. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_2__Arithmetic
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits

open Bracket

namespace Bracket

/-- **Equal numbers**: each is at most the other. -/
def Equal (x y : Bracket) : Prop := x ≤ y ∧ y ≤ x

instance : HasEquiv Bracket := ⟨Equal⟩

/-- A fraction p sits inside x's bracket at step n. -/
def Holds (x : Bracket) (n : Nat) (p : Rat) : Prop := x.lo n ≤ p ∧ p ≤ x.hi n

theorem holds_lo (x : Bracket) (n : Nat) : x.Holds n (x.lo n) := ⟨Rat.le_refl, x.lo_le_hi n⟩

/-- A later lower cut is still inside an earlier bracket. -/
theorem holds_lo_later (x : Bracket) {n m : Nat} (h : n ≤ m) : x.Holds n (x.lo m) :=
  ⟨x.lo_mono h, x.lo_le_hi_any m n⟩

/-- **yield equal by close points at every step** (move, query level; merged Dec 13, 2026 with *yield equal by
    shared point at every step*, which is now its gap-zero setting below; Brennan: "Merge them").

    Plain words: two numbers built as shrinking brackets are the same number if, at every step, you can always find
    a point in each bracket with the two points as close together as you like.

    Formal: if for every step n and every ε > 0 there are p ∈ [x.lo n, x.hi n] and q ∈ [y.lo n, y.hi n] with
    |p − q| ≤ ε, then x ≈ y (each is at most the other at every step).

    Familiar names: nested intervals, and Cauchy sequences whose difference goes to 0 (Mathlib builds `Real` as
    their quotient). Settings: gap zero, p = q, is `yield_equal_by_shared_point_at_every_step`.

    Example: `exp_add_equal_mul` (exp (a + b) = exp a · exp b) closes the gap between the partial sums. -/
theorem yield_equal_by_close_points_at_every_step (x y : Bracket)
    (h : ∀ n (ε : Rat), 0 < ε → ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p ≤ q + ε ∧ q ≤ p + ε) : x ≈ y := by
  constructor
  · intro n
    by_cases hc : x.lo n ≤ y.hi n
    · exact hc
    · obtain ⟨p, q, hp, hq, h1, _⟩ := h n ((x.lo n - y.hi n) / 2) (by grind)
      have := hp.1; have := hq.2; grind
  · intro n
    by_cases hc : y.lo n ≤ x.hi n
    · exact hc
    · obtain ⟨p, q, hp, hq, _, h2⟩ := h n ((y.lo n - x.hi n) / 2) (by grind)
      have := hp.2; have := hq.1; grind

/-- **yield equal by shared point at every step** (named setting of *yield equal by close points at every step*,
    gap zero; kept by name, Dec 13, 2026).

    Plain words: if at every step one fraction sits inside both brackets, the two numbers are equal.

    Formal: (∀ n, ∃ p, x.Holds n p ∧ y.Holds n p) → x ≈ y; the close-points move with q = p.

    Example: `equal_iff_shared_point` uses it for one direction. -/
theorem yield_equal_by_shared_point_at_every_step (x y : Bracket)
    (h : ∀ n, ∃ p, x.Holds n p ∧ y.Holds n p) : x ≈ y :=
  yield_equal_by_close_points_at_every_step x y fun n ε hε => by
    obtain ⟨p, hx, hy⟩ := h n
    exact ⟨p, p, hx, hy, by grind, by grind⟩

/-- Equal numbers share a point at every step: the larger of the two lower cuts. -/
theorem shared_point_of_equal {x y : Bracket} (h : x ≈ y) (n : Nat) : ∃ p, x.Holds n p ∧ y.Holds n p := by
  have h1 := h.1 n; have h2 := h.2 n
  have a := x.lo_le_hi n; have b := y.lo_le_hi n
  refine ⟨if x.lo n ≤ y.lo n then y.lo n else x.lo n, ?_, ?_⟩ <;> split <;> constructor <;> grind

theorem equal_iff_shared_point (x y : Bracket) : x ≈ y ↔ ∀ n, ∃ p, x.Holds n p ∧ y.Holds n p :=
  ⟨fun h => shared_point_of_equal h, yield_equal_by_shared_point_at_every_step x y⟩

/-- A number equals the fraction q exactly when q is inside every bracket. -/
theorem equal_ofRat_iff (x : Bracket) (q : Rat) : x ≈ ofRat q ↔ ∀ n, x.Holds n q :=
  ⟨fun h n => ⟨h.1 n, h.2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

theorem equal_refl (x : Bracket) : x ≈ x := ⟨le_refl x, le_refl x⟩

theorem equal_symm {x y : Bracket} (h : x ≈ y) : y ≈ x := ⟨h.2, h.1⟩

theorem equal_trans {x y z : Bracket} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-! ## Every operation keeps the points -/

theorem ofRat_holds (q : Rat) (n : Nat) : (ofRat q).Holds n q := ⟨Rat.le_refl, Rat.le_refl⟩

theorem add_holds {x y : Bracket} {n : Nat} {p q : Rat} (hp : x.Holds n p) (hq : y.Holds n q) :
    (add x y).Holds n (p + q) := by
  obtain ⟨a, b⟩ := hp; obtain ⟨c, d⟩ := hq
  constructor
  · show x.lo n + y.lo n ≤ p + q; grind
  · show p + q ≤ x.hi n + y.hi n; grind

theorem neg_holds {x : Bracket} {n : Nat} {p : Rat} (hp : x.Holds n p) : (neg x).Holds n (-p) := by
  obtain ⟨a, b⟩ := hp
  constructor
  · show - x.hi n ≤ -p; grind
  · show -p ≤ - x.lo n; grind

theorem sub_holds {x y : Bracket} {n : Nat} {p q : Rat} (hp : x.Holds n p) (hq : y.Holds n q) :
    (sub x y).Holds n (p - q) := by
  have := add_holds hp (neg_holds hq)
  rw [show p - q = p + -q by grind]; exact this

theorem scale_holds (c : Rat) {x : Bracket} {n : Nat} {p : Rat} (hp : x.Holds n p) :
    (scale c x).Holds n (c * p) := by
  obtain ⟨a, b⟩ := hp
  unfold scale
  split
  · rename_i hc
    exact ⟨yield_product_monotone_in_one_input .weak .second a hc, yield_product_monotone_in_one_input .weak .second b hc⟩
  · rename_i hc
    have hc' : 0 ≤ -c := by grind
    have h1 := yield_product_monotone_in_one_input .weak .second a hc'
    have h2 := yield_product_monotone_in_one_input .weak .second b hc'
    constructor
    · show - (-c * x.hi n) ≤ c * p; grind
    · show c * p ≤ - (-c * x.lo n); grind

theorem mulOfNonneg_holds {x y : Bracket} (hx hy) {n : Nat} {p q : Rat} (hp : x.Holds n p) (hq : y.Holds n q) :
    (mulOfNonneg x y hx hy).Holds n (p * q) := by
  obtain ⟨a, b⟩ := hp; obtain ⟨c, d⟩ := hq
  have x0 := Rat.le_trans hx (x.lo_mono (Nat.zero_le n))
  have y0 := Rat.le_trans hy (y.lo_mono (Nat.zero_le n))
  constructor
  · show x.lo n * y.lo n ≤ p * q
    exact Rat.le_trans (yield_product_monotone_in_one_input .weak .first a y0)
      (yield_product_monotone_in_one_input .weak .second c (Rat.le_trans x0 a))
  · show p * q ≤ x.hi n * y.hi n
    exact Rat.le_trans (yield_product_monotone_in_one_input .weak .first b (Rat.le_trans y0 c))
      (yield_product_monotone_in_one_input .weak .second d (Rat.le_trans (Rat.le_trans x0 a) b))

theorem mul_holds {x y : Bracket} {n : Nat} {p q : Rat} (hp : x.Holds n p) (hq : y.Holds n q) :
    (mul x y).Holds n (p * q) := by
  have h1 := mulOfNonneg_holds (slide_nonneg x) (slide_nonneg y)
    (add_holds hp (ofRat_holds (- x.lo 0) n)) (add_holds hq (ofRat_holds (- y.lo 0) n))
  have h2 := sub_holds (sub_holds (sub_holds h1 (scale_holds (- x.lo 0) hq)) (scale_holds (- y.lo 0) hp))
    (ofRat_holds ((- x.lo 0) * (- y.lo 0)) n)
  have e : (p + -x.lo 0) * (q + -y.lo 0) - -x.lo 0 * q - -y.lo 0 * p - -x.lo 0 * -y.lo 0 = p * q := by grind
  rw [e] at h2; exact h2

/-! ## Equal inputs give equal outputs -/

theorem add_congr {x x' y y' : Bracket} (hx : x ≈ x') (hy : y ≈ y') : add x y ≈ add x' y' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  obtain ⟨q, hq, hq'⟩ := shared_point_of_equal hy n
  exact ⟨p + q, add_holds hp hq, add_holds hp' hq'⟩

theorem neg_congr {x x' : Bracket} (hx : x ≈ x') : neg x ≈ neg x' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  exact ⟨-p, neg_holds hp, neg_holds hp'⟩

theorem mul_congr {x x' y y' : Bracket} (hx : x ≈ x') (hy : y ≈ y') : mul x y ≈ mul x' y' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  obtain ⟨q, hq, hq'⟩ := shared_point_of_equal hy n
  exact ⟨p * q, mul_holds hp hq, mul_holds hp' hq'⟩

/-! ## The usual laws, each from the same identity on fractions -/

theorem add_comm (x y : Bracket) : add x y ≈ add y x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n + y.lo n, add_holds (holds_lo x n) (holds_lo y n),
      by rw [show x.lo n + y.lo n = y.lo n + x.lo n by grind]; exact add_holds (holds_lo y n) (holds_lo x n)⟩

theorem add_assoc (x y z : Bracket) : add (add x y) z ≈ add x (add y z) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n + y.lo n + z.lo n, add_holds (add_holds (holds_lo x n) (holds_lo y n)) (holds_lo z n),
      by rw [show x.lo n + y.lo n + z.lo n = x.lo n + (y.lo n + z.lo n) by grind]
         exact add_holds (holds_lo x n) (add_holds (holds_lo y n) (holds_lo z n))⟩

theorem add_zero (x : Bracket) : add x (ofRat 0) ≈ x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n, by rw [show x.lo n = x.lo n + 0 by grind]; exact add_holds (holds_lo x n) (ofRat_holds 0 n),
      holds_lo x n⟩

theorem sub_self (x : Bracket) : sub x x ≈ ofRat 0 :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨0, by rw [show (0 : Rat) = x.lo n - x.lo n by grind]; exact sub_holds (holds_lo x n) (holds_lo x n),
      ofRat_holds 0 n⟩

theorem mul_comm (x y : Bracket) : mul x y ≈ mul y x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n * y.lo n, mul_holds (holds_lo x n) (holds_lo y n),
      by rw [show x.lo n * y.lo n = y.lo n * x.lo n by grind]; exact mul_holds (holds_lo y n) (holds_lo x n)⟩

theorem mul_assoc (x y z : Bracket) : mul (mul x y) z ≈ mul x (mul y z) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n * y.lo n * z.lo n, mul_holds (mul_holds (holds_lo x n) (holds_lo y n)) (holds_lo z n),
      by rw [show x.lo n * y.lo n * z.lo n = x.lo n * (y.lo n * z.lo n) by grind]
         exact mul_holds (holds_lo x n) (mul_holds (holds_lo y n) (holds_lo z n))⟩

theorem mul_one (x : Bracket) : mul x (ofRat 1) ≈ x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n, by rw [show x.lo n = x.lo n * 1 by grind]; exact mul_holds (holds_lo x n) (ofRat_holds 1 n),
      holds_lo x n⟩

theorem mul_add (x y z : Bracket) : mul x (add y z) ≈ add (mul x y) (mul x z) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨x.lo n * (y.lo n + z.lo n), mul_holds (holds_lo x n) (add_holds (holds_lo y n) (holds_lo z n)),
      by rw [show x.lo n * (y.lo n + z.lo n) = x.lo n * y.lo n + x.lo n * z.lo n by grind]
         exact add_holds (mul_holds (holds_lo x n) (holds_lo y n)) (mul_holds (holds_lo x n) (holds_lo z n))⟩

/-- Fractions as numbers multiply as fractions, exactly. -/
theorem mul_ofRat_equal (p q : Rat) : mul (ofRat p) (ofRat q) ≈ ofRat (p * q) :=
  (equal_ofRat_iff _ _).2 fun n => mul_holds (ofRat_holds p n) (ofRat_holds q n)

/-- Order respects equality. -/
theorem le_of_equal_le {x x' y y' : Bracket} (hx : x ≈ x') (hy : y ≈ y') (h : x ≤ y) : x' ≤ y' :=
  le_trans hx.2 (le_trans h hy.1)

/-- (x − y)(x + y) = x·x − y·y, from the same identity on fractions. -/
theorem mul_sub_add (x y : Bracket) : mul (sub x y) (add x y) ≈ sub (mul x x) (mul y y) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨(x.lo n - y.lo n) * (x.lo n + y.lo n),
      mul_holds (sub_holds (holds_lo x n) (holds_lo y n)) (add_holds (holds_lo x n) (holds_lo y n)),
      by rw [show (x.lo n - y.lo n) * (x.lo n + y.lo n) = x.lo n * x.lo n - y.lo n * y.lo n by grind]
         exact sub_holds (mul_holds (holds_lo x n) (holds_lo x n)) (mul_holds (holds_lo y n) (holds_lo y n))⟩

end Bracket

/-! ## Uses: two builds of e are one number, and exp 0 = 1 -/

open CircleOp.E CircleOp.Cube

theorem expTerm_one_mul_fact : ∀ k, expTerm 1 k * (fact k : Rat) = 1
  | 0 => by show (1 : Rat) * ((1 : Nat) : Rat) = 1; decide +kernel
  | k + 1 => by
    have ih := expTerm_one_mul_fact k
    have hk : ((k : Rat) + 1) ≠ 0 := by have := Rat.natCast_nonneg (a := k); grind
    have hw : ((k : Rat) + 1) * ((k : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hk
    show expTerm 1 k * (1 * ((k : Rat) + 1)⁻¹) * (((k + 1) * fact k : Nat) : Rat) = 1
    push_cast
    rw [show expTerm 1 k * (1 * ((k : Rat) + 1)⁻¹) * (((k : Rat) + 1) * (fact k : Rat))
      = (expTerm 1 k * (fact k : Rat)) * (((k : Rat) + 1) * ((k : Rat) + 1)⁻¹) by grind, ih, hw]
    decide +kernel

theorem expTerm_one (k : Nat) : expTerm 1 k = 1 / (fact k : Rat) := by
  have h := expTerm_one_mul_fact k
  have hf : (fact k : Rat) ≠ 0 := by
    have := fact_pos k
    have : (0 : Rat) < (fact k : Rat) := by exact_mod_cast this
    grind
  have hw : (fact k : Rat) * (fact k : Rat)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hf
  rw [Rat.div_def, Rat.one_mul]
  calc expTerm 1 k = expTerm 1 k * ((fact k : Rat) * (fact k : Rat)⁻¹) := by rw [hw]; grind
    _ = (expTerm 1 k * (fact k : Rat)) * (fact k : Rat)⁻¹ := by grind
    _ = (fact k : Rat)⁻¹ := by rw [h]; grind

/-- The series sum of exp at 1 is e's partial sum. -/
theorem expSum_one : ∀ L, expSum 1 L = rsum (fun k => 1 / (fact k : Rat)) L
  | 0 => rfl
  | L + 1 => by rw [expSum, rsum, expSum_one L, expTerm_one]

theorem expStart_one : expStart 1 = 4 := by decide +kernel

/-- **e = exp 1**: e built from 1/k! with upper cuts s + 1/(N!·N) (page 9.2.5.4) and exp built from its series with
    upper cuts sum + 2·next term (page 9.2.5.4.1) are the same number. One move: at every step both brackets hold
    the same partial sum. -/
theorem e_equal_exp_one : e ≈ exp 1 := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  have h1 : (exp 1).Holds n ((exp 1).lo n) := holds_lo _ n
  have h2 : e.Holds n (e.lo (n + 2)) := holds_lo_later e (by omega)
  refine ⟨(exp 1).lo n, ?_, h1⟩
  have eq : (exp 1).lo n = e.lo (n + 2) := by
    simp only [exp, show (0 : Rat) ≤ 1 by decide, ↓reduceDIte]
    show expSum 1 (n + expStart 1) = s (n + 2 + 1)
    rw [expStart_one, expSum_one]; rfl
  rw [eq]; exact h2

/-- exp 0 = 1 exactly: every bracket is [1, 1]. -/
theorem exp_zero_equal_one : exp 0 ≈ ofRat 1 := by
  rw [equal_ofRat_iff]
  intro n
  have t0 : ∀ k, expTerm 0 (k + 1) = 0 := by
    intro k; show expTerm 0 k * (0 * ((k : Rat) + 1)⁻¹) = 0; grind
  have s0 : ∀ L, expSum 0 (L + 1) = 1 := by
    intro L; induction L with
    | zero => show (0 : Rat) + 1 = 1; decide +kernel
    | succ L ih => rw [expSum, ih, t0]; decide +kernel
  simp only [exp, show (0 : Rat) ≤ 0 by decide, ↓reduceDIte]
  have hs : n + expStart 0 = (n + expStart 0 - 1) + 1 := by
    have : 1 ≤ expStart 0 := by unfold expStart; omega
    omega
  constructor
  · show expSum 0 (n + expStart 0) ≤ 1
    rw [hs, s0]; decide +kernel
  · show 1 ≤ expSum 0 (n + expStart 0) + 2 * expTerm 0 (n + expStart 0)
    rw [hs, s0, t0]; decide +kernel

/-! ## A number from cuts that never cross

(Moved here from page 9.2.5.4.10, cos of a number, Dec 13, 2026, so the integral of a number curve, page 9.2.5.4.16,
can use it too.) -/

/-- The largest of a 0, …, a n. -/
def runMax (a : Nat → Rat) : Nat → Rat
  | 0 => a 0
  | n + 1 => if runMax a n ≤ a (n + 1) then a (n + 1) else runMax a n

/-- The smallest of b 0, …, b n. -/
def runMin (b : Nat → Rat) : Nat → Rat
  | 0 => b 0
  | n + 1 => if b (n + 1) ≤ runMin b n then b (n + 1) else runMin b n

theorem le_runMax (a : Nat → Rat) : ∀ n k, k ≤ n → a k ≤ runMax a n
  | 0, k, h => by have : k = 0 := by omega
                  subst this; exact Rat.le_refl
  | n + 1, k, h => by
    have ih := le_runMax a n
    simp only [runMax]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by omega); split <;> grind
    · have : k = n + 1 := by omega
      subst this; split <;> grind

theorem runMax_le (a : Nat → Rat) {p : Rat} : ∀ n, (∀ k, k ≤ n → a k ≤ p) → runMax a n ≤ p
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := runMax_le a n (fun k hk => h k (by omega))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMax]; split <;> grind

theorem runMin_le (b : Nat → Rat) : ∀ n k, k ≤ n → runMin b n ≤ b k
  | 0, k, h => by have : k = 0 := by omega
                  subst this; exact Rat.le_refl
  | n + 1, k, h => by
    have ih := runMin_le b n
    simp only [runMin]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by omega); split <;> grind
    · have : k = n + 1 := by omega
      subst this; split <;> grind

theorem le_runMin (b : Nat → Rat) {p : Rat} : ∀ n, (∀ k, k ≤ n → p ≤ b k) → p ≤ runMin b n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := le_runMin b n (fun k hk => h k (by omega))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMin]; split <;> grind

/-- A number from cuts a k (below) and b j (above) that never cross and close in: the lower cut at step n is the
    largest a so far, the upper cut the smallest b so far. Familiar name: the completeness of nested intervals,
    here only for cuts already known to close (no choice, no limit taken). -/
def ofConsistentCuts (a b : Nat → Rat) (hab : ∀ k j, a k ≤ b j) (hw : ∀ ε : Rat, 0 < ε → ∃ k, b k - a k ≤ ε) :
    Bracket where
  lo := runMax a
  hi := runMin b
  lo_le_hi n := runMax_le a n (fun k _ => le_runMin b n (fun j _ => hab k j))
  lo_up n := runMax_le a n (fun k hk => le_runMax a (n + 1) k (by omega))
  hi_down n := le_runMin b n (fun k hk => runMin_le b (n + 1) k (by omega))
  narrows ε hε := by
    obtain ⟨k, hk⟩ := hw ε hε
    have := le_runMax a k k (Nat.le_refl k)
    have := runMin_le b k k (Nat.le_refl k)
    exact ⟨k, by grind⟩

/-- A fraction that sits between a k and b k for every k ≤ n is inside the step-n bracket. -/
theorem ofConsistentCuts_holds (a b : Nat → Rat) hab hw {n : Nat} {p : Rat}
    (h : ∀ k, k ≤ n → a k ≤ p ∧ p ≤ b k) : (ofConsistentCuts a b hab hw).Holds n p :=
  ⟨runMax_le a n (fun k hk => (h k hk).1), le_runMin b n (fun k hk => (h k hk).2)⟩

end Moves.Limits
