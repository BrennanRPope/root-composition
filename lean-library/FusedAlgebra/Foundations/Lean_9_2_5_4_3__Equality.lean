/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality: equality of numbers (tree 9.2.5.4.3)

  Added Dec 12, 2026: when two numbers are equal. A number is its brackets of fractions (page 9.2.5.4). Two numbers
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
  sequences. Ours: the same on brackets of fractions in core Lean; the quotient itself (equal brackets glued into one number) is page 9.2.5.4.53. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_2__Arithmetic
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits

open Bracket

namespace Bracket

section Generic
variable {α : Type} [Sub α] [Zero α] [LE α] [LT α]

/-- **Equal numbers**: each is at most the other (brackets over any ordered type with a subtraction and a zero). -/
def Equal (x y : Bracket α) : Prop := x ≤ y ∧ y ≤ x

instance : HasEquiv (Bracket α) := ⟨Equal⟩

/-- A point p sits inside x's bracket at step n. -/
def Holds (x : Bracket α) (n : Nat) (p : α) : Prop := x.lo n ≤ p ∧ p ≤ x.hi n

theorem equal_refl (x : Bracket α) : x ≈ x := ⟨le_refl x, le_refl x⟩

theorem equal_symm {x y : Bracket α} (h : x ≈ y) : y ≈ x := ⟨h.2, h.1⟩

end Generic

section Points
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem holds_lo (x : Bracket α) (n : Nat) : x.Holds n (x.lo n) := ⟨OrderedFieldFacts.le_refl, x.lo_le_hi n⟩

/-- A later lower cut is still inside an earlier bracket. -/
theorem holds_lo_later (x : Bracket α) {n m : Nat} (h : n ≤ m) : x.Holds n (x.lo m) :=
  ⟨x.lo_mono h, x.lo_le_hi_any m n⟩

/-- **yield equal by close points at every step** (move, query level; merged Dec 13, 2026 with *yield equal by
    shared point at every step*, which is now its gap-zero setting below).

    Plain words: two numbers built as shrinking brackets are the same number if, at every step, you can always find
    a point in each bracket with the two points as close together as you like.

    Formal: if for every step n and every ε > 0 there are p ∈ [x.lo n, x.hi n] and q ∈ [y.lo n, y.hi n] with
    |p − q| ≤ ε, then x ≈ y (each is at most the other at every step).

    Familiar names: nested intervals, and Cauchy sequences whose difference goes to 0 (Mathlib builds `Real` as
    their quotient). Settings: gap zero, p = q, is `yield_equal_by_shared_point_at_every_step`.

    Example: `exp_add_equal_mul` (exp (a + b) = exp a · exp b) closes the gap between the partial sums. -/
theorem yield_equal_by_close_points_at_every_step (x y : Bracket α)
    (h : ∀ n (ε : α), 0 < ε → ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p ≤ q + ε ∧ q ≤ p + ε) : x ≈ y := by
  constructor
  · intro n
    by_cases hc : x.lo n ≤ y.hi n
    · exact hc
    · obtain ⟨p, q, hp, hq, h1, _⟩ := h n ((x.lo n - y.hi n) / 2) (by constructive_linarith)
      have := hp.1; have := hq.2; constructive_linarith
  · intro n
    by_cases hc : y.lo n ≤ x.hi n
    · exact hc
    · obtain ⟨p, q, hp, hq, _, h2⟩ := h n ((y.lo n - x.hi n) / 2) (by constructive_linarith)
      have := hp.2; have := hq.1; constructive_linarith

/-- **yield equal by shared point at every step** (named setting of *yield equal by close points at every step*,
    gap zero; kept by name, Dec 13, 2026).

    Plain words: if at every step one fraction sits inside both brackets, the two numbers are equal.

    Formal: (∀ n, ∃ p, x.Holds n p ∧ y.Holds n p) → x ≈ y; the close-points move with q = p.

    Example: `equal_iff_shared_point` uses it for one direction. -/
theorem yield_equal_by_shared_point_at_every_step (x y : Bracket α)
    (h : ∀ n, ∃ p, x.Holds n p ∧ y.Holds n p) : x ≈ y :=
  yield_equal_by_close_points_at_every_step x y fun n ε hε => by
    obtain ⟨p, hx, hy⟩ := h n
    exact ⟨p, p, hx, hy, by constructive_linarith, by constructive_linarith⟩

/-- Equal numbers share a point at every step: the larger of the two lower cuts. -/
theorem shared_point_of_equal {x y : Bracket α} (h : x ≈ y) (n : Nat) : ∃ p, x.Holds n p ∧ y.Holds n p := by
  have h1 := h.1 n; have h2 := h.2 n
  have a := x.lo_le_hi n; have b := y.lo_le_hi n
  refine ⟨if x.lo n ≤ y.lo n then y.lo n else x.lo n, ?_, ?_⟩ <;> split <;> constructor <;> constructive_linarith

theorem equal_iff_shared_point (x y : Bracket α) : x ≈ y ↔ ∀ n, ∃ p, x.Holds n p ∧ y.Holds n p :=
  ⟨fun h => shared_point_of_equal h, yield_equal_by_shared_point_at_every_step x y⟩

/-- A number equals the fraction q exactly when q is inside every bracket. -/
theorem equal_ofRat_iff (x : Bracket α) (q : α) : x ≈ ofRat q ↔ ∀ n, x.Holds n q :=
  ⟨fun h n => ⟨h.1 n, h.2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

theorem equal_trans {x y z : Bracket α} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-! ## Every operation keeps the points -/

theorem ofRat_holds (q : α) (n : Nat) : (ofRat q).Holds n q := ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl⟩

theorem add_holds {x y : Bracket α} {n : Nat} {p q : α} (hp : x.Holds n p) (hq : y.Holds n q) :
    (add x y).Holds n (p + q) := by
  obtain ⟨a, b⟩ := hp; obtain ⟨c, d⟩ := hq
  constructor
  · show x.lo n + y.lo n ≤ p + q; constructive_linarith
  · show p + q ≤ x.hi n + y.hi n; constructive_linarith

theorem neg_holds {x : Bracket α} {n : Nat} {p : α} (hp : x.Holds n p) : (neg x).Holds n (-p) := by
  obtain ⟨a, b⟩ := hp
  constructor
  · show - x.hi n ≤ -p; constructive_linarith
  · show -p ≤ - x.lo n; constructive_linarith

theorem sub_holds {x y : Bracket α} {n : Nat} {p q : α} (hp : x.Holds n p) (hq : y.Holds n q) :
    (sub x y).Holds n (p - q) := by
  have := add_holds hp (neg_holds hq)
  rw [show p - q = p + -q by constructive_linarith]; exact this

theorem scale_holds (c : α) {x : Bracket α} {n : Nat} {p : α} (hp : x.Holds n p) :
    (scale c x).Holds n (c * p) := by
  obtain ⟨a, b⟩ := hp
  unfold scale
  split
  · rename_i hc
    exact ⟨yield_product_monotone_in_one_input .weak .second a hc, yield_product_monotone_in_one_input .weak .second b hc⟩
  · rename_i hc
    have hc' : 0 ≤ -c := by constructive_linarith
    have h1 : -c * x.lo n ≤ -c * p := yield_product_monotone_in_one_input .weak .second a hc'
    have h2 : -c * p ≤ -c * x.hi n := yield_product_monotone_in_one_input .weak .second b hc'
    constructor
    · show - (-c * x.hi n) ≤ c * p; constructive_linarith
    · show c * p ≤ - (-c * x.lo n); constructive_linarith

theorem mulOfNonneg_holds {x y : Bracket α} (hx hy) {n : Nat} {p q : α} (hp : x.Holds n p) (hq : y.Holds n q) :
    (mulOfNonneg x y hx hy).Holds n (p * q) := by
  obtain ⟨a, b⟩ := hp; obtain ⟨c, d⟩ := hq
  have x0 := OrderedFieldFacts.le_trans hx (x.lo_mono (Nat.zero_le n))
  have y0 := OrderedFieldFacts.le_trans hy (y.lo_mono (Nat.zero_le n))
  constructor
  · show x.lo n * y.lo n ≤ p * q
    exact OrderedFieldFacts.le_trans (yield_product_monotone_in_one_input .weak .first a y0)
      (yield_product_monotone_in_one_input .weak .second c (OrderedFieldFacts.le_trans x0 a))
  · show p * q ≤ x.hi n * y.hi n
    exact OrderedFieldFacts.le_trans (yield_product_monotone_in_one_input .weak .first b (OrderedFieldFacts.le_trans y0 c))
      (yield_product_monotone_in_one_input .weak .second d (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_trans x0 a) b))

theorem mul_holds {x y : Bracket α} {n : Nat} {p q : α} (hp : x.Holds n p) (hq : y.Holds n q) :
    (mul x y).Holds n (p * q) := by
  have h1 := mulOfNonneg_holds (slide_nonneg x) (slide_nonneg y)
    (add_holds hp (ofRat_holds (- x.lo 0) n)) (add_holds hq (ofRat_holds (- y.lo 0) n))
  have h2 := sub_holds (sub_holds (sub_holds h1 (scale_holds (- x.lo 0) hq)) (scale_holds (- y.lo 0) hp))
    (ofRat_holds ((- x.lo 0) * (- y.lo 0)) n)
  have e : (p + -x.lo 0) * (q + -y.lo 0) - -x.lo 0 * q - -y.lo 0 * p - -x.lo 0 * -y.lo 0 = p * q := by constructive_linarith
  rw [e] at h2; exact h2

/-! ## Identities of numbers from identities of fractions -/

/-- Multiplying by a fraction is stretching by it: c·x with c read as a number is `scale c x`. -/
theorem mul_ofRat_eq_scale (c : α) (x : Bracket α) : mul (ofRat c) x ≈ scale c x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * x.lo n, mul_holds (ofRat_holds c n) ⟨OrderedFieldFacts.le_refl, x.lo_le_hi n⟩,
      scale_holds c ⟨OrderedFieldFacts.le_refl, x.lo_le_hi n⟩⟩

/-- Two numbers that hold the same fraction at every step are equal (the shared-point move,
    with the two fractions named separately so a fraction identity can join them). -/
theorem equal_of_points {x y : Bracket α} (h : ∀ n, ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p = q) : x ≈ y :=
  yield_equal_by_shared_point_at_every_step x y fun n => by
    obtain ⟨p, q, hp, hq, e⟩ := h n; exact ⟨p, hp, e ▸ hq⟩

/-- Walk a number's build (sums, differences, products, scalings, fractions) down to points at step n. -/
macro "holds_chain" : tactic => `(tactic| repeat (first
  | with_reducible apply sub_holds | with_reducible apply add_holds | with_reducible apply mul_holds
  | with_reducible apply neg_holds | with_reducible apply scale_holds | with_reducible apply ofRat_holds
  | apply holds_lo))

/-- An identity of numbers that is an identity of fractions at every step: both sides are walked
    down to fractions at step n (`holds_chain`) and the fractions are matched by `constructive_ring` (no choice), then by the linear prover both ways (no choice; it reads
    division by a whole number as a fraction coefficient), and by `grind` only where neither can. -/
macro "bracket_ring" : tactic =>
  `(tactic| (apply equal_of_points; intro n; apply Exists.intro; apply Exists.intro; refine ⟨?ha, ?hb, ?hc⟩; (case ha => holds_chain); (case hb => holds_chain); (case hc => first | constructive_ring | (apply Std.IsPartialOrder.le_antisymm _ _ <;> constructive_linarith) | constructive_arith)))

/-! ## Equal inputs give equal outputs -/

theorem add_congr {x x' y y' : Bracket α} (hx : x ≈ x') (hy : y ≈ y') : add x y ≈ add x' y' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  obtain ⟨q, hq, hq'⟩ := shared_point_of_equal hy n
  exact ⟨p + q, add_holds hp hq, add_holds hp' hq'⟩

theorem neg_congr {x x' : Bracket α} (hx : x ≈ x') : neg x ≈ neg x' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  exact ⟨-p, neg_holds hp, neg_holds hp'⟩

theorem mul_congr {x x' y y' : Bracket α} (hx : x ≈ x') (hy : y ≈ y') : mul x y ≈ mul x' y' := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨p, hp, hp'⟩ := shared_point_of_equal hx n
  obtain ⟨q, hq, hq'⟩ := shared_point_of_equal hy n
  exact ⟨p * q, mul_holds hp hq, mul_holds hp' hq'⟩

theorem sub_congr {x x' y y' : Bracket α} (hx : x ≈ x') (hy : y ≈ y') : sub x y ≈ sub x' y' :=
  add_congr hx (neg_congr hy)

/-! ## The usual laws, each from the same identity on fractions -/

theorem add_comm (x y : Bracket α) : add x y ≈ add y x := by
  bracket_ring

theorem add_assoc (x y z : Bracket α) : add (add x y) z ≈ add x (add y z) := by
  bracket_ring

theorem add_zero (x : Bracket α) : add x (ofRat (0 : α)) ≈ x := by
  bracket_ring

theorem sub_self (x : Bracket α) : sub x x ≈ ofRat (0 : α) := by
  bracket_ring

theorem mul_comm (x y : Bracket α) : mul x y ≈ mul y x := by
  bracket_ring

theorem mul_assoc (x y z : Bracket α) : mul (mul x y) z ≈ mul x (mul y z) := by
  bracket_ring

theorem mul_one (x : Bracket α) : mul x (ofRat (1 : α)) ≈ x := by
  bracket_ring

/-- Multiplying a sum of brackets multiplies each part: x·(y + z) ≈ x·y + x·z, equal as limits. -/
theorem mul_add (x y z : Bracket α) : mul x (add y z) ≈ add (mul x y) (mul x z) := by
  bracket_ring

/-- Fractions as numbers multiply as fractions, exactly. -/
theorem mul_ofRat_equal (p q : α) : mul (ofRat p) (ofRat q) ≈ ofRat (p * q) :=
  (equal_ofRat_iff _ _).2 fun n => mul_holds (ofRat_holds p n) (ofRat_holds q n)

/-- Order respects equality. -/
theorem le_of_equal_le {x x' y y' : Bracket α} (hx : x ≈ x') (hy : y ≈ y') (h : x ≤ y) : x' ≤ y' :=
  le_trans hx.2 (le_trans h hy.1)

/-- (x − y)(x + y) = x·x − y·y, from the same identity on fractions. -/
theorem mul_sub_add (x y : Bracket α) : mul (sub x y) (add x y) ≈ sub (mul x x) (mul y y) := by
  bracket_ring

end Points

end Bracket

/-! ## Uses: two builds of e are one number, and exp (0 : Rat) = 1 -/

open CircleOp.E CircleOp.Cube

section Uses
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem expTerm_one_mul_fact : ∀ k, expTerm (1 : α) k * (fact k : α) = 1
  | 0 => by
    show (1 : α) * ((1 : Nat) : α) = 1
    rw [Semiring.natCast_one]; constructive_ring
  | k + 1 => by
    have ih := expTerm_one_mul_fact k
    have h0 : (0 : α) < (k : α) + 1 := by
      have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
    have hk : ((k : α) + 1) ≠ 0 := OrderedFieldFacts.ne_of_gt h0
    have hw : ((k : α) + 1) * ((k : α) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hk
    show expTerm (1 : α) k * (1 * ((k : α) + 1)⁻¹) * (((k + 1) * fact k : Nat) : α) = 1
    rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    rw [show expTerm (1 : α) k * (1 * ((k : α) + 1)⁻¹) * (((k : α) + 1) * (fact k : α))
      = (expTerm (1 : α) k * (fact k : α)) * (((k : α) + 1) * ((k : α) + 1)⁻¹) by constructive_ring, ih, hw]
    constructive_ring

theorem expTerm_one (k : Nat) : expTerm (1 : α) k = 1 / (fact k : α) := by
  have h := expTerm_one_mul_fact (α := α) k
  have h0 : (0 : α) < (fact k : α) := (OrderedFieldFacts.natCast_pos (α := α)).mpr (fact_pos k)
  have hw : (fact k : α) * (fact k : α)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt h0)
  rw [Field.div_eq_mul_inv]
  calc expTerm (1 : α) k = expTerm (1 : α) k * ((fact k : α) * (fact k : α)⁻¹) := by rw [hw]; constructive_ring
    _ = (expTerm (1 : α) k * (fact k : α)) * (fact k : α)⁻¹ := by constructive_ring
    _ = 1 * (fact k : α)⁻¹ := by rw [h]

/-- The series sum of exp at 1 is e's partial sum. -/
theorem expSum_one : ∀ L, expSum (1 : α) L = rsum (fun k => 1 / (fact k : α)) L
  | 0 => rfl
  | L + 1 => by rw [expSum, rsum, expSum_one L, expTerm_one]

/-- exp 0 = 1 exactly: every bracket is [1, 1]. -/
theorem exp_zero_equal_one : exp (0 : α) ≈ ofRat (1 : α) := by
  rw [equal_ofRat_iff]
  intro n
  have t0 : ∀ k, expTerm (0 : α) (k + 1) = 0 := by
    intro k; show expTerm (0 : α) k * (0 * ((k : α) + 1)⁻¹) = 0; constructive_ring
  have s0 : ∀ L, expSum (0 : α) (L + 1) = 1 := by
    intro L; induction L with
    | zero => show (0 : α) + 1 = 1; constructive_ring
    | succ L ih => rw [expSum, ih, t0]; constructive_ring
  simp only [exp, OrderedFieldFacts.le_refl, ↓reduceDIte]
  have h1 : 1 ≤ expStart (0 : α) := Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)
  have hs : n + expStart (0 : α) = (n + expStart (0 : α) - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.le_trans h1 (Nat.le_add_left _ n))).symm
  constructor
  · show expSum (0 : α) (n + expStart (0 : α)) ≤ 1
    rw [hs, s0]; exact OrderedFieldFacts.le_refl
  · show 1 ≤ expSum (0 : α) (n + expStart (0 : α)) + 2 * expTerm (0 : α) (n + expStart (0 : α))
    rw [hs, s0, t0]
    exact (show (1 : α) = 1 + 2 * 0 by constructive_ring) ▸ OrderedFieldFacts.le_refl

end Uses

theorem expStart_one : expStart (1 : Fraction) = 4 := by decide +kernel

/-- **e = exp 1**: e built from 1/k! with upper cuts s + 1/(N!·N) (page 9.2.5.4) and exp built from its series with
    upper cuts sum + 2·next term (page 9.2.5.4.1) are the same number. One move: at every step both brackets hold
    the same partial sum. -/
theorem e_equal_exp_one : e ≈ exp (1 : Fraction) := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  have h1 : (exp (1 : Fraction)).Holds n ((exp (1 : Fraction)).lo n) := holds_lo _ n
  have h2 : (e : Bracket Fraction).Holds n ((e : Bracket Fraction).lo (n + 2)) := holds_lo_later (e : Bracket Fraction) (by constructive_linarith)
  refine ⟨(exp (1 : Fraction)).lo n, ?_, h1⟩
  have eq : (exp (1 : Fraction)).lo n = e.lo (n + 2) := by
    simp only [exp, show (0 : Fraction) ≤ 1 by decide, ↓reduceDIte]
    show expSum (1 : Fraction) (n + expStart (1 : Fraction)) = s (n + 2 + 1)
    rw [expStart_one, expSum_one]; rfl
  rw [eq]; exact h2

/-! ## A number from cuts that never cross

(Moved here from page 9.2.5.4.10, cos of a number, Dec 13, 2026, so the integral of a number curve, page 9.2.5.4.16,
can use it too.) -/

section Cuts
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The largest of a 0, …, a n. -/
def runMax (a : Nat → α) : Nat → α
  | 0 => a 0
  | n + 1 => if runMax a n ≤ a (n + 1) then a (n + 1) else runMax a n

/-- The smallest of b 0, …, b n. -/
def runMin (b : Nat → α) : Nat → α
  | 0 => b 0
  | n + 1 => if b (n + 1) ≤ runMin b n then b (n + 1) else runMin b n

theorem le_runMax (a : Nat → α) : ∀ n k, k ≤ n → a k ≤ runMax a n
  | 0, k, h => by have : k = 0 := by constructive_linarith
                  subst this; exact OrderedFieldFacts.le_refl
  | n + 1, k, h => by
    have ih := le_runMax a n
    simp only [runMax]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by constructive_linarith); split <;> constructive_linarith
    · have : k = n + 1 := by constructive_linarith
      subst this; split <;> constructive_linarith

theorem runMax_le (a : Nat → α) {p : α} : ∀ n, (∀ k, k ≤ n → a k ≤ p) → runMax a n ≤ p
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := runMax_le a n (fun k hk => h k (by constructive_linarith))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMax]; split <;> constructive_linarith

theorem runMin_le (b : Nat → α) : ∀ n k, k ≤ n → runMin b n ≤ b k
  | 0, k, h => by have : k = 0 := by constructive_linarith
                  subst this; exact OrderedFieldFacts.le_refl
  | n + 1, k, h => by
    have ih := runMin_le b n
    simp only [runMin]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by constructive_linarith); split <;> constructive_linarith
    · have : k = n + 1 := by constructive_linarith
      subst this; split <;> constructive_linarith

theorem le_runMin (b : Nat → α) {p : α} : ∀ n, (∀ k, k ≤ n → p ≤ b k) → p ≤ runMin b n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := le_runMin b n (fun k hk => h k (by constructive_linarith))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMin]; split <;> constructive_linarith

/-- A number from cuts a k (below) and b j (above) that never cross and close in: the lower cut at step n is the
    largest a so far, the upper cut the smallest b so far. Familiar name: the completeness of nested intervals,
    here only for cuts already known to close (no choice, no limit taken). -/
def ofConsistentCuts (a b : Nat → α) (hab : ∀ k j, a k ≤ b j) (hw : ∀ ε : α, 0 < ε → ∃ k, b k - a k ≤ ε) :
    Bracket α where
  lo := runMax a
  hi := runMin b
  lo_le_hi n := runMax_le a n (fun k _ => le_runMin b n (fun j _ => hab k j))
  lo_up n := runMax_le a n (fun k hk => le_runMax a (n + 1) k (by constructive_linarith))
  hi_down n := le_runMin b n (fun k hk => runMin_le b (n + 1) k (by constructive_linarith))
  narrows ε hε := by
    obtain ⟨k, hk⟩ := hw ε hε
    have := le_runMax a k k (Nat.le_refl k)
    have := runMin_le b k k (Nat.le_refl k)
    exact ⟨k, by constructive_linarith⟩

/-- A fraction that sits between a k and b k for every k ≤ n is inside the step-n bracket. -/
theorem ofConsistentCuts_holds (a b : Nat → α) hab hw {n : Nat} {p : α}
    (h : ∀ k, k ≤ n → a k ≤ p ∧ p ≤ b k) : (ofConsistentCuts a b hab hw).Holds n p :=
  ⟨runMax_le a n (fun k hk => (h k hk).1), le_runMin b n (fun k hk => (h k hk).2)⟩

end Cuts

end Moves.Limits
