/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_12__GolfAMGM: proof golf, AM–GM for n numbers in moves (tree 9.2.5.3.12)

  The first of the proof-golf bounds (Dec 11, 2026): proofs that bound a quantity rather than count zeros, most
  fundamental first.

  AM–GM: n numbers that are not negative multiply to at most their mean to the n-th power. The proof in moves is one
  new candidate move, used once per number:

  * **yield power curve above tangent line** (candidate): the power curve y = t^(n+1) sits above its tangent line. At t = a the
    tangent reaches a^n·((n+1)·b − n·a) at t = b, and the curve reaches b^(n+1). One induction; each step adds
    (n+1)·a^n·(b − a)², a square times something not negative. This is Bernoulli's inequality in tangent form.

  Add one number x to a list whose mean is a; the new mean is b. Then (n+1)·b − n·a is exactly x, so the tangent at
  the old mean, read at the new mean, is a^n·x. The tangent move says that is at most b^(n+1), and the old list's
  product is at most a^n. So each number that joins keeps the product under the mean's power: no case split, no
  ordering of the numbers.

  Known math: AM–GM (Cauchy 1821 for n numbers; this route through Bernoulli is standard). Core Lean only, no
  `sorry`, no axiom of choice; stated over any ordered field.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.ProofGolf.AMGM
open Moves.Missing Lean.Grind

section AMGM
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast

/-- **yield power curve above tangent line** (candidate): for a, b not negative, the curve t^(n+1) at b is at least its tangent line
    at a, read at b.
    Plain words: The power curve t^(n+1) sits above each of its tangent lines.
    Formal: for 0 ≤ a, 0 ≤ b and every n: aⁿ·((n + 1)·b − n·a) ≤ b^(n+1), the tangent to t^(n+1) at a, read at b.
Mathlib: `one_add_mul_le_pow` (Bernoulli). -/
theorem yield_power_curve_above_tangent_line {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat, a ^ n * ((n + 1) * b - n * a) ≤ b ^ (n + 1)
  | 0 => by
    rw [Semiring.pow_zero, Semiring.natCast_zero, view_as_power_with_one_factor_split_off, Semiring.pow_zero]
    exact OrderedFieldFacts.le_of_eq (by constructive_ring)
  | n + 1 => by
    have ih : a ^ n * ((n + 1) * b - n * a) * b ≤ b ^ (n + 1) * b :=
      yield_product_monotone_in_one_input .weak .first (yield_power_curve_above_tangent_line ha hb n) hb
    have hn : (0 : K) ≤ (n : K) + 1 :=
      OrderedFieldFacts.add_nonneg OrderedFieldFacts.natCast_nonneg (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
    have hsq : 0 ≤ a ^ n * ((n + 1) * ((b - a) * (b - a))) :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero_power .weak ha) (yield_product_keeps_sign_above_zero .weak hn (OrderedFieldFacts.mul_self_nonneg _))
    rw [view_as_power_with_one_factor_split_off a n, view_as_power_with_one_factor_split_off b (n + 1), Semiring.natCast_succ,
      show a ^ n * a * (((n : K) + 1 + 1) * b - ((n : K) + 1) * a) =
        a ^ n * ((n + 1) * b - n * a) * b - a ^ n * ((n + 1) * ((b - a) * (b - a))) by constructive_ring]
    constructive_linarith

/-- The mean of a list. -/
def mean (l : List K) : K := l.sum / l.length

theorem sum_nonneg : ∀ {l : List K}, (∀ y ∈ l, 0 ≤ y) → 0 ≤ l.sum
  | [], _ => OrderedFieldFacts.le_refl
  | y :: l, h => by
    have := sum_nonneg (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have := h y List.mem_cons_self; simp only [List.sum_cons]; constructive_linarith

theorem mean_nonneg {l : List K} (h : ∀ y ∈ l, 0 ≤ y) : 0 ≤ mean l := by
  have := sum_nonneg h
  have : (0 : K) ≤ (l.length : K)⁻¹ := OrderedFieldFacts.inv_nonneg_of_nonneg OrderedFieldFacts.natCast_nonneg
  unfold mean; rw [Field.div_eq_mul_inv]; exact yield_product_keeps_sign_above_zero .weak ‹_› this

/-- A positive c times z over c is z. -/
private theorem mul_div_cancel_pos {c z : K} (hc : 0 < c) : c * (z / c) = z := by
  have hc' : c ≠ 0 := fun h => OrderedFieldFacts.lt_irrefl (0 : K) (h ▸ hc)
  rw [Field.div_eq_mul_inv]
  calc c * (z * c⁻¹) = z * (c * c⁻¹) := by constructive_ring
    _ = z := by rw [Field.mul_inv_cancel hc']; constructive_ring

/-- **AM–GM, by the tangent**: numbers that are not negative multiply to at most their mean to the power of how
    many there are. -/
theorem am_gm (x : K) (t : List K) (h : ∀ y ∈ x :: t, 0 ≤ y) :
    (x :: t).prod ≤ mean (x :: t) ^ (x :: t).length := by
  induction t generalizing x with
  | nil =>
    show x * 1 ≤ ((x + 0) / ((0 + 1 : Nat) : K)) ^ (0 + 1)
    rw [Semiring.natCast_succ, Semiring.natCast_zero, view_as_power_with_one_factor_split_off, Semiring.pow_zero,
      show (x + 0) / ((0 : K) + 1) = (0 + 1) * ((x + 0) / (0 + 1)) by constructive_ring,
      mul_div_cancel_pos (by constructive_linarith)]
    exact OrderedFieldFacts.le_of_eq (by constructive_ring)
  | cons y t ih =>
    have ht := ih y (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have k := yield_power_curve_above_tangent_line (mean_nonneg fun z hz => h z (List.mem_cons_of_mem _ hz)) (mean_nonneg h)
      (y :: t).length
    have hL : (0 : K) < ((t.length + 1 : Nat) : K) := OrderedFieldFacts.natCast_pos.2 (Nat.succ_pos _)
    have hL1 : (0 : K) < ((t.length + 1 : Nat) : K) + 1 := by constructive_linarith
    have e : (((y :: t).length : Nat) + 1 : K) * mean (x :: y :: t) - ((y :: t).length : K) * mean (y :: t) = x := by
      show ((t.length + 1 : Nat) + 1 : K) * ((x + (y + t.sum)) / ((t.length + 1 + 1 : Nat) : K)) -
        ((t.length + 1 : Nat) : K) * ((y + t.sum) / ((t.length + 1 : Nat) : K)) = x
      rw [Semiring.natCast_succ (t.length + 1), mul_div_cancel_pos hL1, mul_div_cancel_pos hL]; constructive_ring
    rw [e] at k
    have hx : x * (y :: t).prod ≤ x * mean (y :: t) ^ (y :: t).length :=
      yield_product_monotone_in_one_input .weak .second ht (h x List.mem_cons_self)
    show x * (y :: t).prod ≤ mean (x :: y :: t) ^ ((y :: t).length + 1)
    rw [show x * mean (y :: t) ^ (y :: t).length = mean (y :: t) ^ (y :: t).length * x by constructive_ring] at hx
    exact OrderedFieldFacts.le_trans hx k

end AMGM

/-- The picture's numbers: 1, 2 and 6 have mean 3, and 1·2·6 = 12 is at most 3³ = 27. -/
example : ([1, 2, 6] : List Rat).prod ≤ mean [1, 2, 6] ^ 3 := am_gm 1 [2, 6] (by decide)

end Moves.ProofGolf.AMGM
