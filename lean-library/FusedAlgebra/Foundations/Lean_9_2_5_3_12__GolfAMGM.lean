/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_12__GolfAMGM: proof golf, AM–GM for n numbers in moves (tree 9.2.5.3.12)

  Brennan, Dec 11, 2026 (call): "let's see if we can work on proofs that are a little bit more like this. In the
  sense that we need to prove bounds as opposed to count zeros." The first bounds hole, most fundamental first.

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
  `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.ProofGolf.AMGM
open Moves.Missing

/-- **yield power curve above tangent line** (candidate): for a, b not negative, the curve t^(n+1) at b is at least its tangent line
    at a, read at b.
    Plain words: The power curve t^(n+1) sits above each of its tangent lines.
    Formal: for 0 ≤ a, 0 ≤ b and every n: aⁿ·((n + 1)·b − n·a) ≤ b^(n+1), the tangent to t^(n+1) at a, read at b.
Mathlib: `one_add_mul_le_pow` (Bernoulli). -/
theorem yield_power_curve_above_tangent_line {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat, a ^ n * ((n + 1) * b - n * a) ≤ b ^ (n + 1)
  | 0 => by simp; constructive_linarith
  | n + 1 => by
    have ih := yield_product_monotone_in_one_input .weak .first (yield_power_curve_above_tangent_line ha hb n) hb
    have hsq : 0 ≤ a ^ n * ((n + 1) * ((b - a) * (b - a))) :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero_power .weak ha) (yield_product_keeps_sign_above_zero .weak (by grind) (sq_nonneg _))
    rw [view_as_power_with_one_factor_split_off a n, view_as_power_with_one_factor_split_off b (n + 1)]; push_cast; grind

/-- The mean of a list of fractions. -/
def mean (l : List Rat) : Rat := l.sum / l.length

theorem sum_nonneg : ∀ {l : List Rat}, (∀ y ∈ l, 0 ≤ y) → 0 ≤ l.sum
  | [], _ => by simp
  | y :: l, h => by
    have := sum_nonneg (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have := h y List.mem_cons_self; simp only [List.sum_cons]; constructive_linarith

theorem mean_nonneg {l : List Rat} (h : ∀ y ∈ l, 0 ≤ y) : 0 ≤ mean l := by
  have := sum_nonneg h
  have : (0 : Rat) ≤ (l.length : Rat)⁻¹ := Lean.Grind.Field.IsOrdered.inv_nonneg_iff.2 (by exact_mod_cast Nat.zero_le _)
  unfold mean; rw [Rat.div_def]; exact yield_product_keeps_sign_above_zero .weak ‹_› this

/-- **AM–GM, by the tangent**: numbers that are not negative multiply to at most their mean to the power of how
    many there are. -/
theorem am_gm (x : Rat) (t : List Rat) (h : ∀ y ∈ x :: t, 0 ≤ y) :
    (x :: t).prod ≤ mean (x :: t) ^ (x :: t).length := by
  induction t generalizing x with
  | nil => simp [mean]; constructive_linarith
  | cons y t ih =>
    have ht := ih y (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have k := yield_power_curve_above_tangent_line (mean_nonneg fun z hz => h z (List.mem_cons_of_mem _ hz)) (mean_nonneg h)
      (y :: t).length
    have e : ((y :: t).length + 1 : Rat) * mean (x :: y :: t) - (y :: t).length * mean (y :: t) = x := by
      simp only [mean, List.sum_cons, List.length_cons]; push_cast; grind
    rw [e] at k
    have := yield_product_monotone_in_one_input .weak .second ht (h x List.mem_cons_self)
    simp only [List.prod_cons, List.length_cons] at *; grind

/-- The picture's numbers: 1, 2 and 6 have mean 3, and 1·2·6 = 12 is at most 3³ = 27. -/
example : ([1, 2, 6] : List Rat).prod ≤ mean [1, 2, 6] ^ 3 := am_gm 1 [2, 6] (by decide)

end Moves.ProofGolf.AMGM
