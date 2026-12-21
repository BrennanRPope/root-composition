/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung: proof golf, Young's inequality in moves (tree 9.2.5.3.13)

  The proof language builds its bounds up from pieces of other proofs (Dec 11, 2026). Young's inequality is the
  first bound of that round, aimed at the Lee–Yang hand proofs.

  **Young's inequality** (W. H. Young, 1912): for a, b ≥ 0 and conjugate exponents p, q (1/p + 1/q = 1),
  a·b ≤ a^p/p + b^q/q. Over the fractions (and any ordered field) every conjugate pair is p = (m + n)/m, q = (m + n)/n for whole m, n, and
  with a = x^m, b = y^n the powers a^p = x^(m+n) and b^q = y^(m+n) are whole powers. So the statement here is
  x^m·y^n ≤ (m·x^(m+n) + n·y^(m+n))/(m + n), for every rational pair of conjugate exponents.

  **The proof in moves, global (no cases).** Put m copies of X = x^(m+n) and n copies of Y = y^(m+n) in one list.
  AM–GM (page 9.2.5.3.12) says their product X^m·Y^n is at most their mean to the power m + n. The product is
  (x^m·y^n)^(m+n). Two numbers that are not negative are ordered the way their equal powers are (the new candidate
  **yield bases ordered like powers**), so x^m·y^n is at most the mean, which is Young's right side.

  Known math: Young's inequality and its proof from weighted AM–GM are textbook (Hardy, Littlewood and Pólya,
  *Inequalities*, 1934, §2.5 and §8.3). Ours: the rational-exponent form and the chain of moves.

  Core Lean only, no `sorry`, no axiom of choice; stated over any ordered field (with the fractions as one).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_12__GolfAMGM
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_4_22__GammaStep
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.ProofGolf.Young


open Moves.ProofGolf.AMGM Lean.Grind

section Young
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast

theorem prod_replicate (a : K) : ∀ n : Nat, (List.replicate n a).prod = a ^ n
  | 0 => (Semiring.pow_zero a).symm
  | n + 1 => by rw [List.replicate_succ, List.prod_cons, prod_replicate a n, view_as_power_with_one_factor_split_off]; constructive_ring

theorem sum_replicate (a : K) : ∀ n : Nat, (List.replicate n a).sum = n * a
  | 0 => by show (0 : K) = ((0 : Nat) : K) * a; rw [Semiring.natCast_zero]; constructive_ring
  | n + 1 => by rw [List.replicate_succ, List.sum_cons, sum_replicate a n, Semiring.natCast_succ]; constructive_ring

-- `mul_pow`: same statement as `OrderedFieldFacts.mul_pow` (any commutative semiring), kept there (one proof per fact,
-- Dec 19, 2026).

-- `pow_add`: same statement as `OrderedFieldFacts.pow_add`, kept there (one proof per fact, Dec 17, 2026; the page-9.2.5.4.22
-- name `GammaStep.pow_split` it first pointed to went on Dec 18, 2026).

theorem prod_app : ∀ l₁ l₂ : List K, (l₁ ++ l₂).prod = l₁.prod * l₂.prod
  | [], l₂ => by rw [List.nil_append]; show l₂.prod = 1 * l₂.prod; constructive_ring
  | a :: l, l₂ => by rw [List.cons_append, List.prod_cons, List.prod_cons, prod_app l l₂]; constructive_ring

theorem sum_app : ∀ l₁ l₂ : List K, (l₁ ++ l₂).sum = l₁.sum + l₂.sum
  | [], _ => by simp only [List.nil_append, List.sum_nil]; constructive_ring
  | a :: l, l₂ => by rw [List.cons_append, List.sum_cons, List.sum_cons, sum_app l l₂]; constructive_ring

theorem pow_mul (a : K) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, OrderedFieldFacts.pow_add, pow_mul a m n, view_as_power_with_one_factor_split_off (a ^ m)]

/-- Raising to a power keeps a strict order between numbers that are not negative. -/
theorem pow_lt_pow {u v : K} (hu : 0 ≤ u) (huv : u < v) : ∀ N : Nat, u ^ (N + 1) < v ^ (N + 1)
  | 0 => by rw [OrderedFieldFacts.pow_one, OrderedFieldFacts.pow_one]; exact huv
  | N + 1 => by
    have ih := pow_lt_pow hu huv N
    have h1 : u ^ (N + 1) * u ≤ u ^ (N + 1) * v :=
      yield_product_monotone_in_one_input .weak .second (yield_weak_bound_from_strict_bound huv) (yield_product_keeps_sign_above_zero_power .weak hu)
    have h2 : u ^ (N + 1) * v < v ^ (N + 1) * v :=
      yield_product_monotone_in_one_input .strict .first ih (by constructive_linarith)
    rw [view_as_power_with_one_factor_split_off u (N + 1), view_as_power_with_one_factor_split_off v (N + 1)]; constructive_linarith

/-- **yield bases ordered like powers** (candidate): two numbers that are not negative are ordered the way their
    equal powers are. Interface: takes u, v ≥ 0 and u^(N+1) ≤ v^(N+1); returns u ≤ v. Familiar name: taking the
    (N + 1)-th root keeps order (monotonicity of the root).
    Not an RCL move: the move yield bases ordered like powers was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `pow_le_pow_iff_left₀`, `le_of_pow_le_pow_left₀`. -/
theorem le_of_pow_succ_le_pow_succ {u v : K} (_hu : 0 ≤ u) (_hv : 0 ≤ v) (N : Nat)
    (h : u ^ (N + 1) ≤ v ^ (N + 1)) : u ≤ v :=
  OrderedFieldFacts.le_of_lt_imp_false fun hlt => by
    have := pow_lt_pow _hv hlt N
    constructive_linarith

/-- AM–GM for any list that is not empty. -/
theorem am_gm_ne : ∀ (l : List K), l ≠ [] → (∀ y ∈ l, 0 ≤ y) → l.prod ≤ mean l ^ l.length
  | [], h, _ => absurd rfl h
  | x :: t, _, h => am_gm x t h

/-- Every member of a list of copies of a is a. -/
private theorem eq_of_mem_replicate {z a : K} : ∀ {n : Nat}, z ∈ List.replicate n a → z = a
  | 0, h => nomatch h
  | _ + 1, h => by
    rw [List.replicate_succ] at h
    cases h with
    | head => rfl
    | tail _ h' => exact eq_of_mem_replicate h'

/-- **Young's inequality** for every rational pair of conjugate exponents p = (m + n)/m, q = (m + n)/n:
    x^m·y^n ≤ (m·x^(m+n) + n·y^(m+n))/(m + n) for x, y ≥ 0. -/
theorem young (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : Nat) (hmn : 0 < m + n) :
    x ^ m * y ^ n ≤ (m * x ^ (m + n) + n * y ^ (m + n)) / (m + n) := by
  obtain ⟨N, hN⟩ : ∃ N, m + n = N + 1 := ⟨m + n - 1, (Nat.succ_pred_eq_of_pos hmn).symm⟩
  let l := List.replicate m (x ^ (m + n)) ++ List.replicate n (y ^ (m + n))
  have hlen : l.length = m + n := by
    simp only [l]; rw [List.length_append, List.length_replicate, List.length_replicate]
  have hl : l ≠ [] := by
    intro h; have := congrArg List.length h; rw [hlen] at this
    have h0 : m + n = 0 := this
    rw [h0] at hmn; exact Nat.lt_irrefl 0 hmn
  have hpos : ∀ z ∈ l, 0 ≤ z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [eq_of_mem_replicate hz]; exact yield_product_keeps_sign_above_zero_power .weak hx
    · rw [eq_of_mem_replicate hz]; exact yield_product_keeps_sign_above_zero_power .weak hy
  have key := am_gm_ne l hl hpos
  have hprod : l.prod = (x ^ m * y ^ n) ^ (m + n) := by
    simp only [l]
    rw [prod_app, prod_replicate, prod_replicate, OrderedFieldFacts.mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm (m + n) m, Nat.mul_comm (m + n) n, pow_mul, pow_mul]
  have hmean : mean l = (m * x ^ (m + n) + n * y ^ (m + n)) / (m + n) := by
    unfold mean
    rw [hlen]; simp only [l]; rw [sum_app, sum_replicate, sum_replicate, Semiring.natCast_add]
  rw [hprod, hmean, hlen] at key
  have key' : (x ^ m * y ^ n) ^ (N + 1) ≤ ((m * x ^ (m + n) + n * y ^ (m + n)) / (m + n)) ^ (N + 1) := by
    rw [← hN]; exact key
  have hm : 0 ≤ (m * x ^ (m + n) + n * y ^ (m + n)) / ((m : K) + n) := by
    rw [← hmean]; exact mean_nonneg hpos
  exact le_of_pow_succ_le_pow_succ
    (yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero_power .weak hx) (yield_product_keeps_sign_above_zero_power .weak hy)) hm N key'

end Young

/-- The square case: x·y ≤ (x² + y²)/2. -/
example (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 1 * y ^ 1 ≤ (1 * x ^ 2 + 1 * y ^ 2) / 2 := by
  have := young x y hx hy 1 1 (by decide)
  have h2 : ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = 2 := by constructive_arith
  rw [h2] at this; push_cast at this; exact this

end Moves.ProofGolf.Young
