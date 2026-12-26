/-
  FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf: proof golf, infinitely many primes in moves (tree 9.2.5.3)
  ============================================================================================================

  Brennan, Dec 11, 2026, on a call, said yes to a fun experiment: "proof golf: take a famous proof, like there being
  infinitely many primes, and see how few of our moves it takes, then draw it as a path on the helix."

  The repo had no proof that there are infinitely many primes, so this is a fresh one, written twice: as a chain of
  moves and as a plain core-Lean proof (Euclid's, with n! + 1), so the two can be compared honestly.

  **The idea in moves.** Compose the elements 1, 2, …, n + 2 on dial 1. The stretch (slope) of their aggregate is the
  product of the slopes 2·3·…·(n + 3) = (n + 3)!, so every number from 2 to n + 3 is a factor of it. On dial 1 an
  element and its stretch differ by exactly one: m = 1 + a. So the chain's element E sits one step behind a multiple
  of every link. Wind the numbers onto a helix with m steps per turn (a turn is a remainder): the multiples of m line
  up on one seam, and E sits one notch behind it on every link's helix, never on it. Any prime factor of E (descent
  finds one) is therefore none of the links, so it is bigger than n. Euclid's "+1" is the "1" in the lift m = 1 + k·a.

  Moves used by the main proof: fold (the chain), yield link factor (new candidate: a link's stretch divides the
  chain's), least (new candidate `yield_minimum_witness`, built on descent: take the smallest factor), wind (new candidate
  `not_dvd_of_dvd_succ`: one notch behind the seam is never on it), plus one line of plain arithmetic (the top link bounds
  E from below). The first round found the prime factor by descent in 9 lines; that version is kept below.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing

namespace Moves.ProofGolf

open CircleOp Lean.Grind Moves Moves.Borrowed Moves.Missing

set_option linter.unusedSectionVars false

/-- A prime: at least 2, and divisible only by 1 and itself. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## The two new candidate moves -/

section Semiring
variable {R : Type} [CommSemiring R]

/-- **yield link factor** (candidate): every link of a chain carries its stretch into the aggregate's stretch as a factor.
    The aggregate's stretch is the product of the links' stretches (`yield_slope_of_composition_equal_product_of_slopes_of_numbers`), so each link's
    stretch divides it: cut the chain just before and just after the link. On any dial, over any commutative semiring.
    Not an RCL move: the move yield link factor was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `List.dvd_prod`. Was: `link_stretch_dvd_aggregate_stretch`. -/
theorem link_slope_dvd_aggregate_slope (k : R) (l : List R) (a : R) (h : a ∈ l) :
    ∃ c, 1 + k * (chain k l).aggregate = (1 + k * a) * c := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem h
  refine ⟨(1 + k * (chain k before).aggregate) * (1 + k * (chain k after).aggregate), ?_⟩
  rw [Moves.Borrowed.aggregate_append, aggregate_cons, slope_of_circK_equal_product_of_slopes, slope_of_circK_equal_product_of_slopes]; constructive_ring

end Semiring

/-- **wind** (candidate), as `not_dvd_of_dvd_succ`: wind the numbers onto a helix with m steps per turn, so the multiples
    of m line up on one seam. A number one step behind the seam (its successor is a multiple of m) is never on the
    seam itself, once a turn has at least 2 steps.
    Not an RCL move: the move yield off seam was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Nat.ModEq`; the `omega` tactic. -/
theorem not_dvd_of_dvd_succ {m N : Nat} (hm : 2 ≤ m) (h : m ∣ N + 1) : ¬ m ∣ N := fun hN => by
  have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hN).mp h); constructive_linarith

/-! ## least: the smallest witness (built Dec 11, after the first round) -/

/-- **yield minimum witness** (candidate): if some natural number passes a test, a smallest one does; nothing below it passes.
    The well-ordering of the naturals, read forwards: try 0, 1, 2, … in turn; the first number that passes is the
    smallest. SQL reading: `SELECT MIN(n) WHERE P(n)`.
    Brennan, Dec 11, 2026: "Build the least move". Dec 18, 2026: the test must be one that can be decided, so the
    search runs without choice (Brennan, Dec 17: "I want everything in root composition to be constructive"); before,
    it was proved by descent and contradiction for any test.
    Witness: hands back an object, for an example or a counterexample; see "What a witness is for" on page 9.2.5.
    Plain words: If some whole number passes a test you can check, there is a smallest one that does, and you get it back.
    Formal: for a decidable P, (∃ n, P n) → ∃ m, P m ∧ ∀ k < m, ¬ P k.
Mathlib: `Nat.find`, `Nat.find_min`. -/
theorem yield_minimum_witness {P : Nat → Prop} [DecidablePred P] (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have search : ∀ n, (∃ m, P m ∧ ∀ k, k < m → ¬ P k) ∨ (∀ k, k < n → ¬ P k) := fun n => by
    induction n with
    | zero => exact Or.inr fun k hk => absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      rcases ih with hfound | hnone
      · exact Or.inl hfound
      · exact if hn : P n then Or.inl ⟨n, hn, hnone⟩ else
          Or.inr fun k hk => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hnone k) fun e hk' => hn (e ▸ hk')
  obtain ⟨n, hn⟩ := h
  exact (search (n + 1)).elim id fun hnone => absurd hn (hnone n (Nat.lt_succ_self n))

/-- **yield zero crossing witness** (was yield crossing, was bisect; renamed and rebuilt on yield minimum witness,
    Dec 13, 2026, Brennan: "Keep it, renamed").
    Plain words: if a curve, sampled step by step, starts at or below zero and ends above it, then somewhere it steps
    over zero, and the move hands back that step.
    Formal: for f : ℕ → ℚ with f 0 ≤ 0 < f n there is an i < n with f i ≤ 0 < f (i + 1) (the intermediate value theorem
    for samples). Proof: the first sample above zero is not the first one, and the sample before it is at or below zero.
    Witness: hands back the step i. Example: x³ − 2 sampled at x = i/8 steps over zero between i = 10 and 11, so the cube
    root of 2 is between 1.25 and 1.375. Mathlib: `intermediate_value_Icc` (on reals). Stated for any linear order with a zero and decidable ≤ and <, so it
    holds on our fractions (page 9.2.5.7) and on core `Rat` alike. -/
theorem yield_zero_crossing_witness {α : Type _} [LE α] [LT α] [Zero α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α] (f : Nat → α) (n : Nat) (h0 : f 0 ≤ 0) (hn : 0 < f n) :
    ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) := by
  obtain ⟨m, hm, hmin⟩ := yield_minimum_witness (P := fun j => 0 < f j) ⟨n, hn⟩
  have hmn : m ≤ n := match Nat.lt_or_ge n m with
    | .inl h => absurd hn (hmin n h)
    | .inr h => h
  cases m with
  | zero => exact absurd hm (OrderedFieldFacts.not_lt.mpr h0)
  | succ k => exact ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmn, OrderedFieldFacts.not_lt.mp (hmin k (Nat.lt_succ_self k)), hm⟩

/-! ## A prime factor, by taking the least -/

/-- Every number from 2 up has a prime factor, by **least**: take the smallest factor of N that is at least 2.
    Anything that divides it divides N too, so nothing between 1 and it divides it: it is prime. -/
theorem yield_prime_factor {N : Nat} (hN : 2 ≤ N) : ∃ p, IsPrime p ∧ p ∣ N := by
  obtain ⟨d, ⟨hd, hdN⟩, hmin⟩ := yield_minimum_witness (P := fun d => 2 ≤ d ∧ d ∣ N) ⟨N, hN, Nat.dvd_refl N⟩
  refine ⟨d, ⟨hd, fun e hed => ?_⟩, hdN⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
  -- e is 1, or e ≥ 2: then e < d is ruled out by minimality, so e = d
  exact match Nat.lt_or_ge e 2 with
  | .inl h1 => Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.pos_of_dvd_of_pos hed hd0))
  | .inr h2 => match Nat.lt_or_ge e d with
    | .inl hlt => absurd ⟨h2, Nat.dvd_trans hed hdN⟩ (hmin e hlt)
    | .inr hge => Or.inr (Nat.le_antisymm (Nat.le_of_dvd hd0 hed) hge)

-- `yield_prime_factor_descent` (The first round's version, kept beside it): same statement as `Moves.ProofGolf.yield_prime_factor`, kept there (one proof per fact, Dec 17, 2026).

/-! ## The chain: 1, 2, …, n composed on dial 1 -/

/-- The links 1, 2, …, n, as elements; on dial 1 their slopes are 2, 3, …, n + 1. -/
def links (n : Nat) : List Nat := (List.range n).map (· + 1)

/-- The aggregate of the chain: the links composed on dial 1. Its element is (n + 1)! − 1 and its stretch (n + 1)!. -/
def upAggregate (n : Nat) : Nat := (chain 1 (links n)).aggregate

/-- Every number from 2 to n + 1 is the stretch of a link, so it divides the chain's stretch (**yield link factor**). -/
theorem link_divides (n m : Nat) (h2 : 2 ≤ m) (hm : m ≤ n + 1) : m ∣ upAggregate n + 1 := by
  obtain ⟨c, hc⟩ := link_slope_dvd_aggregate_slope (1 : Nat) (links n) (m - 1)
    (List.mem_map.mpr ⟨m - 2, List.mem_range.mpr (by constructive_linarith), by constructive_linarith⟩)
  exact ⟨c, by simp only [Nat.one_mul] at hc; rw [Nat.add_comm, upAggregate, hc]; congr 1; constructive_linarith⟩

/-! ## The golf: infinitely many primes -/

/-- **There are infinitely many primes**, in moves: fold the links 1, …, n + 2 on dial 1 (yield link factor makes
    every number 2 … n + 3 a factor of the stretch), the top link bounds the element from below (arithmetic),
    least gives it a prime factor p (its smallest factor from 2 up), and wind puts the element one notch behind every link's seam, so p is no
    link: p > n. -/
theorem infinitely_many_primes (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have top := Nat.le_of_dvd (Nat.succ_pos _) (link_divides (n + 2) (n + 3) (by constructive_linarith) (Nat.le_refl _))
  obtain ⟨p, hp, hpE⟩ := yield_prime_factor (N := upAggregate (n + 2)) (by constructive_linarith)
  exact ⟨p, Nat.gt_of_not_le fun hle => not_dvd_of_dvd_succ hp.1 (link_divides (n + 2) p hp.1 (by constructive_linarith)) hpE, hp⟩

/-! ## The same theorem, plain (Euclid, with n! + 1) -/

/-- n!, written out. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos : ∀ n, 0 < fac n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fac_pos n)

/-- Every number from 1 to n divides n!. -/
theorem dvd_fac : ∀ {m n : Nat}, 1 ≤ m → m ≤ n → m ∣ fac n
  | _, 0, h1, h2 => by constructive_linarith
  | m, n + 1, h1, h2 => by
    show m ∣ (n + 1) * fac n
    by_cases h : m = n + 1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fac h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 h))) (Nat.dvd_mul_left _ _)

-- `prime_factor_plain` (Every number from 2 up has a prime factor): same statement as `Moves.ProofGolf.yield_prime_factor`, kept there (one proof per fact, Dec 17, 2026).

-- `infinitely_many_primes_plain` (Plain proof): same statement as `Moves.ProofGolf.infinitely_many_primes`, kept there (one proof per fact, Dec 17, 2026).

/-! ## Examples: for n = 2 the aggregate is 1 ∘ 2 ∘ 3 ∘ 4 = 119 = 5! − 1 = 7 · 17 -/

example : upAggregate 4 = 119 := by decide
example : upAggregate 4 + 1 = 120 := by decide
example : 7 ∣ upAggregate 4 := ⟨17, by decide⟩

end Moves.ProofGolf
