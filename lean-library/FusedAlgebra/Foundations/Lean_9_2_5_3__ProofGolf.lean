/-
  FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf: proof golf, infinitely many primes in moves (tree 9.2.5.3)
  ============================================================================================================

  Brennan, Dec 11, 2026, on a call, said yes to a fun experiment: "proof golf: take a famous proof, like there being
  infinitely many primes, and see how few of our moves it takes, then draw it as a path on the helix."

  The repo had no proof that there are infinitely many primes, so this is a fresh one, written twice: as a chain of
  moves and as a plain core-Lean proof (Euclid's, with n! + 1), so the two can be compared honestly.

  **The idea in moves.** Compose the elements 1, 2, …, n + 2 on dial 1. The stretch (slope) of that chain is the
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

/-- **yield link factor** (candidate): every link of a chain carries its stretch into the chain's stretch as a factor.
    The chain is a fold, its stretch is the product of the links' stretches (`yield_stretch_of_composition_equal_product_of_stretches_of_numbers`), so each link's
    stretch divides it. On any dial, over any commutative semiring.
    Not an RCL move: the move yield link factor was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `List.dvd_prod`. -/
theorem link_stretch_dvd_chain_stretch (k : R) : ∀ (l : List R) (a : R), a ∈ l → ∃ c, 1 + k * chain k l = (1 + k * a) * c
  | [], _, h => nomatch h
  | b :: l, a, h => by
    show ∃ c, 1 + k * circK k b (chain k l) = (1 + k * a) * c
    rw [yield_stretch_of_composition_equal_product_of_stretches_of_numbers]
    cases List.mem_cons.mp h with
    | inl hab => subst hab; exact ⟨_, rfl⟩
    | inr hal =>
      obtain ⟨c, hc⟩ := link_stretch_dvd_chain_stretch k l a hal
      exact ⟨(1 + k * b) * c, by rw [hc]; grind⟩

end Semiring

/-- **wind** (candidate), as `not_dvd_of_dvd_succ`: wind the numbers onto a helix with m steps per turn, so the multiples
    of m line up on one seam. A number one step behind the seam (its successor is a multiple of m) is never on the
    seam itself, once a turn has at least 2 steps.
    Not an RCL move: the move yield off seam was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Nat.ModEq`; the `omega` tactic. -/
theorem not_dvd_of_dvd_succ {m N : Nat} (hm : 2 ≤ m) (h : m ∣ N + 1) : ¬ m ∣ N := fun hN => by
  have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hN).mp h); omega

/-! ## least: the smallest witness (built Dec 11, after the first round) -/

/-- **yield minimum witness** (candidate): if some natural number passes a test, a smallest one does; nothing below it passes.
    The well-ordering of the naturals, read forwards: descent says a test that always has a smaller witness has none,
    so a test with a witness has one with no smaller witness. SQL reading: `SELECT MIN(n) WHERE P(n)`.
    Brennan, Dec 11, 2026: "Build the least move".
    Witness: hands back an object, for an example or a counterexample; see "What a witness is for" on page 9.2.5.
    Plain words: If some whole number passes a test, there is a smallest one that does, and you get it back.
    Formal: (∃ n, P n) → ∃ m, P m ∧ ∀ k < m, ¬ P k.
Mathlib: `Nat.find`, `Nat.find_min`. -/
theorem yield_minimum_witness {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  apply Classical.byContradiction; intro hno
  obtain ⟨n, hn⟩ := h
  exact Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers (P := P) (fun n hP => Classical.byContradiction fun hs =>
    hno ⟨n, hP, fun k hk hPk => hs ⟨k, hk, hPk⟩⟩) n hn

/-- **yield zero crossing witness** (was yield crossing, was bisect; renamed and rebuilt on yield minimum witness,
    Dec 13, 2026, Brennan: "Keep it, renamed").
    Plain words: if a curve, sampled step by step, starts at or below zero and ends above it, then somewhere it steps
    over zero, and the move hands back that step.
    Formal: for f : ℕ → ℚ with f 0 ≤ 0 < f n there is an i < n with f i ≤ 0 < f (i + 1) (the intermediate value theorem
    for samples). Proof: the first sample above zero is not the first one, and the sample before it is at or below zero.
    Witness: hands back the step i. Example: x³ − 2 sampled at x = i/8 steps over zero between i = 10 and 11, so the cube
    root of 2 is between 1.25 and 1.375. Mathlib: `intermediate_value_Icc` (on reals). -/
theorem yield_zero_crossing_witness (f : Nat → Rat) (n : Nat) (h0 : f 0 ≤ 0) (hn : 0 < f n) :
    ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) := by
  obtain ⟨m, hm, hmin⟩ := yield_minimum_witness (P := fun j => 0 < f j) ⟨n, hn⟩
  have hm0 : m ≠ 0 := by intro h; subst h; grind
  have hmn : m ≤ n := Classical.byContradiction fun h => hmin n (by omega) hn
  refine ⟨m - 1, by omega, ?_, by rw [show m - 1 + 1 = m by omega]; exact hm⟩
  have := hmin (m - 1) (by omega); grind

/-! ## A prime factor, by taking the least -/

/-- Every number from 2 up has a prime factor, by **least**: take the smallest factor of N that is at least 2.
    Anything that divides it divides N too, so nothing between 1 and it divides it: it is prime. -/
theorem yield_prime_factor {N : Nat} (hN : 2 ≤ N) : ∃ p, IsPrime p ∧ p ∣ N := by
  obtain ⟨d, ⟨hd, hdN⟩, hmin⟩ := yield_minimum_witness (P := fun d => 2 ≤ d ∧ d ∣ N) ⟨N, hN, Nat.dvd_refl N⟩
  refine ⟨d, ⟨hd, fun e hed => Classical.byContradiction fun hne => ?_⟩, hdN⟩
  have := Nat.le_of_dvd (by omega) hed; have := Nat.pos_of_dvd_of_pos hed (by omega)
  exact hmin e (by omega) ⟨by omega, Nat.dvd_trans hed hdN⟩

/-- The first round's version, kept beside it: every number from 2 up has a prime factor, by **descent**: a factor
    of N that is at least 2 and not prime has a smaller such factor, so if none were prime there would be none at
    all, yet N is one. 9 lines against the 4 above (plus the 4 of `yield_minimum_witness`, a reusable move). -/
theorem yield_prime_factor_descent {N : Nat} (hN : 2 ≤ N) : ∃ p, IsPrime p ∧ p ∣ N := by
  apply Classical.byContradiction; intro hno
  refine Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers (P := fun d => 2 ≤ d ∧ d ∣ N) (fun d ⟨hd, hdN⟩ => ?_) N ⟨hN, Nat.dvd_refl N⟩
  have hnp : ¬ ∀ e, e ∣ d → e = 1 ∨ e = d := fun hall => hno ⟨d, ⟨hd, hall⟩, hdN⟩
  apply Classical.byContradiction; intro hsm
  apply hnp; intro e hed
  apply Classical.byContradiction; intro hne
  have he0 : e ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hed; omega
  have hle := Nat.le_of_dvd (by omega) hed
  exact hsm ⟨e, by omega, by omega, Nat.dvd_trans hed hdN⟩

/-! ## The chain: 1, 2, …, n composed on dial 1 -/

/-- The links 1, 2, …, n, as elements; on dial 1 their slopes are 2, 3, …, n + 1. -/
def links (n : Nat) : List Nat := (List.range n).map (· + 1)

/-- The chain: the links composed on dial 1 (a fold). Its element is (n + 1)! − 1 and its stretch (n + 1)!. -/
def upChain (n : Nat) : Nat := chain 1 (links n)

/-- Every number from 2 to n + 1 is the stretch of a link, so it divides the chain's stretch (**yield link factor**). -/
theorem link_divides (n m : Nat) (h2 : 2 ≤ m) (hm : m ≤ n + 1) : m ∣ upChain n + 1 := by
  obtain ⟨c, hc⟩ := link_stretch_dvd_chain_stretch (1 : Nat) (links n) (m - 1)
    (List.mem_map.mpr ⟨m - 2, List.mem_range.mpr (by omega), by omega⟩)
  exact ⟨c, by simp only [Nat.one_mul] at hc; rw [Nat.add_comm, upChain, hc]; congr 1; omega⟩

/-! ## The golf: infinitely many primes -/

/-- **There are infinitely many primes**, in moves: fold the links 1, …, n + 2 on dial 1 (yield link factor makes
    every number 2 … n + 3 a factor of the stretch), the top link bounds the element from below (arithmetic),
    least gives it a prime factor p (its smallest factor from 2 up), and wind puts the element one notch behind every link's seam, so p is no
    link: p > n. -/
theorem infinitely_many_primes (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have top := Nat.le_of_dvd (Nat.succ_pos _) (link_divides (n + 2) (n + 3) (by omega) (Nat.le_refl _))
  obtain ⟨p, hp, hpE⟩ := yield_prime_factor (N := upChain (n + 2)) (by omega)
  exact ⟨p, Nat.gt_of_not_le fun hle => not_dvd_of_dvd_succ hp.1 (link_divides (n + 2) p hp.1 (by omega)) hpE, hp⟩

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
  | _, 0, h1, h2 => by omega
  | m, n + 1, h1, h2 => by
    show m ∣ (n + 1) * fac n
    by_cases h : m = n + 1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fac h1 (by omega)) (Nat.dvd_mul_left _ _)

/-- Every number from 2 up has a prime factor: strong induction on the number. -/
theorem prime_factor_plain : ∀ N : Nat, 2 ≤ N → ∃ p, IsPrime p ∧ p ∣ N := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro hN
    by_cases hp : ∀ d, d ∣ N → d = 1 ∨ d = N
    · exact ⟨N, ⟨hN, hp⟩, Nat.dvd_refl N⟩
    · apply Classical.byContradiction; intro hno
      apply hp; intro d hd
      apply Classical.byContradiction; intro hne
      have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hd; omega
      have hle := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hpp, hpd⟩ := ih d (by omega) (by omega)
      exact hno ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-- Plain proof: a prime factor p of n! + 1 can't be at most n, since then it would divide both n! and n! + 1. -/
theorem infinitely_many_primes_plain (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  obtain ⟨p, hp, hpd⟩ := prime_factor_plain (fac n + 1) (by have := fac_pos n; omega)
  refine ⟨p, Nat.gt_of_not_le fun hle => ?_, hp⟩
  have h1 := (Nat.dvd_add_right (dvd_fac (by have := hp.1; omega) hle)).mp hpd
  have := Nat.le_of_dvd (by decide) h1; have := hp.1; omega

/-! ## Examples: the chain for n = 2 is 1 ∘ 2 ∘ 3 ∘ 4 = 119 = 5! − 1 = 7 · 17 -/

example : upChain 4 = 119 := by decide
example : upChain 4 + 1 = 120 := by decide
example : 7 ∣ upChain 4 := ⟨17, by decide⟩

end Moves.ProofGolf
