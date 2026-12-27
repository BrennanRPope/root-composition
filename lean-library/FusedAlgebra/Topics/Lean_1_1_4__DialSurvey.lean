/-
  Dial survey: the exact facts behind the quick pass on the five dials
  ===================================================================

  Part of Fused Hyperoperation Algebra. Companion page and checks:
  topics/1__dials/1_1_4__dial-survey/ (index.html, checks.py). Core Lean 4.37 only
  (no mathlib), no `sorry`. Imports Base only.

  1. The k dial. In units λ times bigger, weight k reads as weight k·λ
     (`units_change_weight`), so on the bare operation only the sign of k
     survives. Once each element carries its own dial, the dial values fix
     the units and k's size matters (part 3).
  2. Per-element dials are odds. With p = t/(1 + t), "in A or in B" for
     independent random subsets has odds t ◯ s (`odds_union`). The uniform
     dial t = 2^a − 1 adds exponents: (2^a − 1) ◯ (2^b − 1) = 2^(a+b) − 1
     (`exponent_ruler`), so the per-element dial and the fractional exponent
     are one dial, read through the circle-operation ruler (called mult-add ruler before 1.0).
  3. k acting on per-element dials. One element with weight k contributes
     (1 − k·z)^(−1/k); its z^e coefficient is kRise k e / e!, where
     kRise k e = ∏_{j<e} (1 + j·k). Then:
       k = −1: no element twice (`kRise_fermi`): subsets, the power set.
       k =  0: kRise = 1, the coefficient is 1/e! (`kRise_poisson`).
       k = +1: kRise = e! (`kRise_bose`): multisets.
       k = −1/m: m^e · kRise = m(m−1)…(m−e+1) (`kRise_parafermi`), which
       is 0 for e > m (`fall_vanish`): at most m copies of each element.
  4. Necklaces. 1/(1 − kz) = ∏_N (1 − z^N)^(−M(k,N)), with M(k,N) the
     aperiodic necklaces on k colours, checked to z^3 for every k
     (`cyclotomic_z2`, `cyclotomic_z3`). Taking the 1/k-th power and putting
     z = p^(−s) on every prime gives Z_k(s) = ∏_N ζ(Ns)^(M(k,N)/k): k = −1 is
     ζ(s)/ζ(2s), k = 1 is ζ(s) (exponents checked in `fermi_exponents`).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CircleOp
namespace DialSurvey

open Lean.Grind

/-! ## 1. Units change the weight -/

/-- In units λ times bigger, weight k becomes weight k·λ. -/
theorem units_change_weight {R : Type} [CommSemiring R] (k l a b : R) :
    circK k (l * a) (l * b) = l * circK (k * l) a b :=
  (circK_rescale (k * l) k l a b rfl).symm

/-- With units 1/k the weight becomes 1: every nonzero k is the circle operation in its own units. -/
theorem weight_to_one (k a b : Moves.Fraction) (hk : k ≠ 0) :
    circK k (a / k) (b / k) = (1 / k) * circ a b := by
  have ea : a / k = 1 / k * a := by constructive_arith
  have eb : b / k = 1 / k * b := by constructive_arith
  rw [ea, eb, ← circK_one, circK_rescale 1 k (1 / k) a b (by constructive_arith)]

/-! ## 2. Per-element dials are odds -/

/-- Odds t ↦ probability t/(1+t); "in A or in B" (independent) has odds t ◯ s. -/
theorem odds_union (t s : Moves.Fraction) (ht : 1 + t ≠ 0) (hs : 1 + s ≠ 0) :
    1 - circ t s / (1 + circ t s) = (1 - t / (1 + t)) * (1 - s / (1 + s)) := by
  have hl : 1 + circ t s = (1 + t) * (1 + s) := slope_of_circ_equal_product_of_slopes t s
  have hm : circ t s = (1 + t) * (1 + s) - 1 := by rw [← hl]; constructive_ring
  rw [hl, hm]; constructive_arith

/-- The complement of a subset with odds t has odds 1/t. -/
theorem odds_complement (t : Moves.Fraction) (ht : t ≠ 0) (ht1 : 1 + t ≠ 0) :
    1 - t / (1 + t) = (1 / t) / (1 + 1 / t) := by
  have h2 : 1 + 1 / t ≠ 0 := fun h0 => ht1 (by
    have e : (1 + 1 / t) * t = 1 + t := by constructive_arith
    rw [h0] at e; rw [← e]; constructive_ring)
  constructive_arith

-- `exponent_ruler` (The uniform dial 2^a − 1 is the exponent a read through the circle-operation ruler): same statement as `SimpleLaws.nonempty_subsets`, kept there (one proof per fact, Dec 17, 2026).

/-! ## 3. k acting on per-element dials: how many copies an element may have -/

/-- kRise k e = (1)(1 + k)(1 + 2k)…(1 + (e−1)k). -/
def kRise (k : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 1
  | e + 1 => kRise k e * (1 + (e : Moves.Fraction) * k)

theorem kRise_succ (k : Moves.Fraction) (e : Nat) : kRise k (e + 1) = kRise k e * (1 + (e : Moves.Fraction) * k) := rfl

/-- k = −1: an element may appear at most once (subsets). -/
theorem kRise_fermi (e : Nat) : kRise (-1) (e + 2) = 0 := by
  induction e with
  | zero => simp only [kRise]; constructive_arith
  | succ n ih => rw [kRise_succ, ih]; constructive_ring

/-- k = 0: kRise is 1, so the coefficient is 1/e! (the exponential, Poisson). -/
theorem kRise_poisson (e : Nat) : kRise 0 e = 1 := by
  induction e with
  | zero => rfl
  | succ n ih => rw [kRise_succ, ih]; constructive_ring

/-- e!, defined here (core Lean has no factorial). -/
def fct : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fct n

theorem fct_succ (n : Nat) : fct (n + 1) = (n + 1) * fct n := rfl

/-- k = +1: kRise is e!, so every multiplicity has weight 1 (multisets). -/
theorem kRise_bose (e : Nat) : kRise 1 e = (fct e : Moves.Fraction) := by
  induction e with
  | zero => rfl
  | succ n ih =>
    rw [kRise_succ, ih]; simp only [fct]
    rw [Lean.Grind.Semiring.natCast_mul, Lean.Grind.Semiring.natCast_succ]
    constructive_arith

/-- The falling product m(m−1)…(m−e+1) in Rat. -/
def fall (m : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 1
  | e + 1 => fall m e * (m - (e : Moves.Fraction))

/-- k = −1/m: m^e · kRise = m(m−1)…(m−e+1). -/
theorem kRise_parafermi (m : Moves.Fraction) (hm : m ≠ 0) (e : Nat) :
    m ^ e * kRise (-1 / m) e = fall m e := by
  induction e with
  | zero => simp only [kRise, fall, OrderedFieldFacts.pow_zero]; constructive_ring
  | succ n ih =>
    rw [kRise_succ, OrderedFieldFacts.pow_succ]
    simp only [fall]
    rw [← ih]
    have h : m * (1 + (n : Moves.Fraction) * (-1 / m)) = m - n := by
      rw [OrderedFieldFacts.div_def]; have := OrderedFieldFacts.mul_inv_cancel _ hm; constructive_arith
    constructive_arith

/-- At m (a whole number) the falling product vanishes past e = m:
    with k = −1/m no element appears more than m times. -/
theorem fall_vanish (m e : Nat) : fall (m : Moves.Fraction) (m + 1 + e) = 0 := by
  induction e with
  | zero =>
    show fall (m : Moves.Fraction) m * ((m : Moves.Fraction) - (m : Moves.Fraction)) = 0
    constructive_ring
  | succ n ih =>
    show fall (m : Moves.Fraction) (m + 1 + n) * ((m : Moves.Fraction) - ((m + 1 + n : Nat) : Moves.Fraction)) = 0
    rw [ih]; constructive_ring

/-- At e = m it does not vanish: m copies are allowed. -/
theorem fall_full (m : Nat) : fall (m : Moves.Fraction) m = (fct m : Moves.Fraction) := by
  -- fall m j · (m − j)! = m!, for every j ≤ m, written with m = r + j
  have key : ∀ j r : Nat, fall ((r + j : Nat) : Moves.Fraction) j * (fct r : Moves.Fraction) = (fct (r + j) : Moves.Fraction) := by
    intro j
    induction j with
    | zero => intro r; simp only [fall, Nat.add_zero]; constructive_ring
    | succ n ih =>
      intro r
      have h := ih (r + 1)
      have e : r + 1 + n = r + (n + 1) := by constructive_linarith
      rw [e, fct_succ r] at h
      simp only [fall]
      rw [OrderedFieldFacts.natCast_mul] at h
      have c1 : ((r + 1 : Nat) : Moves.Fraction) = (r : Moves.Fraction) + 1 := Lean.Grind.Semiring.natCast_succ r
      have c2 : ((r + (n + 1) : Nat) : Moves.Fraction) = (r : Moves.Fraction) + (n : Moves.Fraction) + 1 := by
        rw [← Nat.add_assoc, Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.natCast_add]
      rw [c1] at h; rw [c2] at h ⊢
      generalize fall ((r : Moves.Fraction) + (n : Moves.Fraction) + 1) n = F at h ⊢
      generalize ((fct r : Nat) : Moves.Fraction) = G at h ⊢
      rw [← h]; constructive_ring
  have := key m 0
  simp only [fct, Nat.zero_add] at this
  rw [Lean.Grind.Semiring.natCast_one] at this
  rw [← this]; constructive_ring

/-! ## 4. Necklaces: the cyclotomic identity, low orders, for every k -/

/-- Aperiodic necklaces of length 1, 2, 3 on k colours. -/
def M1 (k : Moves.Fraction) : Moves.Fraction := k
def M2 (k : Moves.Fraction) : Moves.Fraction := (k * k - k) / 2
def M3 (k : Moves.Fraction) : Moves.Fraction := (k * k * k - k) / 3

/-- z² coefficient: (1 − z)^(−M1) gives M1(M1+1)/2, (1 − z²)^(−M2) gives M2;
    together k². Every two-letter word splits uniquely into Lyndon words. -/
theorem cyclotomic_z2 (k : Moves.Fraction) : M1 k * (M1 k + 1) / 2 + M2 k = k * k := by
  unfold M1 M2; constructive_linarith

/-- z³ coefficient: k(k+1)(k+2)/6 + k·M2 + M3 = k³. -/
theorem cyclotomic_z3 (k : Moves.Fraction) :
    M1 k * (M1 k + 1) * (M1 k + 2) / 6 + M1 k * M2 k + M3 k = k * k * k := by
  unfold M1 M2 M3; constructive_linarith

/-- k = −1: exponents M/k on ζ(Ns) are 1, −1, 0: Z = ζ(s)/ζ(2s).
    k = +1: exponents 1, 0, 0: Z = ζ(s). -/
theorem fermi_exponents :
    M1 (-1) / (-1) = 1 ∧ M2 (-1) / (-1) = -1 ∧ M3 (-1) / (-1) = 0 := by
  unfold M1 M2 M3; refine ⟨?_, ?_, ?_⟩ <;> constructive_arith

theorem bose_exponents : M1 1 = 1 ∧ M2 1 = 0 ∧ M3 1 = 0 := by
  unfold M1 M2 M3; refine ⟨?_, ?_, ?_⟩ <;> constructive_arith

/-- For whole k the necklace counts are whole: k² − k is even, k³ − k divisible by 3. -/
theorem necklace_whole (k : Int) : 2 ∣ k * k - k ∧ 3 ∣ k * k * k - k := by
  constructor
  · have hk : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have hr : k % 2 = 0 ∨ k % 2 = 1 := by
      have := Int.emod_nonneg k (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos k (by decide : (0 : Int) < 2)
      constructive_linarith_cases
    generalize k / 2 = q at hk
    rcases hr with h | h <;> rw [h] at hk <;> subst hk
    · exact ⟨2 * q * q - q, by constructive_ring⟩
    · exact ⟨2 * q * q + q, by constructive_ring⟩
  · have hk : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have := Int.emod_nonneg k (by decide : (3 : Int) ≠ 0)
      have := Int.emod_lt_of_pos k (by decide : (0 : Int) < 3)
      constructive_linarith_cases
    generalize k / 3 = q at hk
    rcases hr with h | h | h <;> rw [h] at hk <;> subst hk
    · exact ⟨9 * q * q * q - q, by constructive_ring⟩
    · exact ⟨9 * q * q * q + 9 * q * q + 2 * q, by constructive_ring⟩
    · exact ⟨9 * q * q * q + 18 * q * q + 11 * q + 2, by constructive_ring⟩

end DialSurvey
end CircleOp
