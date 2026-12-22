/-
  FusedAlgebra.Topics.Lean_1_4_5_1__SupportCountGap: the count gap for sets built over atoms (tree 1.4.5.1)
  =========================================================================================================

  Part of the fractional power set lead (page 1.4.5): is there a half power set when the axiom of choice is
  dropped? This page checks the count gap and proves it.

  **The picture.** Without choice, set theory has models built over atoms (permutation models): every element
  depends on finitely many atoms, its support. Read a set by asking: how many of its elements depend only on a given
  k atoms? Call that the count held by k atoms. The atoms themselves: k. The power set of the atoms (in the basic
  model, finite and cofinite sets): 2^(k+1). A half power set would need a count in between that grows steadily
  faster than every polynomial and slower than every exponential.

  **The result.** No set has such a count. Either its elements depend on at most d atoms each, and the count is at
  most a polynomial of degree d; or elements depending on m atoms occur for m as large as you like, and then at
  k = 2m atoms the count is at least 2^m = √2^k, because the m-sets inside 2m atoms are the middle layer of the
  2m-cube, and the middle layer at least doubles each time the cube gains two axes.

  **Fields, not moves** (the project's rule, Dec 14, 2026: check whether a thing could be a field before making it
  a move). A set built over atoms carries one field, `exactCount`: how many elements have least support exactly one
  given m-set of atoms (by symmetry this depends only on m). The count held by k atoms is read from that field with
  the cube's layers: Σ_m layer k m · exactCount m. No new move.

  What Lean proves here is the counting layer. The step from a permutation model to the field (every element has a
  least support; the number with least support exactly T depends only on |T|) is on the page, standard for the basic
  Fraenkel model, and not formalized.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FractionalPowerset.SupportCountGap

open CircleOp.Cube CircleOp.E

/-! ## The field and its reading -/

/-- A set built over atoms, read by supports.
    Field: `exactCount m`, the number of its elements whose least support is exactly one given m-set of atoms.
    Plain words: for each size m, how many elements need exactly that particular group of m atoms. -/
structure SupportProfile where
  /-- **exactCount**: the count of elements whose least support is exactly one given m-set of atoms.
      Plain words: For each size m, how many elements need exactly that particular group of m atoms.
      Formal: exactCount : ℕ → ℕ; summed over the cube layers, Σ_{m<n} C(k, m)·exactCount m counts the elements held
      by k given atoms with least support of fewer than n atoms (`heldBelow`).
      Standard terms: support (model theory, nominal sets); exact-support count (combinatorics). -/
  exactCount : Nat → Nat

/-- The elements held by k given atoms whose least support has fewer than n atoms: the m-sets inside the k atoms
    are the corners of the k-cube with m switches on (`layer k m`), each carrying `exactCount m` elements. -/
def SupportProfile.heldBelow (P : SupportProfile) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => P.heldBelow k n + layer k n * P.exactCount n

/-- **The count held by k atoms**: how many elements depend only on a given k atoms (least support of at most k
    atoms, inside the given ones). -/
def SupportProfile.held (P : SupportProfile) (k : Nat) : Nat := P.heldBelow k (k + 1)

/-! ## The cube's middle layer at least doubles -/

/-- Adding an axis to the cube never shrinks a layer: layer n k ≤ layer (n+1) k. -/
theorem layer_grows_with_axis (n : Nat) : ∀ k, layer n k ≤ layer (n + 1) k
  | 0 => Nat.le_of_eq (by simp [layer_zero_right])
  | k + 1 => by rw [layer_succ_succ]; constructive_linarith

/-- Adding an axis and switching it on never shrinks a layer: layer n k ≤ layer (n+1) (k+1). -/
theorem layer_diagonal_grows_with_axis (n k : Nat) : layer n k ≤ layer (n + 1) (k + 1) := by
  rw [layer_succ_succ]; constructive_linarith

/-- **The middle layer at least doubles with two more axes**: 2^m ≤ layer (2m) m, the m-sets inside 2m atoms.
    Two more axes: layer (2m+2) (m+1) = layer (2m+1) m + layer (2m+1) (m+1), and each part holds a copy of
    layer (2m) m. -/
theorem middle_layer_at_least_power_of_two : ∀ m, 2 ^ m ≤ layer (2 * m) m
  | 0 => Nat.le_of_eq (by simp [layer_zero_right])
  | m + 1 => by
    have ih := middle_layer_at_least_power_of_two m
    have h1 := layer_grows_with_axis (2 * m) m
    have h2 := layer_diagonal_grows_with_axis (2 * m) m
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by constructive_linarith
    rw [e, layer_succ_succ, Nat.pow_succ]
    generalize 2 ^ m = P at *
    generalize layer (2 * m) m = L at *
    constructive_linarith

/-! ## A layer is at most a power -/

theorem pow_base_le {a b : Nat} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_base_le h n) h

theorem one_le_pow_of_one_le {a : Nat} (h : 1 ≤ a) : ∀ n, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    have := one_le_pow_of_one_le h n
    exact Nat.le_trans (by constructive_linarith : 1 ≤ 1 * 1) (Nat.mul_le_mul this h)

theorem pow_exponent_le {a m d : Nat} (h : 1 ≤ a) (hmd : m ≤ d) : a ^ m ≤ a ^ d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = m + j := ⟨d - m, by constructive_linarith⟩
  rw [Nat.pow_add]
  calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ m * a ^ j := Nat.mul_le_mul (Nat.le_refl _) (one_le_pow_of_one_le h j)

/-- The m-sets inside k atoms are at most k^m: picks without order are at most picks with order (`layer_fact_le`). -/
theorem layer_at_most_power (k m : Nat) : layer k m ≤ k ^ m := by
  have h := layer_fact_le k m
  have hf := fact_pos m
  calc layer k m = layer k m * 1 := (Nat.mul_one _).symm
    _ ≤ layer k m * fact m := Nat.mul_le_mul (Nat.le_refl _) hf
    _ ≤ k ^ m := h

/-! ## The two sides of the gap -/

theorem heldBelow_mono (P : SupportProfile) (k : Nat) : ∀ n j, n ≤ j → P.heldBelow k n ≤ P.heldBelow k j
  | n, 0, h => by
    have h0 : n = 0 := Nat.le_zero.mp h
    subst h0; exact Nat.le_refl _
  | n, j + 1, h => by
    by_cases hn : n = j + 1
    · subst hn; exact Nat.le_refl _
    · have := heldBelow_mono P k n j (by constructive_linarith_cases)
      show P.heldBelow k n ≤ P.heldBelow k j + layer k j * P.exactCount j
      exact Nat.le_trans this (Nat.le_add_right _ _)

theorem held_at_least_term (P : SupportProfile) {k m : Nat} (hm : m ≤ k) :
    layer k m * P.exactCount m ≤ P.held k := by
  have h := heldBelow_mono P k (m + 1) (k + 1) (by constructive_linarith)
  show layer k m * P.exactCount m ≤ P.heldBelow k (k + 1)
  have e : P.heldBelow k (m + 1) = P.heldBelow k m + layer k m * P.exactCount m := rfl
  rw [e] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

/-- **The high side.** If some element needs exactly m atoms, then 2m atoms hold at least 2^m elements: one for each
    m-set inside them, the middle layer of the 2m-cube. -/
theorem held_at_least_power_of_two_when_support_size_occurs (P : SupportProfile) {m : Nat}
    (hm : 1 ≤ P.exactCount m) : 2 ^ m ≤ P.held (2 * m) := by
  have h := held_at_least_term P (k := 2 * m) (m := m) (by constructive_linarith)
  have hl := middle_layer_at_least_power_of_two m
  calc 2 ^ m ≤ layer (2 * m) m := hl
    _ = layer (2 * m) m * 1 := (Nat.mul_one _).symm
    _ ≤ layer (2 * m) m * P.exactCount m := Nat.mul_le_mul (Nat.le_refl _) hm
    _ ≤ P.held (2 * m) := h

theorem heldBelow_polynomial (P : SupportProfile) {d B : Nat} (hd : ∀ m, d < m → P.exactCount m = 0)
    (hB : ∀ m, m ≤ d → P.exactCount m ≤ B) (k : Nat) :
    ∀ n, P.heldBelow k n ≤ n * (B * (k + 1) ^ d)
  | 0 => by show 0 ≤ 0 * (B * (k + 1) ^ d); constructive_linarith
  | n + 1 => by
    have ih := heldBelow_polynomial P hd hB k n
    have term : layer k n * P.exactCount n ≤ B * (k + 1) ^ d := by
      by_cases hn : n ≤ d
      · have h1 : layer k n ≤ (k + 1) ^ d :=
          Nat.le_trans (layer_at_most_power k n)
            (Nat.le_trans (pow_base_le (by constructive_linarith : k ≤ k + 1) n) (pow_exponent_le (by constructive_linarith) hn))
        calc layer k n * P.exactCount n ≤ (k + 1) ^ d * B := Nat.mul_le_mul h1 (hB n hn)
          _ = B * (k + 1) ^ d := Nat.mul_comm _ _
      · rw [hd n (by constructive_linarith), Nat.mul_zero]; exact Nat.zero_le _
    show P.heldBelow k n + layer k n * P.exactCount n ≤ (n + 1) * (B * (k + 1) ^ d)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ih term

/-- **The low side.** If no element needs more than d atoms, the count held by k atoms is a polynomial of degree d
    at most: (d + 1) · B · (k + 1)^d, with B the largest `exactCount` up to d. Only the first d + 1 terms count. -/
theorem held_polynomial_when_support_bounded (P : SupportProfile) {d B : Nat}
    (hd : ∀ m, d < m → P.exactCount m = 0) (hB : ∀ m, m ≤ d → P.exactCount m ≤ B) (k : Nat) :
    P.held k ≤ (d + 1) * (B * (k + 1) ^ d) := by
  have hsplit : ∀ n, P.heldBelow k (d + 1 + n) = P.heldBelow k (d + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show d + 1 + (n + 1) = (d + 1 + n) + 1 from by constructive_linarith]
      show P.heldBelow k (d + 1 + n) + layer k (d + 1 + n) * P.exactCount (d + 1 + n) = P.heldBelow k (d + 1)
      rw [hd (d + 1 + n) (by constructive_linarith), Nat.mul_zero, Nat.add_zero, ih]
  have hpoly := heldBelow_polynomial P hd hB k (d + 1)
  show P.heldBelow k (k + 1) ≤ (d + 1) * (B * (k + 1) ^ d)
  by_cases hk : k + 1 ≤ d + 1
  · exact Nat.le_trans (heldBelow_mono P k (k + 1) (d + 1) hk) hpoly
  · obtain ⟨n, hn⟩ : ∃ n, k + 1 = d + 1 + n := ⟨k + 1 - (d + 1), by constructive_linarith⟩
    calc P.heldBelow k (k + 1) = P.heldBelow k (d + 1 + n) := by rw [hn]
      _ = P.heldBelow k (d + 1) := hsplit n
      _ ≤ (d + 1) * (B * (k + 1) ^ d) := hpoly

/-- A finite stretch of a field has a largest value. -/
theorem bounded_up_to (f : Nat → Nat) : ∀ d, ∃ B, ∀ m, m ≤ d → f m ≤ B
  | 0 => ⟨f 0, fun m hm => by
      have h0 : m = 0 := Nat.le_zero.mp hm
      subst h0; exact Nat.le_refl _⟩
  | d + 1 => by
    obtain ⟨B, hB⟩ := bounded_up_to f d
    refine ⟨B + f (d + 1), fun m hm => ?_⟩
    by_cases h : m ≤ d
    · have := hB m h; constructive_linarith
    · obtain rfl : m = d + 1 := by constructive_linarith
      exact Nat.le_add_left _ _

/-- **The count gap.** For a set built over atoms, read by its supports, each side has its consequence. If no
    element needs more than d atoms (supports stop), its count held by k atoms is at most a polynomial in k. If
    elements needing more and more atoms keep occurring (supports never stop), then for m as large as you like,
    2m atoms hold at least 2^m elements (√2^k at k = 2m). So a count that is faster than every polynomial and slower
    than every exponential (a half-exponential, what a half power set would need) belongs to no set whose supports
    are known to stop or known to keep occurring. Without choice this says less than an either-or: that every set
    is on one side or the other asks whether an endless search finds anything, which needs excluded middle, so that
    part is not claimed here (it was until Dec 21, 2026). -/
theorem support_count_gap (P : SupportProfile) :
    ((∃ d, ∀ m, d < m → P.exactCount m = 0) → ∃ d B, ∀ k, P.held k ≤ (d + 1) * (B * (k + 1) ^ d)) ∧
    ((∀ N, ∃ m, N ≤ m ∧ 1 ≤ P.exactCount m) → ∀ N, ∃ m, N ≤ m ∧ 2 ^ m ≤ P.held (2 * m)) := by
  constructor
  · intro ⟨d, hzero⟩
    obtain ⟨B, hB⟩ := bounded_up_to P.exactCount d
    exact ⟨d, B, held_polynomial_when_support_bounded P hzero hB⟩
  · intro h N
    obtain ⟨m, hNm, hm⟩ := h N
    exact ⟨m, hNm, held_at_least_power_of_two_when_support_size_occurs P hm⟩

/-- **Nothing in between.** No set built over atoms has a count that beats every polynomial and yet, from some point
    on, stays below 2^m at 2m atoms (√2^k at k = 2m): a half-exponential count, which a half power set would need,
    is ruled out. This is the gap stated as a refusal, so it needs no excluded middle, where the either-or (each set
    is on one side or the other) does. Why: below 2^m past N, no element needs exactly m atoms for any m ≥ N, so
    supports stop at N, and then the count is at most a polynomial. -/
theorem no_count_between_polynomial_and_exponential (P : SupportProfile)
    (beats : ∀ d B, ∃ k, (d + 1) * (B * (k + 1) ^ d) < P.held k)
    (below : ∃ N, ∀ m, N ≤ m → P.held (2 * m) < 2 ^ m) : False := by
  obtain ⟨N, hN⟩ := below
  have stops : ∀ m, N < m → P.exactCount m = 0 := fun m hm =>
    match h : P.exactCount m with
    | 0 => rfl
    | n + 1 => absurd (held_at_least_power_of_two_when_support_size_occurs P (m := m) (h ▸ Nat.succ_le_succ n.zero_le))
        (Nat.not_le_of_lt (hN m (Nat.le_of_lt hm)))
  obtain ⟨d, B, hle⟩ := (support_count_gap P).1 ⟨N, stops⟩
  obtain ⟨k, hk⟩ := beats d B
  exact Nat.not_lt_of_le (hle k) hk

/-- The basic Fraenkel model's atoms: one element per atom, support size 1. 2m atoms hold 2m of them. -/
def atoms : SupportProfile where
  exactCount := fun m => if m = 1 then 1 else 0

/-- The basic Fraenkel model's power set of the atoms: finite sets and their complements; exactly 2 elements have
    least support one given m-set (that set and its complement), so k atoms hold 2^(k+1). -/
def powersetOfAtoms : SupportProfile where
  exactCount := fun _ => 2

/-- The atoms sit on the low side: no element needs more than one atom. -/
theorem atoms_polynomial (k : Nat) : atoms.held k ≤ (1 + 1) * (1 * (k + 1) ^ 1) :=
  held_polynomial_when_support_bounded atoms (d := 1) (B := 1)
    (fun m hm => by show (if m = 1 then 1 else 0) = 0; rw [ite_eq_right (by constructive_linarith)])
    (fun m _ => by show (if m = 1 then 1 else 0) ≤ 1; split <;> constructive_linarith) k

/-- The power set sits on the high side: every support size occurs. -/
theorem powersetOfAtoms_high (m : Nat) : 2 ^ m ≤ powersetOfAtoms.held (2 * m) :=
  held_at_least_power_of_two_when_support_size_occurs powersetOfAtoms (by show 1 ≤ 2; constructive_linarith)

end FractionalPowerset.SupportCountGap
