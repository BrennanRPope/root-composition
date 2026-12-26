/-
# Angle addition for cos and sin (9.2.5.4.9)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_9__angle-addition/

  The order set on Dec 13, 2026, to prove that π, built as a number, is where cos turns: cos (π/2) = 0, cos π = −1.
  Step 1 of 4 toward cos (π/2) = 0: angle addition, then cos and sin of a number, then the link between Gregory's
  sum and the angle of 1 + ix, then Machin's product and doubling.

  * The sign patterns add like the powers of i: cw (i + j) = cw i · cw j − sw i · sw j and
    sw (i + j) = sw i · cw j + cw i · sw j (`cw_sw_add`), since i^(i+j) = iⁱ · iʲ (page 9.2.5.4.8).
  * So the Cauchy product of cos a's and cos b's series, less sin a's times sin b's, is cos (a + b)'s series plus a
    corner that shrinks, the same corner as exp (a + b) = exp a · exp b (page 9.2.5.4.4). One lemma
    (`combo_gap_le`) covers both formulas; the formulas are two settings of it.
  * `cos_add_equal`: cos (a + b) = cos a · cos b − sin a · sin b, and `sin_add_equal`:
    sin (a + b) = sin a · cos b + cos a · sin b, as numbers (brackets), for every pair of fractions.

  Known math: the angle addition formulas (Ptolemy's chord table, c. 150; as series, Euler 1748).
  Mathlib: `Real.cos_add`, `Real.sin_add`. Ours: the same on brackets of fractions in core Lean, by the series
  product with the sign patterns. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_8__I

namespace Moves.Limits.AngleAddition

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.Trig

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-! ## The sign patterns add like powers of i -/

/-- cw (i + j) = cw i · cw j − sw i · sw j and sw (i + j) = sw i · cw j + cw i · sw j. -/
theorem cw_sw_add : ∀ i j, (cw (i + j) : α) = cw i * cw j - sw i * sw j ∧ (sw (i + j) : α) = sw i * cw j + cw i * sw j
  | 0, j => by rw [Nat.zero_add]; simp only [cw, sw]; constructor <;> constructive_ring
  | i + 1, j => by
    obtain ⟨h1, h2⟩ := cw_sw_add i j
    rw [show i + 1 + j = (i + j) + 1 by constructive_linarith, cw_succ, sw_succ, cw_succ, sw_succ, h1, h2]
    constructor <;> constructive_ring

theorem sw_cases (n : Nat) : (sw n : α) = 1 ∨ (sw n : α) = 0 ∨ (sw n : α) = -1 := by
  cases n with
  | zero => exact Or.inr (Or.inl rfl)
  | succ n => rw [sw_succ]; exact cw_cases n

/-- A sign 1, 0 or −1 times exp a's i-th term times exp b's j-th lies within the product of the terms for |a|, |b|. -/
theorem sign_term_bound {p : α} (hp : p = 1 ∨ p = 0 ∨ p = -1) (a b : α) (i j : Nat) :
    -(expTerm (size a) i * expTerm (size b) j) ≤ p * (expTerm a i * expTerm b j) ∧
      p * (expTerm a i * expTerm b j) ≤ expTerm (size a) i * expTerm (size b) j := by
  have hb := pm_mul_bound (expTerm_nonneg (size_nonneg a) i) (expTerm_nonneg (size_nonneg b) j)
    (expTerm_sign a i) (expTerm_sign b j)
  rcases hp with h | h | h <;> rw [h] <;> constructor <;> constructive_linarith

/-! ## One product lemma for both formulas

  Two products of series, u₁ ⊗ v₁ + ε · (u₂ ⊗ v₂), whose (i, j) terms add to p (i + j) · aⁱ/i! · bʲ/j! for a sign
  pattern p. Then the triangle is the series Σ p N · (a + b)ᴺ/N!, and the corner is bounded by |a|, |b|. -/

section Combo

variable (a b ε : α) (u₁ v₁ u₂ v₂ p : Nat → α)
  (hpt : ∀ i j, u₁ i * v₁ j + ε * (u₂ i * v₂ j) = p (i + j) * (expTerm a i * expTerm b j))

include hpt

theorem combo_diag (N : Nat) : diag u₁ v₁ N + ε * diag u₂ v₂ N = p N * expTerm (a + b) N := by
  rw [← diag_exp a b N]
  unfold diag diagIn
  rw [← rsum_mul ε, ← rsum_add, ← rsum_mul (p N)]
  apply rsum_congr; intro i _
  rw [← rsum_mul ε, ← rsum_add, ← rsum_mul (p N)]
  apply rsum_congr; intro j _
  by_cases h : i + j = N
  · simp only [h, ↓reduceIte]; rw [hpt, h]
  · simp only [h, ↓reduceIte]; constructive_ring

theorem combo_partial (M : Nat) :
    rsum u₁ M * rsum v₁ M + ε * (rsum u₂ M * rsum v₂ M) =
      rsum (fun N => p N * expTerm (a + b) N) M + (corner u₁ v₁ M + ε * corner u₂ v₂ M) := by
  rw [square_eq_tri_add_corner u₁ v₁, square_eq_tri_add_corner u₂ v₂, ← rsum_diag_eq_tri, ← rsum_diag_eq_tri]
  have ht : rsum (diag u₁ v₁) M + ε * rsum (diag u₂ v₂) M = rsum (fun N => p N * expTerm (a + b) N) M := by
    rw [← rsum_mul, ← rsum_add]
    exact rsum_congr M (fun N _ => combo_diag a b ε u₁ v₁ u₂ v₂ p hpt N)
  constructive_linarith

theorem combo_corner (hp : ∀ n, p n = 1 ∨ p n = 0 ∨ p n = -1) (M : Nat) :
    -corner (expTerm (size a)) (expTerm (size b)) M ≤ corner u₁ v₁ M + ε * corner u₂ v₂ M ∧
      corner u₁ v₁ M + ε * corner u₂ v₂ M ≤ corner (expTerm (size a)) (expTerm (size b)) M := by
  have hn : ∀ (f : Nat → α) m, -rsum f m = rsum (fun k => -f k) m := by
    intro f m; have := rsum_mul (-1) f m
    rw [show (fun k => -1 * f k) = (fun k => -f k) by funext k; constructive_ring] at this
    rw [this]; constructive_ring
  have hsum : corner u₁ v₁ M + ε * corner u₂ v₂ M =
      rsum (fun i => rsum (fun j => if i + j < M then 0 else p (i + j) * (expTerm a i * expTerm b j)) M) M := by
    unfold corner; rw [← rsum_mul, ← rsum_add]; apply rsum_congr; intro i _
    rw [← rsum_mul, ← rsum_add]; apply rsum_congr; intro j _
    by_cases h : i + j < M
    · simp only [h, ↓reduceIte]; constructive_ring
    · simp only [h, ↓reduceIte]; rw [hpt]
  have pt : ∀ i j, -(if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) ≤
        (if i + j < M then 0 else p (i + j) * (expTerm a i * expTerm b j)) ∧
      (if i + j < M then 0 else p (i + j) * (expTerm a i * expTerm b j)) ≤
        (if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) := by
    intro i j
    by_cases h : i + j < M
    · simp only [h, ↓reduceIte]; constructor <;> constructive_linarith
    · simp only [h, ↓reduceIte]; exact sign_term_bound (hp (i + j)) a b i j
  rw [hsum]; unfold corner
  constructor
  · rw [hn]; apply rsum_le; intro i _; rw [hn]; apply rsum_le; intro j _; exact (pt i j).1
  · apply rsum_le; intro i _; apply rsum_le; intro j _; exact (pt i j).2

/-- **The corner shrinks**: the combination of products is within 2 · (|a| + |b|)ᴹ/M! of the series of a + b. -/
theorem combo_gap_le (hp : ∀ n, p n = 1 ∨ p n = 0 ∨ p n = -1) {M : Nat} (hM : expStart (size a + size b) ≤ M) :
    -(2 * expTerm (size a + size b) M) ≤
        rsum u₁ M * rsum v₁ M + ε * (rsum u₂ M * rsum v₂ M) - rsum (fun N => p N * expTerm (a + b) N) M ∧
      rsum u₁ M * rsum v₁ M + ε * (rsum u₂ M * rsum v₂ M) - rsum (fun N => p N * expTerm (a + b) N) M ≤
        2 * expTerm (size a + size b) M := by
  have hc := corner_le_tail (size_nonneg a) (size_nonneg b) M
  have ht := expSum_tail_le (OrderedFieldFacts.add_nonneg (size_nonneg a) (size_nonneg b)) hM M
  rw [show M + M = 2 * M by constructive_linarith] at ht
  have hb := combo_corner a b ε u₁ v₁ u₂ v₂ p hpt hp M
  have he := combo_partial a b ε u₁ v₁ u₂ v₂ p hpt M
  constructor <;> constructive_linarith

end Combo

/-- Two numbers are equal when, past some point, a partial sum f M lies in one's cut and g M in the other's, and
    g M − f M is within 2 · (|a| + |b|)ᴹ/M! (which shrinks to 0), by **yield equal by close points at every step**. -/
theorem equal_of_gap_le (X Y : Bracket α) (a b : α) (f g : Nat → α)
    (hX : ∀ n, ∃ N0, ∀ M, N0 ≤ M → X.Holds n (f M)) (hY : ∀ n, ∃ N0, ∀ M, N0 ≤ M → Y.Holds n (g M))
    (hgap : ∀ M, expStart (size a + size b) ≤ M →
      -(2 * expTerm (size a + size b) M) ≤ g M - f M ∧ g M - f M ≤ 2 * expTerm (size a + size b) M) :
    X ≈ Y := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hc : 0 ≤ size a + size b := OrderedFieldFacts.add_nonneg (size_nonneg a) (size_nonneg b)
  let S := expStart (size a + size b)
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm (size a + size b) (j + S))
    (fun j => by
      have := expTerm_half hc (show S ≤ j + S by constructive_linarith)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
  obtain ⟨N1, h1⟩ := hX n
  obtain ⟨N2, h2⟩ := hY n
  obtain ⟨M, hM⟩ : ∃ M, M = N1 + N2 + (j + S) := ⟨_, rfl⟩
  have hdec : expTerm (size a + size b) M ≤ expTerm (size a + size b) (j + S) := by
    have : ∀ d, expTerm (size a + size b) (j + S + d) ≤ expTerm (size a + size b) (j + S) := by
      intro d; induction d with
      | zero => exact OrderedFieldFacts.le_refl
      | succ d ih =>
        have := expTerm_half hc (show S ≤ j + S + d by constructive_linarith)
        have := expTerm_nonneg hc (j + S + d + 1)
        rw [show j + S + (d + 1) = (j + S + d) + 1 by constructive_linarith]; constructive_linarith
    have := this (N1 + N2); rw [show j + S + (N1 + N2) = M by constructive_linarith] at this; exact this
  have hg := hgap M (show S ≤ M by constructive_linarith)
  refine ⟨f M, g M, h1 M (by constructive_linarith), h2 M (by constructive_linarith), ?_, ?_⟩ <;> constructive_linarith

/-! ## The two formulas -/

/-- **cos (a + b) = cos a · cos b − sin a · sin b**, for every pair of fractions. -/
theorem cos_add_equal (a b : α) :
    cos (a + b) ≈ add (mul (cos a) (cos b)) (neg (mul (sin a) (sin b))) := by
  have hpt : ∀ i j, cp a i * cp b j + (-1) * (sp a i * sp b j) = cw (i + j) * (expTerm a i * expTerm b j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).1]; constructive_ring
  apply equal_of_gap_le _ _ a b (fun M => rsum (cp (a + b)) M)
    (fun M => rsum (cp a) M * rsum (cp b) M + -(rsum (sp a) M * rsum (sp b) M))
  · exact cos_holds (a + b)
  · intro n
    obtain ⟨A, hA⟩ := cos_holds a n; obtain ⟨B, hB⟩ := cos_holds b n
    obtain ⟨C, hC⟩ := sin_holds a n; obtain ⟨D, hD⟩ := sin_holds b n
    exact ⟨A + B + C + D, fun M hM => add_holds (mul_holds (hA M (by constructive_linarith)) (hB M (by constructive_linarith)))
      (neg_holds (mul_holds (hC M (by constructive_linarith)) (hD M (by constructive_linarith))))⟩
  · intro M hM
    have := combo_gap_le a b (-1) (cp a) (cp b) (sp a) (sp b) cw hpt cw_cases hM
    have e : rsum (fun N => cw N * expTerm (a + b) N) M = rsum (cp (a + b)) M := rfl
    rw [e] at this
    constructor <;> constructive_linarith

/-- **sin (a + b) = sin a · cos b + cos a · sin b**, for every pair of fractions. -/
theorem sin_add_equal (a b : α) :
    sin (a + b) ≈ add (mul (sin a) (cos b)) (mul (cos a) (sin b)) := by
  have hpt : ∀ i j, sp a i * cp b j + 1 * (cp a i * sp b j) = sw (i + j) * (expTerm a i * expTerm b j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).2]; constructive_ring
  apply equal_of_gap_le _ _ a b (fun M => rsum (sp (a + b)) M)
    (fun M => rsum (sp a) M * rsum (cp b) M + rsum (cp a) M * rsum (sp b) M)
  · exact sin_holds (a + b)
  · intro n
    obtain ⟨A, hA⟩ := sin_holds a n; obtain ⟨B, hB⟩ := cos_holds b n
    obtain ⟨C, hC⟩ := cos_holds a n; obtain ⟨D, hD⟩ := sin_holds b n
    exact ⟨A + B + C + D, fun M hM => add_holds (mul_holds (hA M (by constructive_linarith)) (hB M (by constructive_linarith)))
      (mul_holds (hC M (by constructive_linarith)) (hD M (by constructive_linarith)))⟩
  · intro M hM
    have := combo_gap_le a b 1 (sp a) (cp b) (cp a) (sp b) sw hpt sw_cases hM
    have e : rsum (fun N => sw N * expTerm (a + b) N) M = rsum (sp (a + b)) M := rfl
    rw [e] at this
    constructor <;> constructive_linarith

end Generic

end Moves.Limits.AngleAddition
