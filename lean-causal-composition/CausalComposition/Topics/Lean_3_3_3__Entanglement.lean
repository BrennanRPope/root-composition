/-
  3.3.3 Entanglement against the axioms: the pieces proved
  =========================================================

  Companion: topics/3__quantum/3_3_3__entanglement/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.

  What is proved here (the page's check labels in brackets):

    1. Bell's bound for any mix of fixed answers [E1]. A pair that met, synced frames and parted carries a list of
       fixed answers (one entry per hidden start). Each entry gives CHSH = ±2, so the total over any list of n entries
       lies between −2n and 2n: the average stays within 2. (4.4.26 proved one entry; this is the mix.)
    2. Mermin's bound for three places [E8]: fixed answers at three spots give
       a₁b₁c₁ − a₁b₂c₂ − a₂b₁c₂ − a₂b₂c₁ = ±2, so any mix stays within 2, where quantum mechanics reaches 4.
    3. One cell, not two frames [E8]. Two separate frames can only make a table of amplitudes that is an outer
       product, and an outer product has determinant 0, in any commutative ring. The singlet's table [[0, 1], [−1, 0]]
       has determinant 1, so it is not two frames, wherever 1 ≠ 0.
    4. The half turn trades nothing [E5]. A reading rule that is a straight line in the settled frame,
       c + d·x (the half turn is 1/2 + (1/2)·b·n), averages over the other side's draw to c·(total weight) +
       d·(average frame): only the average frame enters, and the other side's choice can't move it.
    5. The sharp rule trades [E5]: on the lopsided pair (3/5, 4/5), Bob reading along z gets 9/25 both ways with the
       half turn, but 9/25 or 0 with the sharp rule (numbers in fiftieths squared, from checks.py).

    6. The half turn reaches 2√2 and never more [E3, E4] (added Dec 2, 2026): 8 − S² is a sum of squares for unit
       directions (Tsirelson's bound), the usual settings reach S² = 8 with s = 1/√2 written as 2s² = 1, and the
       half-turn chances give correlation −a·b and send no signal.

  What is not proved here, and why: Mermin's 4 and Toner and Verstraete's monogamy need complex numbers, which core
  Lean lacks; they are floating-point checks in checks.py. Section 6 states 2√2 through 2s² = 1 and the bound as a
  sum of squares, which is ≤ 8 wherever squares are not negative.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Entanglement

open Lean.Grind

set_option linter.unusedSectionVars false

/-- A fixed answer, ±1, written as a Bool. -/
def val (b : Bool) : Int := if b then 1 else -1

/-- CHSH for one hidden start: fixed answers A₀, A₁ on one side and B₀, B₁ on the other. -/
def chshFixed (s : Bool × Bool × Bool × Bool) : Int :=
  let (a₀, a₁, b₀, b₁) := s
  val a₀ * val b₀ + val a₀ * val b₁ + val a₁ * val b₀ - val a₁ * val b₁

/-- 1a. Every hidden start gives CHSH = 2 or −2. -/
theorem chshFixed_pm (s : Bool × Bool × Bool × Bool) : chshFixed s = 2 ∨ chshFixed s = -2 := by
  obtain ⟨a₀, a₁, b₀, b₁⟩ := s
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> decide

/-- 1b. Bell's bound for any mix: summed over any list of hidden starts, CHSH lies within ±2 × (number of starts). -/
theorem chsh_mix (l : List (Bool × Bool × Bool × Bool)) :
    -2 * (l.length : Int) ≤ (l.map chshFixed).sum ∧ (l.map chshFixed).sum ≤ 2 * (l.length : Int) := by
  induction l with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases chshFixed_pm s with h | h <;> rw [h] <;> constructive_linarith_cases

/-- Mermin's sum for three spots with fixed answers. -/
def merminFixed (s : Bool × Bool × Bool × Bool × Bool × Bool) : Int :=
  let (a₁, a₂, b₁, b₂, c₁, c₂) := s
  val a₁ * val b₁ * val c₁ - val a₁ * val b₂ * val c₂ - val a₂ * val b₁ * val c₂ - val a₂ * val b₂ * val c₁

/-- 2a. Fixed answers at three spots give Mermin's sum = ±2. -/
theorem merminFixed_pm (s : Bool × Bool × Bool × Bool × Bool × Bool) :
    merminFixed s = 2 ∨ merminFixed s = -2 := by
  obtain ⟨a₁, a₂, b₁, b₂, c₁, c₂⟩ := s
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide

/-- 2b. Mermin's bound for any mix of three-spot hidden starts. -/
theorem mermin_mix (l : List (Bool × Bool × Bool × Bool × Bool × Bool)) :
    -2 * (l.length : Int) ≤ (l.map merminFixed).sum ∧ (l.map merminFixed).sum ≤ 2 * (l.length : Int) := by
  induction l with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases merminFixed_pm s with h | h <;> rw [h] <;> constructive_linarith_cases

section Ring
variable {R : Type} [CommRing R]

/-- 3a. Two separate frames u and v make the table uᵢvⱼ, whose determinant is 0. -/
theorem two_frames_det (u₀ u₁ v₀ v₁ : R) : (u₀ * v₀) * (u₁ * v₁) - (u₀ * v₁) * (u₁ * v₀) = 0 := by
  constructive_ring

/-- 3b. The singlet's table [[0, 1], [−1, 0]] is not made by two frames, wherever 1 ≠ 0. -/
theorem singlet_one_cell (h : (1 : R) ≠ 0) :
    ¬ ∃ u₀ u₁ v₀ v₁ : R, u₀ * v₀ = 0 ∧ u₀ * v₁ = 1 ∧ u₁ * v₀ = -1 ∧ u₁ * v₁ = 0 := by
  rintro ⟨u₀, u₁, v₀, v₁, h00, h01, h10, h11⟩
  have hd := two_frames_det u₀ u₁ v₀ v₁
  rw [h00, h01, h10, h11] at hd
  exact h (by constructive_arith)

/-- 4. A straight-line reading rule averages to the average frame: over the other side's two outcomes with
    weights w₁, w₂ and settled frames x₁, x₂, the reader's chance is c·(w₁ + w₂) + d·(w₁x₁ + w₂x₂). -/
theorem straight_rule_average (c d w₁ w₂ x₁ x₂ : R) :
    w₁ * (c + d * x₁) + w₂ * (c + d * x₂) = c * (w₁ + w₂) + d * (w₁ * x₁ + w₂ * x₂) := by
  constructive_ring

end Ring

/-- 5. The lopsided pair (3/5, 4/5), Bob reading along z, chances in units of 1/2500. Alice drawing along z:
    weights 18/50 and 32/50, Bob's frames +z and −z. Drawing along x: weights 25/50 each, Bob's frame has z-part
    −7/25. Half turn: 50·(1 + z)/2 gives 50, 0 and 18; sharp rule: 50, 0 and 0. -/
theorem half_turn_trades_nothing : 18 * 50 + 32 * 0 = 25 * 18 + 25 * 18 := by decide

theorem sharp_rule_trades : 18 * 50 + 32 * 0 ≠ 25 * 0 + 25 * 0 := by decide

/-! ## 6. The half turn reaches 2√2 and never more [E3, E4]

  Added Dec 2, 2026 for Reality Check's target Q5. Readings are unit directions a, c (Alice) and b, d (Bob) in
  space, and the half-turn rule gives a pair the joint chance (1 − x·y·(a·b))/4 for answers x, y = ±1, so the
  correlation is −a·b. The CHSH sum of the plain correlations a·b is S = a·(b + d) + c·(b − d) (the singlet's
  minus sign flips S and leaves S² alone). Then:

    6a. `chsh_sos`: 2(|a|²|b+d|² + |c|²|b−d|²) − S² is a sum of squares, in any commutative ring (Lagrange's
        identity twice, then 2(x² + y²) − (x + y)² = (x − y)²).
    6b. `half_turn_never_more`: with unit directions, 8 − S² is that sum of squares, so wherever squares are not
        negative (the reals), S² ≤ 8: never past 2√2. This is Tsirelson's bound for the half-turn rule.
    6c. `half_turn_reaches`: a = x, c = y, b = (x + y)/√2, d = (x − y)/√2 give S = 4/√2 = 2√2 exactly (S² = 8),
        stated with s = 1/√2, that is 2s² = 1.
    6d. `half_turn_correlation`: the joint chances (1 − x·y·e)/4 give the correlation −e, with e = a·b.
    6e. `half_turn_no_signal`: Bob's chance of y, summed over Alice's answers, is 1/2 whatever her direction.

  What this does not prove: that the half-turn rule itself follows from the axioms. That chain is C44 (the chance
  is the half turn), C98 (threads from flagged axioms 6 and 7) and C72, with C98's step that readings keep their
  entry resting on the append-only log (C25, a hypothesis).
-/

section HalfTurn
variable {R : Type} [CommRing R]

/-- 6a. The sum-of-squares certificate behind Tsirelson's bound, in any commutative ring. -/
theorem chsh_sos (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : R) :
    2 * ((a₁*a₁ + a₂*a₂ + a₃*a₃) * ((b₁+d₁)*(b₁+d₁) + (b₂+d₂)*(b₂+d₂) + (b₃+d₃)*(b₃+d₃))
       + (c₁*c₁ + c₂*c₂ + c₃*c₃) * ((b₁-d₁)*(b₁-d₁) + (b₂-d₂)*(b₂-d₂) + (b₃-d₃)*(b₃-d₃)))
    - (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) + (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
      * (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) + (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
    = 2 * ((a₂*(b₃+d₃) - a₃*(b₂+d₂))*(a₂*(b₃+d₃) - a₃*(b₂+d₂))
         + (a₃*(b₁+d₁) - a₁*(b₃+d₃))*(a₃*(b₁+d₁) - a₁*(b₃+d₃))
         + (a₁*(b₂+d₂) - a₂*(b₁+d₁))*(a₁*(b₂+d₂) - a₂*(b₁+d₁)))
    + 2 * ((c₂*(b₃-d₃) - c₃*(b₂-d₂))*(c₂*(b₃-d₃) - c₃*(b₂-d₂))
         + (c₃*(b₁-d₁) - c₁*(b₃-d₃))*(c₃*(b₁-d₁) - c₁*(b₃-d₃))
         + (c₁*(b₂-d₂) - c₂*(b₁-d₁))*(c₁*(b₂-d₂) - c₂*(b₁-d₁)))
    + (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) - (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
      * (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) - (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃))) := by
  constructive_ring

/-- 6b. With unit directions, 8 − S² is a sum of squares: the half turn never passes 2√2. -/
theorem half_turn_never_more (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : R)
    (ha : a₁*a₁ + a₂*a₂ + a₃*a₃ = 1) (hc : c₁*c₁ + c₂*c₂ + c₃*c₃ = 1)
    (hb : b₁*b₁ + b₂*b₂ + b₃*b₃ = 1) (hd : d₁*d₁ + d₂*d₂ + d₃*d₃ = 1) :
    8 - (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) + (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
      * (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) + (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
    = 2 * ((a₂*(b₃+d₃) - a₃*(b₂+d₂))*(a₂*(b₃+d₃) - a₃*(b₂+d₂))
         + (a₃*(b₁+d₁) - a₁*(b₃+d₃))*(a₃*(b₁+d₁) - a₁*(b₃+d₃))
         + (a₁*(b₂+d₂) - a₂*(b₁+d₁))*(a₁*(b₂+d₂) - a₂*(b₁+d₁)))
    + 2 * ((c₂*(b₃-d₃) - c₃*(b₂-d₂))*(c₂*(b₃-d₃) - c₃*(b₂-d₂))
         + (c₃*(b₁-d₁) - c₁*(b₃-d₃))*(c₃*(b₁-d₁) - c₁*(b₃-d₃))
         + (c₁*(b₂-d₂) - c₂*(b₁-d₁))*(c₁*(b₂-d₂) - c₂*(b₁-d₁)))
    + (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) - (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃)))
      * (a₁*(b₁+d₁) + a₂*(b₂+d₂) + a₃*(b₃+d₃) - (c₁*(b₁-d₁) + c₂*(b₂-d₂) + c₃*(b₃-d₃))) := by
  have h := chsh_sos a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃
  rw [ha, hc] at h
  have hsum : ((b₁+d₁)*(b₁+d₁) + (b₂+d₂)*(b₂+d₂) + (b₃+d₃)*(b₃+d₃))
      + ((b₁-d₁)*(b₁-d₁) + (b₂-d₂)*(b₂-d₂) + (b₃-d₃)*(b₃-d₃))
      = 2 * (b₁*b₁ + b₂*b₂ + b₃*b₃) + 2 * (d₁*d₁ + d₂*d₂ + d₃*d₃) := by constructive_ring
  rw [hb, hd] at hsum
  constructive_arith

/-- 6c. The half turn reaches 2√2: with s = 1/√2 (2s² = 1), a = (1,0,0), c = (0,1,0), b = (s,s,0),
    d = (s,−s,0) are unit directions and S = 4s, so S² = 8. -/
theorem half_turn_reaches (s : R) (hs : 2 * (s * s) = 1) :
    s*s + s*s + 0*0 = 1 ∧
    (1*(s+s) + 0*(s+(-s)) + 0*(0+0) + (0*(s-s) + 1*(s-(-s)) + 0*(0-0))) = 4 * s ∧
    (4 * s) * (4 * s) = 8 := by
  refine ⟨by constructive_arith, by constructive_ring, by constructive_arith⟩

/-- 6d. Joint chances (1 − x·y·e)/4 (here times 4) give the correlation −e: summing x·y·4P over the four
    answer pairs (+,+), (+,−), (−,+), (−,−) gives −4e. -/
theorem half_turn_correlation (e : R) :
    1 * (1 - e) + (-1) * (1 + e) + (-1) * (1 + e) + 1 * (1 - e) = -4 * e := by
  constructive_ring

/-- 6e. No signal: Bob's chance of y (times 4), summed over Alice's two answers, is 2 (a chance of 1/2),
    whatever e = a·b her direction makes. -/
theorem half_turn_no_signal (e y : R) : (1 - 1 * y * e) + (1 - (-1) * y * e) = 2 := by
  constructive_ring

end HalfTurn

end Entanglement
