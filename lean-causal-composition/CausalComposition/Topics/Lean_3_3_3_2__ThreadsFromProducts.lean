/-
  3.3.3.2 Threads from products: axiom 4's last two parts from axioms 6 and 7
  ============================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base and the ring prover.

  Setting. Under axiom 7 a pair of cells has one joint record, a 2 × 2 table T (rows: A's two values, columns: B's).
  Two separate frames make an outer product, whose determinant is 0 (Entanglement.two_frames_det), so the
  determinant of T measures the thread. Under axiom 6 a cell's own turn multiplies its values: A's turn acts on the
  table as A · T and B's as T · Bᵀ. Everything below holds in any commutative ring.

    1. local_det: det(A · T · Bᵀ) = det A · det B · det T.
       local_never_opens / local_never_closes: so the ends' own turns can't open a thread, and turns that can be
       undone can't close one. A thread outlives the meeting that made it. [T2]
    2. trade_det: the trade p · (stay) + q · (swap) on two separate frames u, v leaves a table with determinant
       −p · q · (u₀v₁ − u₁v₀)²: a meeting that both keeps and swaps ties any two cells that differ. [T3]
    3. reading_forced: a reading at A that keeps its entry (its output is the outcome's own line) and gives the
       half-turn chances for every record has row m with m₁ = 0 and m₀² = 1, wherever squares of nonzero things
       are nonzero: the reading is the projection, up to a sign. [T5]
    4. bloch_before (real case): B's own table ρ = Tᵀ · T has tr(ρ²) = (tr ρ)² − 2 (det T)², so with tr ρ = 1
       B's settledness squared is 1 − 4 (det T)²: how unsettled B is before A is read is exactly the thread. [T5]
    5. setting_free (real case): whichever way A reads, (c, s) with c² + s² = 1, the average of B's tables over A's
       two outcomes is Tᵀ · T: A's choice sends nothing. [T5]

  What is not proved here: the complex case (core Lean has no complex numbers), random joint turns leaving threads
  (a known theorem, Zanardi, Zalka and Faoro 2000, checked numerically), and the 2√2 value.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ThreadsFromProducts

open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- The determinant of a 2 × 2 table [[a, b], [c, d]]. -/
def det2 (a b c d : R) : R := a * d - b * c

/-- 1. A's turn [[a₀₀, a₀₁], [a₁₀, a₁₁]] on the rows and B's turn on the columns multiply the table's determinant by
    det A · det B. -/
theorem local_det (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : R) :
    det2
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₀₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₀₁)
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₁₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₁₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₀₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₀₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₁₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₁₁)
    = det2 a₀₀ a₀₁ a₁₀ a₁₁ * det2 b₀₀ b₀₁ b₁₀ b₁₁ * det2 t₀₀ t₀₁ t₁₀ t₁₁ := by
  unfold det2; constructive_ring

/-- 1a. Local turns never open a thread: an untied table stays untied. -/
theorem local_never_opens (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : R)
    (h : det2 t₀₀ t₀₁ t₁₀ t₁₁ = 0) :
    det2
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₀₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₀₁)
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₁₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₁₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₀₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₀₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₁₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₁₁) = 0 := by
  rw [local_det, h]; constructive_ring

/-- 1b. Local turns that can be undone (det A and det B have inverses α, β) never close a thread. -/
theorem local_never_closes (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ t₀₀ t₀₁ t₁₀ t₁₁ α β : R)
    (hα : det2 a₀₀ a₀₁ a₁₀ a₁₁ * α = 1) (hβ : det2 b₀₀ b₀₁ b₁₀ b₁₁ * β = 1)
    (h : det2 t₀₀ t₀₁ t₁₀ t₁₁ ≠ 0) :
    det2
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₀₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₀₁)
      ((a₀₀ * t₀₀ + a₀₁ * t₁₀) * b₁₀ + (a₀₀ * t₀₁ + a₀₁ * t₁₁) * b₁₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₀₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₀₁)
      ((a₁₀ * t₀₀ + a₁₁ * t₁₀) * b₁₀ + (a₁₀ * t₀₁ + a₁₁ * t₁₁) * b₁₁) ≠ 0 := by
  rw [local_det]
  intro h0
  apply h
  have e : det2 t₀₀ t₀₁ t₁₀ t₁₁
      = (det2 a₀₀ a₀₁ a₁₀ a₁₁ * α) * (det2 b₀₀ b₀₁ b₁₀ b₁₁ * β) * det2 t₀₀ t₀₁ t₁₀ t₁₁ := by
    rw [hα, hβ]; constructive_ring
  rw [e]
  have e2 : (det2 a₀₀ a₀₁ a₁₀ a₁₁ * α) * (det2 b₀₀ b₀₁ b₁₀ b₁₁ * β) * det2 t₀₀ t₀₁ t₁₀ t₁₁
      = (det2 a₀₀ a₀₁ a₁₀ a₁₁ * det2 b₀₀ b₀₁ b₁₀ b₁₁ * det2 t₀₀ t₀₁ t₁₀ t₁₁) * (α * β) := by constructive_ring
  rw [e2, h0]; constructive_ring

/-- 2. The trade p · (stay) + q · (swap) on two separate frames u and v. The table's entries are
    (p + q)u₀v₀, p·u₀v₁ + q·u₁v₀, p·u₁v₀ + q·u₀v₁, (p + q)u₁v₁, and its determinant is −p·q·(u₀v₁ − u₁v₀)². -/
theorem trade_det (p q u₀ u₁ v₀ v₁ : R) :
    det2 ((p + q) * u₀ * v₀) (p * u₀ * v₁ + q * u₁ * v₀) (p * u₁ * v₀ + q * u₀ * v₁) ((p + q) * u₁ * v₁)
    = -(p * q * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₁ - u₁ * v₀)) := by
  unfold det2; constructive_ring

/-- 2a. Up meets down (u = (1, 0), v = (0, 1)): the trade leaves determinant −p·q. -/
theorem trade_up_down (p q : R) :
    det2 ((p + q) * 1 * 0) (p * 1 * 1 + q * 0 * 0) (p * 0 * 0 + q * 1 * 1) ((p + q) * 0 * 1) = -(p * q) := by
  unfold det2; constructive_ring

/-- 3. A reading at A that keeps its entry has output on the outcome's line a = (1, 0), so it acts as |a⟩⟨m|; its
    chance on the record T (real case) is Σⱼ (m₀ T₀ⱼ + m₁ T₁ⱼ)². If this equals the half-turn chance Σⱼ T₀ⱼ² for
    every record, then m₀² = 1 and m₁² = 0, so m₁ = 0 wherever only 0 squares to 0. -/
theorem reading_forced (m₀ m₁ : R) (hred : ∀ x : R, x * x = 0 → x = 0)
    (hchance : ∀ t₀₀ t₀₁ t₁₀ t₁₁ : R,
      (m₀ * t₀₀ + m₁ * t₁₀) * (m₀ * t₀₀ + m₁ * t₁₀) + (m₀ * t₀₁ + m₁ * t₁₁) * (m₀ * t₀₁ + m₁ * t₁₁)
        = t₀₀ * t₀₀ + t₀₁ * t₀₁) :
    m₀ * m₀ = 1 ∧ m₁ = 0 := by
  have h1 := hchance 1 0 0 0
  have h2 := hchance 0 0 1 0
  constructor
  · constructive_arith
  · apply hred; constructive_arith

/-- 4. B's own table before A is read (real case): ρ = Tᵀ T. Then tr(ρ²) = (tr ρ)² − 2 (det T)². -/
theorem bloch_before (t₀₀ t₀₁ t₁₀ t₁₁ : R) :
    let r₀₀ := t₀₀ * t₀₀ + t₁₀ * t₁₀
    let r₀₁ := t₀₀ * t₀₁ + t₁₀ * t₁₁
    let r₁₁ := t₀₁ * t₀₁ + t₁₁ * t₁₁
    r₀₀ * r₀₀ + 2 * (r₀₁ * r₀₁) + r₁₁ * r₁₁
      = (r₀₀ + r₁₁) * (r₀₀ + r₁₁) - 2 * (det2 t₀₀ t₀₁ t₁₀ t₁₁ * det2 t₀₀ t₀₁ t₁₀ t₁₁) := by
  intro r₀₀ r₀₁ r₁₁
  simp only [r₀₀, r₀₁, r₁₁]; unfold det2; constructive_ring

/-- 4a. With the record's total chance 1 (tr ρ = 1), B's settledness squared 2 tr(ρ²) − 1 is 1 − 4 (det T)². -/
theorem settledness_is_thread (t₀₀ t₀₁ t₁₀ t₁₁ : R)
    (hn : t₀₀ * t₀₀ + t₁₀ * t₁₀ + (t₀₁ * t₀₁ + t₁₁ * t₁₁) = 1) :
    2 * ((t₀₀ * t₀₀ + t₁₀ * t₁₀) * (t₀₀ * t₀₀ + t₁₀ * t₁₀)
        + 2 * ((t₀₀ * t₀₁ + t₁₀ * t₁₁) * (t₀₀ * t₀₁ + t₁₀ * t₁₁))
        + (t₀₁ * t₀₁ + t₁₁ * t₁₁) * (t₀₁ * t₀₁ + t₁₁ * t₁₁)) - 1
      = 1 - 4 * (det2 t₀₀ t₀₁ t₁₀ t₁₁ * det2 t₀₀ t₀₁ t₁₀ t₁₁) := by
  have h := bloch_before t₀₀ t₀₁ t₁₀ t₁₁
  simp only at h
  rw [h, hn]; constructive_ring

/-- 5. A reads along (c, s) with c² + s² = 1: outcome "along" leaves B the row c·T₀ + s·T₁, outcome "across" the row
    −s·T₀ + c·T₁. Summed over both outcomes, B's table is the same as before A chose: Tᵀ T, entry by entry. -/
theorem setting_free (c s t₀₀ t₀₁ t₁₀ t₁₁ : R) (h : c * c + s * s = 1) :
    (c * t₀₀ + s * t₁₀) * (c * t₀₀ + s * t₁₀) + (-s * t₀₀ + c * t₁₀) * (-s * t₀₀ + c * t₁₀)
      = t₀₀ * t₀₀ + t₁₀ * t₁₀ ∧
    (c * t₀₀ + s * t₁₀) * (c * t₀₁ + s * t₁₁) + (-s * t₀₀ + c * t₁₀) * (-s * t₀₁ + c * t₁₁)
      = t₀₀ * t₀₁ + t₁₀ * t₁₁ ∧
    (c * t₀₁ + s * t₁₁) * (c * t₀₁ + s * t₁₁) + (-s * t₀₁ + c * t₁₁) * (-s * t₀₁ + c * t₁₁)
      = t₀₁ * t₀₁ + t₁₁ * t₁₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> constructive_arith

end ThreadsFromProducts
