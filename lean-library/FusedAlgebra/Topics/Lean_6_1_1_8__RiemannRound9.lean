import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-!
# Riemann, round 9: the Hilbert–Pólya string probe (DRAFT)

Small exact facts behind the Gram/Rosser analysis and the string's settings.
At a Gram point g_m, θ(g_m) = mπ, so N(g_m) = m + 1 + S(g_m) with S an integer there.

First compiled in the shared library on Nov 26, as FusedAlgebra.Topics.Lean_6_1_1_8__RiemannRound9
(namespace CircleOp.RiemannRound9, the library's convention; no proof changed).
-/

namespace CircleOp.RiemannRound9

/-- Zeros in a Gram interval: 1 plus the jump of S. -/
theorem gram_interval_count (m S1 S2 : Int) :
    (m + 1 + 1 + S2) - (m + 1 + S1) = 1 + (S2 - S1) := by constructive_linarith

/-- Gram's law holds in an interval exactly when S does not jump across it. -/
theorem gram_law_iff (S1 S2 : Int) : 1 + (S2 - S1) = 1 ↔ S2 = S1 := by
  constructor <;> intro h <;> constructive_linarith

/-- An empty Gram interval means S falls by one across it. -/
theorem empty_interval (S1 S2 : Int) (h : 1 + (S2 - S1) = 0) : S2 = S1 - 1 := by constructive_linarith

/-- Zeros in a Gram block of length l: l plus the jump of S. -/
theorem rosser_block (m l S1 S2 : Int) :
    (m + l + 1 + S2) - (m + 1 + S1) = l + (S2 - S1) := by constructive_linarith

/-- Rosser's rule holds in a block exactly when S takes the same value at its two ends. -/
theorem rosser_iff (l S1 S2 : Int) : l + (S2 - S1) = l ↔ S2 = S1 := by
  constructor <;> intro h <;> constructive_linarith

/-- Two intervals, each with at least one zero, and two zeros in all: one each. -/
theorem two_exact (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b = 2) :
    a = 1 ∧ b = 1 := by constructive_linarith_cases

/-- The same for three intervals: the counting step behind a "perfect rule". -/
theorem three_exact (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : a + b + c = 3) : a = 1 ∧ b = 1 ∧ c = 1 := by constructive_linarith_cases

/-- Turing's squeeze: zeros found on the line ≤ all zeros, and all ≤ found, so equal. -/
theorem turing_squeeze (on total : Nat) (h1 : on ≤ total) (h2 : total ≤ on) :
    on = total := by constructive_linarith

/-- A good Gram point (S even) stays good when S moves by two. -/
theorem good_parity (S : Int) (h : S % 2 = 0) : (S + 2) % 2 = 0 := by rw [Int.add_emod_right]; exact h

/-- The Fermi primon gas (k = −1): (1 + u)(1 − u) = 1 − u², i.e. ζ(s)/ζ(2s). -/
theorem fermi_factor (u : Int) : (1 + u) * (1 - u) = 1 - u * u := by constructive_ring

/-- Determinant dial: roots a, b of 1 − x + d x² (a + b = 1, ab = d) give (1 − a)(1 − b) = d.
    Was: `curvature_roots`, then `quadratic_dial_roots` (the curvature dial, renamed the determinant dial on Dec 18, 2026). -/
theorem determinant_dial_roots (a b d : Int) (h1 : a + b = 1) (h2 : a * b = d) :
    (1 - a) * (1 - b) = d := by constructive_arith

/-- Time reversal pairs each orbit with its reverse: the weight doubles (A = 2). -/
theorem time_reversal_double (w : Int) : w + w = 2 * w := by constructive_linarith

end CircleOp.RiemannRound9
