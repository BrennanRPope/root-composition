/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_3__GolfCRT: proof golf, hole four, the Chinese remainder theorem
  (tree 9.2.5.3.3)

  Brennan, Dec 11, 2026, picking the next hole: "Chinese remainder".

  Not in the repo before this (the proof index had only a decide check of the 14 × 15 grid on page 7.4.3.1). The
  picture: put the numbers on two helices at once, one with m steps a turn and one with n. When m and n share no
  factor, there is a number that steps one notch on the m-helix while it makes only whole turns on the n-helix (the
  lone step), and one the other way round. Any pair of positions is then reached by taking a lone steps of the first
  kind and b of the second. The two lone steps come from Bezout's identity, proved without choice by Euclid's walk
  in WholeNumberFacts (Dec 18, 2026; core's `Nat.extendedGcd_bezout` reaches choice).

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs

namespace Moves.ProofGolf.CRT

open CircleOp.Cube

/-- **yield lone step witness** (candidate): when m and n share no factor, some number steps one notch on the m-helix and
    makes only whole turns on the n-helix: e ≡ 1 mod m and e ≡ 0 mod n. It is n·t from Bezout's 1 = m·s + n·t (WholeNumberFacts).
    Not an RCL move: the move yield lone step witness was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Nat.chineseRemainder`. -/
theorem exists_modEq_one_zero_of_coprime {m n : Nat} (h : Nat.Coprime m n) : ∃ e : Int, MEq m e 1 ∧ MEq n e 0 := by
  obtain ⟨x, y, e⟩ := WholeNumberFacts.Coprime.exists_combination h
  exact ⟨n * y, ⟨-x, by rw [show (n : Int) * y - 1 = (m * x + n * y) - 1 - m * x by constructive_ring, ← e]; constructive_ring⟩,
    ⟨y, by constructive_ring⟩⟩

/-- **The Chinese remainder theorem**, in moves: for m, n sharing no factor, any pair of positions a on the m-helix
    and b on the n-helix is reached together: a lone steps of the first kind plus b of the second. -/
theorem crt {m n : Nat} (h : Nat.Coprime m n) (a b : Int) : ∃ x : Int, MEq m x a ∧ MEq n x b := by
  obtain ⟨e, he1, he0⟩ := exists_modEq_one_zero_of_coprime h
  obtain ⟨f, hf1, hf0⟩ := exists_modEq_one_zero_of_coprime (WholeNumberFacts.Coprime.symm h)
  refine ⟨a * e + b * f, ?_, ?_⟩
  · exact MEq.trans (MEq.add (MEq.mul (MEq.refl _ a) he1) (MEq.mul (MEq.refl _ b) hf0)) ⟨0, by constructive_ring⟩
  · exact MEq.trans (MEq.add (MEq.mul (MEq.refl _ a) he0) (MEq.mul (MEq.refl _ b) hf1)) ⟨0, by constructive_ring⟩

/-- **The meeting is unique** mod m·n: two numbers at the same place on both helices are at the same place on the
    m·n-helix. -/
theorem crt_unique {m n : Nat} (h : Nat.Coprime m n) {x y : Int} (hm : MEq m x y) (hn : MEq n x y) :
    MEq (m * n) x y := by
  unfold MEq at *
  rw [Int.ofNat_dvd_left] at hm hn ⊢
  exact WholeNumberFacts.Coprime.mul_dvd_of_dvd_of_dvd h hm hn

/-! ## Examples: m = 3, n = 5 -/

/-- 10 is the lone step for 3 (one notch on the 3-helix, two whole turns on the 5-helix); 6 is the lone step for 5.
    The place 2 on the 3-helix and 3 on the 5-helix is 2·10 + 3·6 = 38, which is 8 on the 15-helix. -/
example : (10 % 3, 10 % 5, 6 % 3, 6 % 5) = (1, 0, 0, 1) := rfl
example : (38 % 15, 8 % 3, 8 % 5) = (8, 2, 3) := rfl

end Moves.ProofGolf.CRT
