/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat: proof golf, hole two, Fermat's little theorem (tree 9.2.5.3.1)
  ================================================================================================================

  Brennan, Dec 11, 2026, on a call, after the first hole: "are there some other proofs that we want to try to
  tackle? ... Proof golf"; then, on the pick: "let's just do Fermat's uh, little theorem and see how it goes."

  The repo already proves Fermat's little theorem (`CircleOp.Cube.fermat`, page 7.3.1), through the p-cube:
  (1 + x)ᵖ ≡ 1 + xᵖ mod p (`frobenius`), then a walk up from 0. That proof is kept as it is. This file rewrites it
  in moves.

  **The idea in moves.** Climb x p times on dial 1 (compose x with itself p times). The climb's stretch is (1 + x)ᵖ
  (`stretch_climb`), and on the p-cube every middle layer is a multiple of p, so mod p only the two end corners are
  left: the climb lands where the plain power xᵖ does. Then walk up the ones on dial 0 (a + 1 is a turned by 1):
  each step is one more climb, and the p-th power passes straight through it. On the helix with p steps a turn,
  with height ln n, the p-th power is a climb with no turning: aᵖ sits straight above a.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs

namespace Moves.ProofGolf.Fermat

open CircleOp CircleOp.Cube Lean.Grind Moves

/-! ## The candidate move: a prime climb is a power -/

/-- **yield climb as power** (candidate): climb x p times on dial 1, with p prime, and you land where the plain
    p-th power lands, mod p. The climb's stretch is (1 + x)ᵖ (climb), and the p-cube keeps only its two end corners
    mod p (`frobenius`). SQL reading: a recursive query run p times returns, mod p, what `POWER(x, p)` returns. -/
theorem yield_climb_as_power {p : Nat} (hp : IsPrime p) (x : Int) : MEq p (wpow 1 x p) (x ^ p) := by
  have h : 1 + 1 * wpow 1 x p = (1 + 1 * x) ^ p := by rw [← stretch_lift, lift_climb, stretch_climb]
  obtain ⟨c, hc⟩ := frobenius hp x
  exact ⟨c, by simp only [Int.one_mul] at h; omega⟩

/-! ## The golf: Fermat's little theorem -/

/-- **Fermat's little theorem**, in moves: aᵖ ≡ a mod p. Walk up the ones on dial 0; at each step, (1 + a)ᵖ is one
    more than the climb of a (climb), the climb is aᵖ mod p (yield climb as power), and aᵖ is a by the walk so far. -/
theorem little_fermat {p : Nat} (hp : IsPrime p) : ∀ a : Nat, MEq p ((a : Int) ^ p) a
  | 0 => ⟨0, by rw [Int.natCast_zero, Int.zero_pow (by have := hp.1; omega)]; rfl⟩
  | a + 1 => by
    have h : 1 + 1 * wpow 1 (a : Int) p = (1 + 1 * (a : Int)) ^ p := by rw [← stretch_lift, lift_climb, stretch_climb]
    simp only [Int.one_mul] at h
    rw [show ((a + 1 : Nat) : Int) = 1 + a by push_cast; grind, ← h]
    exact MEq.add (MEq.refl _ 1) (MEq.trans (yield_climb_as_power hp a) (little_fermat hp a))

/-! ## Examples: p = 5 -/

example : wpow 1 (2 : Int) 5 = 242 := by decide
example : MEq 5 (wpow 1 (2 : Int) 5) (2 ^ 5) := ⟨42, by decide⟩
example : (3 : Nat) ^ 5 % 5 = 3 := by decide

end Moves.ProofGolf.Fermat
