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

/-! ## The turn move, and the cube fact under Fermat rewritten with it (built Dec 11, after hole two) -/

/-- **yield prime divides binomial coefficient** (candidate): turning the p axes of the p-cube round makes every axis alike, so a count
    of marked corners (a corner with k switches on, one of them marked) comes in p equal groups, one per marked
    axis: k · N = p · M. With p prime and 0 < k < p, k shares nothing with p, so p divides N itself.
    Brennan, Dec 11, 2026: "Let's build it." Renamed on his review the same day (first yield groups of p): it is the
    count N, here the combination count C(p, k), that p divides, not each combination.
    Plain words: A count that splits into p equal groups, for a prime p, is divisible by p.
    Formal: for p prime, 0 < k < p and k·N = p·M: p ∣ N (so p ∣ C(p, k)).
Mathlib: `Nat.Prime.dvd_choose_self`.
    Standard terms: p divides the binomial coefficient C(p, k) for 0 < k < p (number theory; Mathlib `Nat.Prime.dvd_choose_self`); freshman's dream, the Frobenius map (algebra, coding theory).
    Was: yield prime divides combination count (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_prime_divides_binomial_coefficient {p k N M : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) (h : k * N = p * M) :
    p ∣ N :=
  (coprime_of_lt hp hk0 hkp).dvd_of_dvd_mul_left ⟨M, h⟩

/-- The cube fact under Fermat, (1 + x)ᵖ ≡ 1 + xᵖ, rewritten with the turn: cut the climb's stretch into the
    p-cube's corner layers; the turn puts every middle layer in groups of p, so only the two end corners are
    left. The library's `frobenius` (page 7.3.1) is kept as it is; the golf now runs through this one. -/
theorem frobenius_by_turn {p : Nat} (hp : IsPrime p) (x : Int) : MEq p ((1 + x) ^ p) (1 + x ^ p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨c, hc⟩ := bsum_dvd ((q + 1 : Nat) : Int) (fun k => ((layer (q + 1) (k + 1) : Nat) : Int) * x ^ (k + 1)) q
    fun k hk => by
      obtain ⟨m, hm⟩ := yield_prime_divides_binomial_coefficient hp (k := k + 1) (by omega) (by omega) (CircleOp.Cube.absorb q k)
      exact ⟨m * x ^ (k + 1), by rw [hm]; push_cast; grind⟩
  refine ⟨c, ?_⟩
  rw [binomial, cubeSum, bsum, bsum_shift, layer_self, layer_zero_right]
  simp only [Int.natCast_one, Int.pow_zero, Int.one_mul, Int.mul_one]
  omega

/-! ## The candidate move: a prime climb is a power -/

/-- **yield equal composition power and power mod prime** (candidate): climb x p times on dial 1, with p prime, and you land where the plain
    p-th power lands, mod p. The climb's stretch is (1 + x)ᵖ (climb), and the p-cube keeps only its two end corners
    mod p (`frobenius`). SQL reading: a recursive query run p times returns, mod p, what `POWER(x, p)` returns.
    Plain words: Composing a number with itself p times on dial 1, for a prime p, lands on its p-th power once you only keep remainders mod p.
    Formal: for p prime and x : Int, wpow 1 x p ≡ x^p (mod p).
Mathlib: `add_pow_char`, `ZMod.pow_card`. -/
theorem yield_equal_composition_power_and_power_mod_prime {p : Nat} (hp : IsPrime p) (x : Int) : MEq p (wpow 1 x p) (x ^ p) := by
  have h : 1 + 1 * wpow 1 x p = (1 + 1 * x) ^ p := by rw [← slope_view_as_affine_map, yield_affine_map_of_composition_power_equal_iterated_affine_map, stretch_climb]
  obtain ⟨c, hc⟩ := frobenius_by_turn hp x
  exact ⟨c, by simp only [Int.one_mul] at h; omega⟩

/-! ## The golf: Fermat's little theorem -/

/-- **Fermat's little theorem**, in moves: aᵖ ≡ a mod p. Walk up the ones on dial 0; at each step, (1 + a)ᵖ is one
    more than the climb of a (climb), the climb is aᵖ mod p (yield equal composition power and power mod prime), and aᵖ is a by the walk so far. -/
theorem little_fermat {p : Nat} (hp : IsPrime p) : ∀ a : Nat, MEq p ((a : Int) ^ p) a
  | 0 => ⟨0, by rw [Int.natCast_zero, Int.zero_pow (by have := hp.1; omega)]; rfl⟩
  | a + 1 => by
    have h : 1 + 1 * wpow 1 (a : Int) p = (1 + 1 * (a : Int)) ^ p := by rw [← slope_view_as_affine_map, yield_affine_map_of_composition_power_equal_iterated_affine_map, stretch_climb]
    simp only [Int.one_mul] at h
    rw [show ((a + 1 : Nat) : Int) = 1 + a by push_cast; grind, ← h]
    exact MEq.add (MEq.refl _ 1) (MEq.trans (yield_equal_composition_power_and_power_mod_prime hp a) (little_fermat hp a))

/-! ## Examples: p = 5 -/

example : wpow 1 (2 : Int) 5 = 242 := by decide
example : MEq 5 (wpow 1 (2 : Int) 5) (2 ^ 5) := ⟨42, by decide⟩
example : (3 : Nat) ^ 5 % 5 = 3 := by decide

end Moves.ProofGolf.Fermat
