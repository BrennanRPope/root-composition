/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat: proof golf, hole two, Fermat's little theorem (tree 9.2.5.3.1)
  ================================================================================================================

  Brennan, Dec 11, 2026, on a call, after the first hole: "are there some other proofs that we want to try to
  tackle? ... Proof golf"; then, on the pick: "let's just do Fermat's uh, little theorem and see how it goes."

  Page 7.3.1 proved Fermat's little theorem through the p-cube: (1 + x)ᵖ ≡ 1 + xᵖ mod p (`CircleOp.Cube.frobenius`),
  then a walk up from 0. This file rewrote it in moves, and since Dec 17, 2026 (one proof per fact) `prime_power_congruence`
  here is the library's only statement of it. Since Dec 18, 2026 (Brennan: "do both") it follows from the necklace
  proof of page 9.2.5.3.6 (`fermat_by_necklaces`), so the necklaces are the one proof; the climb proof below in
  words is kept as the story of the move `yield_equal_composition_power_and_power_mod_prime`, which stays, and its
  Lean is in git history.

  **The climb, in words.** Climb x p times on dial 1 (compose x with itself p times). The climb's stretch is (1 + x)ᵖ
  (`slope_of_iterated_affine_map`), and on the p-cube every middle layer is a multiple of p, so mod p only the two end corners are
  left: the climb lands where the plain power xᵖ does. Then walk up the ones on dial 0 (a + 1 is a turned by 1):
  each step is one more climb, and the p-th power passes straight through it. On the helix with p steps a turn,
  with height ln n, the p-th power is a climb with no turning: aᵖ sits straight above a.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs
import FusedAlgebra.Foundations.Lean_9_2_5_3_6__Necklaces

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
  WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (coprime_of_lt hp hk0 hkp) ⟨M, h⟩

-- `frobenius_by_turn` (The cube fact under Fermat, (1 + x)ᵖ ≡ 1 + xᵖ, rewritten with the turn): same statement as `CircleOp.Cube.frobenius`, kept there (one proof per fact, Dec 17, 2026).

/-! ## The candidate move: a prime climb is a power -/

/-- **yield equal composition power and power mod prime** (candidate): climb x p times on dial 1, with p prime, and you land where the plain
    p-th power lands, mod p. The climb's stretch is (1 + x)ᵖ (climb), and the p-cube keeps only its two end corners
    mod p (`frobenius`). SQL reading: a recursive query run p times returns, mod p, what `POWER(x, p)` returns.
    Plain words: Composing a number with itself p times on dial 1, for a prime p, lands on its p-th power once you only keep remainders mod p.
    Formal: for p prime and x : Int, wpow 1 x p ≡ x^p (mod p).
Mathlib: `add_pow_char`, `ZMod.pow_card`. -/
theorem yield_equal_composition_power_and_power_mod_prime {p : Nat} (hp : IsPrime p) (x : Int) : MEq p (wpow 1 x p) (x ^ p) := by
  have h : 1 + 1 * wpow 1 x p = (1 + 1 * x) ^ p := by rw [← slope_view_as_affine_map, yield_affine_map_of_composition_power_equal_iterated_affine_map, slope_of_iterated_affine_map]
  obtain ⟨c, hc⟩ := CircleOp.Cube.frobenius hp x
  exact ⟨c, by simp only [Int.one_mul] at h; constructive_linarith⟩

/-! ## The golf: Fermat's little theorem -/

/-- **Prime power congruence**: aᵖ ≡ a mod p. Also called Fermat's little theorem (the old name was `little_fermat`).
    One proof per fact (decided Dec 18, 2026): it follows
    from the necklace proof, `Moves.ProofGolf.Necklaces.fermat_by_necklaces` (page 9.2.5.3.6): spin the strings of p
    beads in a colours; the a one-colour strings stay put and the rest fall into loops of p, so p divides aᵖ − a. Here
    that whole-number statement is read as a congruence of integers. The climb proof that stood here (walk up the ones
    on dial 0, each step by `yield_equal_composition_power_and_power_mod_prime`) is in the git history; the move itself
    stays above. -/
theorem prime_power_congruence {p : Nat} (hp : IsPrime p) (a : Nat) : MEq p ((a : Int) ^ p) a := by
  obtain ⟨c, hc⟩ := Moves.ProofGolf.Necklaces.fermat_by_necklaces hp a
  have hle : a ≤ a ^ p := Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hp.1)) a
  refine ⟨c, ?_⟩
  rw [← Int.natCast_pow, ← Int.ofNat_sub hle, hc, Int.natCast_mul]

/-! ## Examples: p = 5 -/

example : wpow 1 (2 : Int) 5 = 242 := by decide
example : MEq 5 (wpow 1 (2 : Int) 5) (2 ^ 5) := ⟨42, by decide⟩
example : (3 : Nat) ^ 5 % 5 = 3 := by decide

end Moves.ProofGolf.Fermat
