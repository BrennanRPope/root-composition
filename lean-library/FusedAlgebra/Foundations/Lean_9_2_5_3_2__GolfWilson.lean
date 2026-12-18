/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_2__GolfWilson: proof golf, hole three, Wilson's theorem (tree 9.2.5.3.2)

  Brennan, Dec 11, 2026, on a call: "Yeah, let's do Wilson first."

  The repo already proves Wilson's theorem (`CircleOp.Cube.wilson`, page 7.3.1) by counting orderings on the
  (p−1)-cube. That proof stays as it is. This file writes it in moves and gives the turn move (yield prime divides binomial coefficient,
  hole two) its second use: the alternating layers of the (p−1)-cube come from the p-cube's middle layers being in
  groups of p.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Topics.Topology.Lean_7_3_1__KummerWilson
import FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat

namespace Moves.ProofGolf.Wilson

open CircleOp CircleOp.Cube Moves.ProofGolf.Fermat

/-! ## The layers of the (p−1)-cube alternate, by the turn -/

/-- Mod p, the layers of the (p−1)-cube read 1, −1, 1, −1, ...: the p-cube's layer k + 1 is the sum of two
    neighbouring layers of the (p−1)-cube, and the turn puts it in groups of p, so each layer is minus the one
    before. Second use of `yield_prime_divides_binomial_coefficient`. -/
theorem alt_layer_by_turn {q : Nat} (hp : IsPrime (q + 1)) :
    ∀ k, k ≤ q → MEq (q + 1) ((-1 : Int) ^ k * (layer q k : Int)) 1
  | 0, _ => ⟨0, by rw [Int.pow_zero, layer_zero_right, Int.natCast_one, Int.mul_zero]; decide⟩
  | k + 1, hk => by
    obtain ⟨c, hc⟩ := yield_prime_divides_binomial_coefficient hp (k := k + 1) (by constructive_linarith) (by constructive_linarith) (CircleOp.Cube.absorb q k)
    obtain ⟨d, hd⟩ := alt_layer_by_turn hp k (by constructive_linarith)
    have e : (layer q (k + 1) : Int) = ((q + 1 : Nat) : Int) * c - layer q k := by
      have := congrArg (fun t : Nat => (t : Int)) hc
      rw [layer_succ_succ, Int.natCast_add, Int.natCast_mul] at this
      rw [← this]; constructive_ring
    exact ⟨(-1 : Int) ^ (k + 1) * c + d, by rw [e, Int.pow_succ, Int.mul_add, ← hd]; constructive_ring⟩

/-! ## The golf: Wilson's theorem -/

/-- **Wilson's theorem**, in moves: (p − 1)! ≡ −1 mod p. Take the (p−1)-th difference of x^(p−1) at x = p − 1
    (`S_pow`): it is (p−1)!, and it is a signed sum over the (p−1)-cube's layers. Mod p each layer's sign and count
    give 1 (the turn, above), each power gives 1 (Fermat, hole two), and the last corner gives 0. So (p−1)! is p − 1
    ones: −1. -/
theorem wilson_in_moves {q : Nat} (hp : IsPrime (q + 1)) : MEq (q + 1) (fact q) (-1) := by
  have hq : q ≠ 0 := by have := hp.1; constructive_linarith
  have hS := S_pow q q (Nat.le_refl q) (q : Int)
  rw [ite_eq_left rfl] at hS
  rw [← hS, S, bsum, Int.sub_self, Int.zero_pow hq, Int.mul_zero, Int.add_zero]
  refine MEq.trans (bsum_meq _ (fun _ => 1) q fun k hk => ?_) ⟨1, by rw [bsum_one, Int.natCast_add, Int.natCast_one]; constructive_ring⟩
  have h := MEq.mul (alt_layer_by_turn hp k (by constructive_linarith))
    (fermat_unit hp (q - k) fun hd => by have := Nat.le_of_dvd (by constructive_linarith) hd; constructive_linarith)
  rw [Nat.add_sub_cancel, Int.ofNat_sub (by constructive_linarith)] at h
  rw [Int.one_mul] at h
  exact h

/-! ## Examples -/

example : fact 4 = 24 := rfl
example : (24 + 1) % 5 = 0 := rfl
example : fact 6 = 720 := rfl
example : (720 + 1) % 7 = 0 := rfl

end Moves.ProofGolf.Wilson

/-! ## The cube page's Wilson, from the proof in moves

Before Dec 18, 2026 the cube page (7.3.1) proved Wilson's theorem a second way, with its own alternating layers. Under
Brennan's one-proof-per-fact rule (Dec 14, 2026: "I don't want to have two different ways to prove the same thing") the
cube page's `alt_layer`, `wilson` and `wilson_iff` keep their names and statements and follow from the proof above; the
old proofs are in the git history. -/

namespace CircleOp.Cube

open Moves.ProofGolf.Wilson

/-- Along the (p−1)-cube, the layer counts alternate ±1 mod p (`alt_layer_by_turn`). -/
theorem alt_layer {p : Nat} (hp : IsPrime p) : ∀ k, k ≤ p - 1 →
    MEq p ((-1 : Int) ^ k * (layer (p - 1) k : Int)) 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  rw [Nat.add_sub_cancel]
  exact alt_layer_by_turn hp

/-- **Wilson's theorem (Lagrange 1771).** (p − 1)! ≡ −1 (mod p) for every prime p (`wilson_in_moves`). -/
theorem wilson {p : Nat} (hp : IsPrime p) : MEq p (fact (p - 1)) (-1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  rw [Nat.add_sub_cancel]
  exact wilson_in_moves hp

/-- **Wilson's test.** For n ≥ 2, (n − 1)! ≡ −1 (mod n) exactly when n is prime. -/
theorem wilson_iff (n : Nat) (hn : 2 ≤ n) : MEq n (fact (n - 1)) (-1) ↔ IsPrime n := by
  constructor
  · intro h
    refine ⟨hn, fun d hd => ?_⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [Nat.zero_dvd] at hd; subst hd; exact absurd hn (by decide)
    have hdn := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hn) hd
    rcases Nat.lt_or_ge d n with hlt | hge
    · have h1 : d ∣ fact (n - 1) := dvd_fact (n - 1) d h0 (Nat.le_sub_one_of_lt hlt)
      have h2 : n ∣ fact (n - 1) + 1 := by
        unfold MEq at h
        have : ((fact (n - 1) : Int) - -1) = ((fact (n - 1) + 1 : Nat) : Int) := by
          rw [Int.natCast_add, Int.natCast_one]; constructive_ring
        rw [this] at h
        exact Int.ofNat_dvd.mp h
      have h3 := (Nat.dvd_add_right h1).mp (Nat.dvd_trans hd h2)
      left; exact Nat.dvd_one.mp h3
    · right; exact Nat.le_antisymm hdn hge
  · intro hp; exact wilson hp

end CircleOp.Cube
