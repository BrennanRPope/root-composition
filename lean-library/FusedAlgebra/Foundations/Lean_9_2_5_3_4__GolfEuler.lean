/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_4__GolfEuler: proof golf, hole five, Euler's theorem (tree 9.2.5.3.4)

  Brennan, Dec 11, 2026, picking the next hole: "Euler's theorem".

  Euler's theorem: if a shares no factor with n, then a^φ(n) ≡ 1 mod n, where φ(n) counts the places on the n-step
  turn that share no factor with n. The repo had φ(30) and φ(210) computed but no proof of the theorem, so this is the
  first proof of it in this repo. The picture: on the n-step turn, multiplying by a moves the coprime places among themselves with no
  two landing together, so it only reshuffles them (a candidate move, yield fills). Multiply all the coprime places
  before and after the shuffle: the products agree, and the after-product has an extra a for each place.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs
import FusedAlgebra.Foundations.Lean_9_2_5_3_10__GolfPigeonhole
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.ProofGolf.Euler

open CircleOp.Cube

/-- The places on the n-step turn that share no factor with n. -/
def units (n : Nat) : List Nat := (List.range n).filter fun x => Nat.gcd x n == 1

/-- Euler's φ(n): how many such places there are. -/
def totient (n : Nat) : Nat := (units n).length

theorem mem_units {n x : Nat} : x ∈ units n ↔ x < n ∧ Nat.gcd x n = 1 := by
  unfold units; rw [List.mem_filter, List.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.eq_of_beq_eq_true h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]; rfl⟩⟩

/-- **yield fills** (candidate): a list with no repeats that lies inside another list with no repeats, and is at least
    as long, is a reshuffle of it. Built on **yield fits** (Brennan, Dec 11: single responsibility): a missing place
    would leave l inside m with one place taken out, and fits says that is too short. On the turn: a walk that never lands twice, staying inside a set of places as
    many as its steps, lands on every place.
    Not an RCL move: the move yield fills was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Finset.eq_of_subset_of_card_le`. -/
theorem perm_of_nodup_subset_of_length_le {l m : List Nat} (hl : l.Nodup) (_hm : m.Nodup) (hsub : l ⊆ m) (hlen : m.length ≤ l.length) :
    l.Perm m :=
  Pigeonhole.perm_of_subset_of_length_le hl hsub hlen

/-- Multiplying by a reshuffles the coprime places. -/
theorem shuffle {a n : Nat} (ha : Nat.Coprime a n) : ((units n).map fun x => a * x % n).Perm (units n) := by
  have hnd : (units n).Nodup := (WholeNumberFacts.nodup_range n).filter _
  refine perm_of_nodup_subset_of_length_le (List.pairwise_map.2 (hnd.imp_of_mem fun hx hy hxy e => hxy ?_)) hnd ?_ (by rw [List.length_map]; exact Nat.le_refl _)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_units.1 hx).1
    refine mem_units.2 ⟨Nat.mod_lt _ hn, ?_⟩
    rw [← Nat.gcd_rec]
    exact WholeNumberFacts.Coprime.mul_right (WholeNumberFacts.Coprime.symm ha) (WholeNumberFacts.Coprime.symm (mem_units.1 hx).2)
  · have key : ∀ x y, x < n → a * x % n = a * y % n → x ≤ y := fun x y hx e => by
      have h := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
      rw [← Nat.mul_sub] at h
      have := Nat.eq_zero_of_dvd_of_lt (WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (WholeNumberFacts.Coprime.symm ha) h) (by constructive_linarith)
      constructive_linarith
    exact Nat.le_antisymm (key _ _ (mem_units.1 hx).1 e) (key _ _ (mem_units.1 hy).1 e.symm)

/-- Multiplying every place by a, then multiplying them all together, puts one a in for each place. -/
theorem prod_shift (a n : Nat) : ∀ l : List Nat, (l.map fun x => a * x % n).prod % n = a ^ l.length * l.prod % n
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Nat.mul_mod, prod_shift a n l, Nat.mod_mod, ← Nat.mul_mod, view_as_power_with_one_factor_split_off]
    congr 1; constructive_ring

theorem coprime_prod {n : Nat} : ∀ l : List Nat, (∀ x ∈ l, Nat.Coprime n x) → Nat.Coprime n l.prod
  | [], _ => WholeNumberFacts.Coprime.symm (Nat.gcd_one_left n)
  | x :: l, h => by
    rw [List.prod_cons]
    exact WholeNumberFacts.Coprime.mul_right (h x List.mem_cons_self) (coprime_prod l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## The golf: Euler's theorem -/

/-- **Euler's theorem**, in moves: if a shares no factor with n, then a^φ(n) ≡ 1 mod n. Multiplying by a reshuffles
    the coprime places (yield fills), so their product P comes back with a^φ(n) in front: a^φ(n)·P ≡ P. P shares no
    factor with n, so it cancels. -/
theorem euler {a n : Nat} (ha : Nat.Coprime a n) : MEq n ((a : Int) ^ totient n) 1 := by
  have h := congrArg (fun t : Nat => (t : Int)) ((prod_shift a n (units n)).symm.trans
    (congrArg (· % n) (shuffle ha).prod_nat))
  show MEq n ((a : Int) ^ (units n).length) 1
  have h' : (a : Int) ^ (units n).length * ((units n).prod : Nat) % n = ((units n).prod : Nat) % n := by
    rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]; exact h
  have h3 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h')
  rw [show (a : Int) ^ (units n).length * ((units n).prod : Nat) - ((units n).prod : Nat)
    = ((units n).prod : Nat) * ((a : Int) ^ (units n).length - 1) by constructive_ring] at h3
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at h3
  exact Int.ofNat_dvd_left.2 (WholeNumberFacts.Coprime.dvd_of_dvd_mul_left
    (coprime_prod (units n) fun x hx => WholeNumberFacts.Coprime.symm (mem_units.1 hx).2) h3)

/-! ## Examples: a = 3, n = 10 -/

/-- The places on the 10-step turn that share no factor with 10 are 1, 3, 7, 9, so φ(10) = 4. Times 3 they go to
    3, 9, 1, 7: the same four, reshuffled. And 3⁴ = 81, which is 1 mod 10. -/
example : units 10 = [1, 3, 7, 9] := by decide
example : (units 10).map (fun x => 3 * x % 10) = [3, 9, 1, 7] := by decide
example : 3 ^ totient 10 % 10 = 1 := by decide

end Moves.ProofGolf.Euler
