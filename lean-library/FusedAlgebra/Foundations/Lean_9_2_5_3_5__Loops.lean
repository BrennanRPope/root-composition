/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_5__Loops: the loops move (tree 9.2.5.3.5)

  Brennan, Dec 11, 2026, after hole five (Euler's theorem): "Build loops as a move".

  A step g that sends a set of places into itself, comes back after d steps, and never comes back sooner, cuts the
  set into loops of exactly d places. So d divides the number of places (`yield_period_divides_size`). This is the general form of
  the "groups" idea: a turn with no early return splits a set into equal loops (Lagrange's argument for one step).
  Used here on Euler's theorem: times a on the n-turn cuts the coprime places into loops of the same length d, the
  first d with a^d ≡ 1, so d divides φ(n), and a^φ(n) = (a^d)^(φ(n)/d) ≡ 1.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_4__GolfEuler
import FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.ProofGolf.Loops

open CircleOp.Cube Moves.ProofGolf Moves.ProofGolf.Euler

/-- Walk k steps of g from x. -/
def walk {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => g (walk g k x)

theorem walk_add {α : Type} (g : α → α) (i j : Nat) (x : α) : walk g (i + j) x = walk g i (walk g j x) := by
  induction i with
  | zero => simp [walk]
  | succ i ih => rw [Nat.add_right_comm, walk, ih, walk]

theorem walk_mod {α : Type} {g : α → α} {d : Nat} {x : α} (hx : walk g d x = x) (m : Nat) : walk g m x = walk g (m % d) x := by
  have hq : ∀ q, walk g (d * q) x = x := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Nat.add_comm, walk_add, ih, hx]
  conv => lhs; rw [← Nat.mod_add_div m d, walk_add, hq]

/-- **yield period divides size** (candidate): if g keeps a set S, every place comes back after d steps, and none comes back sooner,
    then S is cut into loops of d places, so d divides the size of S.
    Plain words: If a step shuffles a set and every element first returns after exactly d steps, the set splits into loops of d, so d divides its size.
    Formal: for a duplicate-free list S kept by g, with walk g d x = x and walk g k x ≠ x for 0 < k < d, for every x in S: d ∣ S.length.
Mathlib: `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`, `Function.minimalPeriod`. -/
theorem yield_period_divides_size {α : Type} [DecidableEq α] {g : α → α} {d : Nat} (hd : 0 < d) : ∀ N (S : List α), S.length ≤ N → S.Nodup →
    (∀ x ∈ S, g x ∈ S) → (∀ x ∈ S, walk g d x = x) → (∀ x ∈ S, ∀ k, 0 < k → k < d → walk g k x ≠ x) →
    d ∣ S.length
  | _, [], _, _, _, _, _ => Nat.dvd_zero d
  | 0, _ :: _, h, _, _, _, _ => by simp at h
  | N + 1, x :: T, hN, hnd, hin, hper, hfree => by
    have hx : x ∈ x :: T := List.mem_cons_self
    have inS : ∀ k, walk g k x ∈ x :: T := fun k => by
      induction k with
      | zero => exact hx
      | succ k ih => exact hin _ ih
    let L := (List.range d).map fun k => walk g k x
    have hmemL : ∀ m, walk g m x ∈ L := fun m => by
      rw [walk_mod (hper x hx)]; exact List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ hd), rfl⟩
    have sep : ∀ i j, i < j → j < d → walk g i x ≠ walk g j x := fun i j hij hj e => by
      apply hfree x hx (d - j + i) (by constructive_linarith) (by constructive_linarith)
      rw [walk_add, e, ← walk_add, show d - j + j = d by constructive_linarith, hper x hx]
    have hLnd : L.Nodup := List.pairwise_map.2 <| (WholeNumberFacts.nodup_range d).imp_of_mem fun {i j} hi hj hij e =>
      (Nat.lt_or_gt_of_ne hij).elim (sep i j · (List.mem_range.1 hj) e) (sep j i · (List.mem_range.1 hi) e.symm)
    let S' := (x :: T).filter fun y => !L.contains y
    have back : ∀ y ∈ x :: T, g y ∈ L → y ∈ L := fun y hy hg => by
      obtain ⟨k, -, hk⟩ := List.mem_map.1 hg
      have e : walk g (d - 1 + 1) y = walk g (d - 1) (g y) := by rw [walk_add]; rfl
      rw [show d - 1 + 1 = d by constructive_linarith, hper y hy, ← hk, ← walk_add] at e
      exact e ▸ hmemL _
    have hperm : (x :: T).Perm (L ++ S') := by
      refine Pigeonhole.perm_of_nodup_of_mem_iff hnd (List.nodup_append.2 ⟨hLnd, hnd.filter _, ?_⟩) fun y => ?_
      · intro a ha b hb e; subst e
        have hc := (List.mem_filter.1 hb).2
        rw [List.contains_iff_mem.2 ha] at hc; exact absurd hc (by decide)
      · constructor
        · intro hy; by_cases h : y ∈ L
          · exact List.mem_append.2 (Or.inl h)
          · refine List.mem_append.2 (Or.inr (List.mem_filter.2 ⟨hy, ?_⟩))
            cases hc : L.contains y with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.1 hc) h
        · intro hy; rcases List.mem_append.1 hy with h | h
          · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact inS k
          · exact (List.mem_filter.1 h).1
    have hlen := hperm.length_eq
    have hLlen : L.length = d := by simp [L]
    have hxL : x ∈ L := List.mem_map.2 ⟨0, List.mem_range.2 hd, rfl⟩
    have hS' : d ∣ S'.length := yield_period_divides_size hd N S' (by
        have := List.length_filter_le (fun y => !L.contains y) T
        simp only [List.length_append, hLlen, List.length_cons] at hlen hN; simp [S', hxL] at this ⊢; constructive_linarith)
      (hnd.filter _)
      (fun y hy => by
        have ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        have hyL : y ∉ L := by simpa using hy2
        exact List.mem_filter.2 ⟨hin y hy1, by simpa using fun h => hyL (back y hy1 h)⟩)
      (fun y hy => hper y (List.mem_filter.1 hy).1)
      (fun y hy => hfree y (List.mem_filter.1 hy).1)
    rw [hlen, List.length_append, hLlen]
    exact Nat.dvd_add (Nat.dvd_refl d) hS'

/-! ## Euler's theorem by loops -/

/-- Cancel a factor that shares nothing with n. -/
theorem cancel {c n u v : Nat} (hc : Nat.Coprime c n) (e : c * u % n = c * v % n) : u % n = v % n := by
  have h : (c : Int) * u % n = (c : Int) * v % n := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod, e]
  have h3 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
  rw [show (c : Int) * u - c * v = c * (u - v) by constructive_ring, Int.ofNat_dvd_left, Int.natAbs_mul,
    Int.natAbs_natCast] at h3
  have h4 := Int.ofNat_dvd_left.2 (WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (WholeNumberFacts.Coprime.symm hc) h3)
  have h5 := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h4)
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h5
  exact Int.natCast_inj.1 h5

/-- Walking k steps of "times a" from a place x on the n-turn lands on a^k·x. -/
theorem walk_times {a n x : Nat} (hx : x < n) : ∀ k, walk (fun y => a * y % n) k x = a ^ k * x % n
  | 0 => by simp [walk, Nat.mod_eq_of_lt hx]
  | k + 1 => by rw [walk, walk_times hx k, Nat.mul_mod_mod, view_as_power_with_one_factor_split_off]; congr 1; constructive_ring

/-- **Euler's theorem by loops**: times a cuts the coprime places into loops, all of the same length d, the first d
    with a^d ≡ 1. So d divides φ(n), and a^φ(n) = (a^d)^(φ(n)/d) ≡ 1. -/
theorem euler_by_loops {a n : Nat} (hn : 0 < n) (ha : Nat.Coprime a n) : a ^ totient n % n = 1 % n := by
  -- some power comes back to 1: n+1 powers on n places, so two meet (pigeonhole), and the earlier one cancels
  have meet : ∃ j, ∃ i < j, a ^ i % n = a ^ j % n := by
    obtain ⟨p, -, q, -, hpq, e⟩ := Moves.ProofGolf.Pigeonhole.collision_of_holes (fun k => a ^ k % n)
      (P := List.range (n + 1)) (H := List.range n) (WholeNumberFacts.nodup_range _) (fun k _ => List.mem_range.2 (Nat.mod_lt _ hn))
      (by rw [List.length_range, List.length_range]; exact Nat.lt_succ_self n)
    exact (Nat.lt_or_gt_of_ne hpq).elim (fun h => ⟨q, p, h, e⟩) (fun h => ⟨p, q, h, e.symm⟩)
  obtain ⟨j, i, hij, e⟩ := meet
  obtain ⟨d, ⟨hd, hdn⟩, hmin⟩ := yield_minimum_witness (P := fun d => 0 < d ∧ a ^ d % n = 1 % n)
    ⟨j - i, by constructive_linarith, cancel (WholeNumberFacts.Coprime.pow_left i ha) (by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hij), Nat.mul_one, e])⟩
  -- every coprime place loops back after d steps, and none sooner
  have hdvd : d ∣ totient n := yield_period_divides_size hd _ (units n) (Nat.le_refl _) ((WholeNumberFacts.nodup_range n).filter _)
    (fun x hx => (shuffle ha).subset (List.mem_map.2 ⟨x, hx, rfl⟩))
    (fun x hx => by rw [walk_times (mem_units.1 hx).1, Nat.mul_mod, hdn, ← Nat.mul_mod, Nat.one_mul,
      Nat.mod_eq_of_lt (mem_units.1 hx).1])
    (fun x hx k hk hkd e => hmin k hkd ⟨hk, cancel (mem_units.1 hx).2 (by
      rw [Nat.mul_comm, ← walk_times (mem_units.1 hx).1, e, Nat.mul_one, Nat.mod_eq_of_lt (mem_units.1 hx).1])⟩)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.pow_mul, Nat.pow_mod, hdn, ← Nat.pow_mod, Nat.one_pow]

/-! ## Examples: times 3 on the 10-turn, and the loops move on a small set -/

/-- Times 3 on {1, 3, 7, 9} is one loop of 4: 1 → 3 → 9 → 7 → 1. So the loop length 4 divides φ(10) = 4. -/
example : walk (fun y => 3 * y % 10) 4 1 = 1 ∧ walk (fun y => 3 * y % 10) 2 1 = 9 := by decide
/-- Times 9 on {1, 3, 7, 9} is two loops of 2: 1 ↔ 9 and 3 ↔ 7. -/
example : (([1, 3, 7, 9] : List Nat).map fun x => walk (fun y => 9 * y % 10) 2 x) = [1, 3, 7, 9] := by decide
example : euler_by_loops (a := 3) (n := 10) (by decide) (by decide) = euler_by_loops (by decide) (by decide) := rfl

end Moves.ProofGolf.Loops
