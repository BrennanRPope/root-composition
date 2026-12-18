/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_6__Necklaces: proof golf, Fermat by necklaces (tree 9.2.5.3.6)

  Brennan, Dec 11, 2026: "Do the necklaces".

  Fermat's little theorem again, by the loops move. Lay out every string of p beads in a colours: a^p strings.
  Spin a string one bead (the first bead goes to the back). A one-colour string doesn't move; there are a of them.
  Every other string comes back after p spins and never sooner (p is prime, so an earlier return would mean it comes
  back after one spin, so it is one colour). So the other strings fall into loops of p (yield period divides size), and p divides
  a^p − a. This is the classic necklace proof (Petersen 1872; Golomb 1956).

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_5__Loops
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.ProofGolf.Necklaces

open CircleOp.Cube Moves.ProofGolf.Loops

/-- Spin a string one bead: the first bead goes to the back. -/
def spin : List Nat → List Nat
  | [] => []
  | c :: t => t ++ [c]

/-- Every string of p beads in colours 0, …, a − 1. -/
def strings (a : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | p + 1 => (List.range a).flatMap fun c => (strings a p).map (c :: ·)

theorem mem_strings {a : Nat} : ∀ {p} {l : List Nat}, l ∈ strings a p ↔ l.length = p ∧ ∀ x ∈ l, x < a
  | 0, l => by cases l <;> simp [strings]
  | p + 1, [] => by simp [strings]
  | p + 1, c :: t => by simp [strings, mem_strings]; grind

theorem strings_nodup (a : Nat) : ∀ p, (strings a p).Nodup
  | 0 => by simp [strings]
  | p + 1 => List.pairwise_flatMap.2 ⟨fun c _ => List.pairwise_map.2 ((strings_nodup a p).imp fun h e => h (List.cons.inj e).2),
      List.nodup_range.imp fun h x hx y hy e => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact h (List.cons.inj e).1⟩

theorem strings_length (a : Nat) : ∀ p, (strings a p).length = a ^ p
  | 0 => rfl
  | p + 1 => by
    simp only [strings, List.length_flatMap, List.length_map, strings_length a p]
    rw [show (fun _ : Nat => a ^ p) = Function.const Nat (a ^ p) from rfl, List.map_const]
    simp [view_as_power_with_one_factor_split_off, Nat.mul_comm]

theorem spin_perm : ∀ l : List Nat, (spin l).Perm l
  | [] => List.Perm.refl _
  | c :: t => List.perm_append_singleton c t

/-- k spins move the first k beads to the back. -/
theorem walk_spin (l : List Nat) : ∀ k, k ≤ l.length → walk spin k l = l.drop k ++ l.take k
  | 0, _ => by simp [walk]
  | k + 1, hk => by
    rw [walk, walk_spin l k (by constructive_linarith), List.drop_eq_getElem_cons (i := k) (l := l) (by constructive_linarith), List.take_add_one]
    simp only [List.cons_append, spin, List.getElem?_eq_getElem (show k < l.length by constructive_linarith), Option.toList_some,
      List.append_assoc]

/-- A string that comes back after i spins and after j spins comes back after gcd(i, j) spins. -/
theorem walk_gcd {α : Type} {g : α → α} {x : α} (i j : Nat) : walk g i x = x → walk g j x = x →
    walk g (Nat.gcd i j) x = x := by
  induction i, j using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n _ ih => intro hi hj; rw [Nat.gcd_rec]; exact ih (by rw [← walk_mod hi]; exact hj) hi

/-- A string that doesn't move under a spin is one colour. -/
theorem spin_fixed {c : Nat} : ∀ {t : List Nat}, t ++ [c] = c :: t → ∀ x ∈ t, x = c
  | [], _ => by simp
  | d :: t, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact spin_fixed h x hx

/-- **Fermat's little theorem by necklaces**: p divides a^p − a. -/
theorem fermat_by_necklaces {p : Nat} (hp : IsPrime p) (a : Nat) : p ∣ a ^ p - a := by
  have hp2 : 2 ≤ p := hp.1
  have back : ∀ l ∈ strings a p, walk spin p l = l := fun l hl => by
    rw [walk_spin l p (by rw [(mem_strings.1 hl).1]; exact Nat.le_refl p), ← (mem_strings.1 hl).1]; simp
  -- the one-colour strings: a of them
  have hF : ((strings a p).filter fun l => spin l == l).length = a := by
    have hperm : ((strings a p).filter fun l => spin l == l).Perm ((List.range a).map (List.replicate p)) := by
      refine (List.perm_ext_iff_of_nodup ((strings_nodup a p).filter _) (List.pairwise_map.2
        (List.nodup_range.imp fun h e => h ((List.replicate_inj.1 e).2.resolve_left (by constructive_linarith))))).2 fun l => ?_
      simp only [List.mem_filter, List.mem_map, List.mem_range, mem_strings, beq_iff_eq]
      constructor
      · rintro ⟨⟨hl, ha⟩, hs⟩
        obtain ⟨c, t, rfl⟩ : ∃ c t, l = c :: t := by cases l <;> simp_all; constructive_linarith
        exact ⟨c, ha c (by simp), (List.eq_replicate_iff.2 ⟨hl, by
          simpa using spin_fixed (by simpa [spin] using hs)⟩).symm⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨⟨by simp, by simp [hc]⟩, ?_⟩
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by constructive_linarith⟩
        simp [spin, List.replicate_succ, ← List.replicate_succ']
    simp [hperm.length_eq]
  -- every other string is in a loop of exactly p (yield period divides size)
  have hN : p ∣ ((strings a p).filter fun l => !(spin l == l)).length := by
    refine yield_period_divides_size (g := spin) (by constructive_linarith) _ _ (Nat.le_refl _) ((strings_nodup a p).filter _) ?_ ?_ ?_
    · intro l hl
      simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hl ⊢
      refine ⟨mem_strings.2 ⟨(spin_perm l).length_eq.trans (mem_strings.1 hl.1).1,
        fun x hx => (mem_strings.1 hl.1).2 x ((spin_perm l).mem_iff.1 hx)⟩, fun e => hl.2 ?_⟩
      have h1 : ∀ m, walk spin m (spin l) = spin l := fun m => by rw [walk_mod (d := 1) (show walk spin 1 (spin l) = spin l from e), Nat.mod_one]; rfl
      have := back l hl.1
      rw [show p = (p - 1) + 1 by constructive_linarith, walk_add] at this
      exact (show walk spin (p - 1) (walk spin 1 l) = spin l from h1 (p - 1)).symm.trans this
    · exact fun l hl => back l (List.mem_filter.1 hl).1
    · intro l hl k hk hkp e
      have h1 := walk_gcd k p e (back l (List.mem_filter.1 hl).1)
      rw [Nat.gcd_comm, coprime_of_lt hp hk hkp] at h1
      simp_all [walk]
  have hlen := List.length_eq_countP_add_countP (fun l => spin l == l) (l := strings a p)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, strings_length, hF] at hlen
  rw [show (fun l => decide ¬(spin l == l) = true) = (fun l => !(spin l == l)) by funext l; cases h : (spin l == l) <;> simp_all] at hlen
  rw [hlen, Nat.add_sub_cancel_left]; exact hN

/-! ## Examples: 2 colours, 3 beads -/

/-- 8 strings of 3 beads in 2 colours. Two are one colour; the other 6 fall into 2 loops of 3:
    001 → 010 → 100 → 001 and 011 → 110 → 101 → 011. So 3 divides 2³ − 2 = 6. -/
example : (strings 2 3).length = 8 := by decide
example : walk spin 1 [0, 0, 1] = [0, 1, 0] ∧ walk spin 2 [0, 0, 1] = [1, 0, 0] ∧ walk spin 3 [0, 0, 1] = [0, 0, 1] := by
  decide
example : 3 ∣ 2 ^ 3 - 2 := fermat_by_necklaces (p := 3) ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  match d, this with
  | 0, _ => simp at hd
  | 1, _ => simp
  | 2, _ => simp at hd
  | 3, _ => simp⟩ 2

end Moves.ProofGolf.Necklaces
