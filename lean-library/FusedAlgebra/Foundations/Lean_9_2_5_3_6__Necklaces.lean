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
  | 0, [] => ⟨fun _ => ⟨rfl, fun _ hx => absurd hx List.not_mem_nil⟩, fun _ => List.mem_cons_self⟩
  | 0, c :: t => ⟨fun h => absurd (List.mem_singleton.1 h) (List.cons_ne_nil c t), fun h => absurd h.1 (Nat.succ_ne_zero _)⟩
  | p + 1, [] => ⟨fun h => match List.mem_flatMap.1 h with
      | ⟨_, _, hm⟩ => match List.mem_map.1 hm with | ⟨_, _, e⟩ => absurd e (List.cons_ne_nil _ _),
      fun h => absurd h.1.symm (Nat.succ_ne_zero p)⟩
  | p + 1, c :: t => ⟨fun h => match List.mem_flatMap.1 h with
      | ⟨d, hd, hm⟩ => match List.mem_map.1 hm with
        | ⟨u, hu, e⟩ => by
          obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact ⟨congrArg Nat.succ (mem_strings.1 hu).1,
            List.forall_mem_cons.2 ⟨List.mem_range.1 hd, (mem_strings.1 hu).2⟩⟩,
      fun ⟨hl, ha⟩ => List.mem_flatMap.2 ⟨c, List.mem_range.2 (ha c List.mem_cons_self),
        List.mem_map.2 ⟨t, mem_strings.2 ⟨Nat.succ.inj hl, fun x hx => ha x (List.mem_cons_of_mem c hx)⟩, rfl⟩⟩⟩

theorem strings_nodup (a : Nat) : ∀ p, (strings a p).Nodup
  | 0 => List.nodup_cons.2 ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | p + 1 => List.pairwise_flatMap.2 ⟨fun c _ => List.pairwise_map.2 ((strings_nodup a p).imp fun h e => h (List.cons.inj e).2),
      (WholeNumberFacts.nodup_range a).imp fun h x hx y hy e => by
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

/-- Taking one more bead adds the next bead at the end. -/
theorem take_succ_eq_take_append : ∀ (l : List Nat) (k : Nat) (h : k < l.length), l.take (k + 1) = l.take k ++ [l[k]]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | c :: t, k + 1, h => congrArg (c :: ·) (take_succ_eq_take_append t k (Nat.lt_of_succ_lt_succ h))

/-- k spins move the first k beads to the back. -/
theorem walk_spin (l : List Nat) : ∀ k, k ≤ l.length → walk spin k l = l.drop k ++ l.take k
  | 0, _ => (List.append_nil l).symm
  | k + 1, hk => by
    rw [walk, walk_spin l k (Nat.le_of_succ_le hk), List.drop_eq_getElem_cons (i := k) (l := l) hk,
      take_succ_eq_take_append l k hk, List.cons_append, spin, List.append_assoc]

/-- A string that comes back after i spins and after j spins comes back after gcd(i, j) spins (Euclid's steps,
    each one shorter than the last). -/
theorem walk_gcd_of_lt {α : Type} {g : α → α} {x : α} : ∀ (n i j : Nat), i < n → walk g i x = x → walk g j x = x →
    walk g (Nat.gcd i j) x = x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => fun _ hj => by rw [Nat.gcd_zero_left]; exact hj
  | n + 1, i + 1, j, h => fun hi hj => by
    rw [Nat.gcd_rec]
    exact walk_gcd_of_lt n (j % (i + 1)) (i + 1)
      (Nat.lt_of_lt_of_le (Nat.mod_lt j (Nat.zero_lt_succ i)) (Nat.le_of_lt_succ h))
      (by rw [← walk_mod hi]; exact hj) hi

/-- A string that comes back after i spins and after j spins comes back after gcd(i, j) spins. -/
theorem walk_gcd {α : Type} {g : α → α} {x : α} (i j : Nat) : walk g i x = x → walk g j x = x →
    walk g (Nat.gcd i j) x = x :=
  walk_gcd_of_lt (i + 1) i j (Nat.lt_succ_self i)

/-- A string that doesn't move under a spin is one colour. -/
theorem spin_fixed {c : Nat} : ∀ {t : List Nat}, t ++ [c] = c :: t → ∀ x ∈ t, x = c
  | [], _ => by simp
  | d :: t, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact spin_fixed h x hx

/-- A test that holds on no member counts none. -/
theorem countP_eq_zero_of_forall_false {α : Type} {P : α → Bool} : ∀ {L : List α}, (∀ y ∈ L, P y = false) → L.countP P = 0
  | [], _ => rfl
  | y :: L, h => by
    rw [List.countP_cons, countP_eq_zero_of_forall_false fun z hz => h z (List.mem_cons_of_mem y hz),
      h y List.mem_cons_self]; rfl

/-- In a list without repeats, a test that holds on exactly one member counts one. -/
theorem countP_eq_one_of_nodup {α : Type} {P : α → Bool} {x : α} :
    ∀ {L : List α}, L.Nodup → x ∈ L → (∀ y ∈ L, P y = true ↔ y = x) → L.countP P = 1
  | [], _, hx, _ => absurd hx List.not_mem_nil
  | y :: L, hnd, hx, hP => by
    rw [List.countP_cons]
    cases hb : P y with
    | true =>
      have hyx := (hP y List.mem_cons_self).1 hb
      rw [countP_eq_zero_of_forall_false fun z hz => ?_]; rfl
      cases hz' : P z with
      | false => rfl
      | true => exact absurd (hyx ▸ (hP z (List.mem_cons_of_mem y hz)).1 hz' ▸ hz) (List.nodup_cons.1 hnd).1
    | false =>
      have hxL : x ∈ L := match List.mem_cons.1 hx with
        | .inl e => absurd ((hP y List.mem_cons_self).2 e.symm) (hb ▸ Bool.false_ne_true)
        | .inr h => h
      rw [countP_eq_one_of_nodup (List.nodup_cons.1 hnd).2 hxL fun z hz => hP z (List.mem_cons_of_mem y hz)]; rfl

/-- The strings that start with colour c and don't move under a spin: just the one-colour string. -/
theorem count_fixed_with_first {a q c : Nat} (hc : c < a) :
    ((strings a q).map (c :: ·)).countP (fun l => decide (spin l = l)) = 1 := by
  rw [List.countP_map]
  refine countP_eq_one_of_nodup (x := List.replicate q c) (strings_nodup a q)
    (mem_strings.2 ⟨List.length_replicate, fun x hx => (List.mem_replicate.1 hx).2 ▸ hc⟩) fun t ht => ?_
  show decide (t ++ [c] = c :: t) = true ↔ t = List.replicate q c
  rw [decide_eq_true_iff]
  exact ⟨fun h => List.eq_replicate_iff.2 ⟨(mem_strings.1 ht).1, spin_fixed h⟩,
    fun h => h ▸ (List.replicate_succ' (n := q) (a := c)).symm.trans List.replicate_succ⟩

/-- The one-colour strings, counted colour by colour over any list of colours below a. -/
theorem count_fixed_flatMap {a q : Nat} : ∀ {L : List Nat}, (∀ c ∈ L, c < a) →
    (L.flatMap fun c => (strings a q).map (c :: ·)).countP (fun l => decide (spin l = l)) = L.length
  | [], _ => rfl
  | c :: L, h => by
    rw [List.flatMap_cons, List.countP_append, count_fixed_with_first (h c List.mem_cons_self),
      count_fixed_flatMap fun d hd => h d (List.mem_cons_of_mem c hd), List.length_cons, Nat.add_comm]

/-- **Fermat's little theorem by necklaces**: p divides a^p − a. -/
theorem fermat_by_necklaces {p : Nat} (hp : IsPrime p) (a : Nat) : p ∣ a ^ p - a := by
  have hp2 : 2 ≤ p := hp.1
  have back : ∀ l ∈ strings a p, walk spin p l = l := fun l hl => by
    rw [walk_spin l p (by rw [(mem_strings.1 hl).1]; exact Nat.le_refl p), ← (mem_strings.1 hl).1,
      List.drop_length, List.take_length]; rfl
  -- the one-colour strings: a of them
  have hF : (strings a p).countP (fun l => decide (spin l = l)) = a := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by constructive_linarith⟩
    exact (count_fixed_flatMap fun c hc => List.mem_range.1 hc).trans (List.length_range)
  -- every other string is in a loop of exactly p (yield period divides size)
  have hN : p ∣ ((strings a p).filter fun l => !(decide (spin l = l))).length := by
    refine yield_period_divides_size (g := spin) (by constructive_linarith) _ _ (Nat.le_refl _) ((strings_nodup a p).filter _) ?_ ?_ ?_
    · intro l hl
      have hl1 := (List.mem_filter.1 hl).1
      refine List.mem_filter.2 ⟨mem_strings.2 ⟨(spin_perm l).length_eq.trans (mem_strings.1 hl1).1,
        fun x hx => (mem_strings.1 hl1).2 x ((spin_perm l).mem_iff.1 hx)⟩, ?_⟩
      cases hb : decide (spin (spin l) = spin l) with
      | false => rfl
      | true =>
        have e : walk spin 1 (spin l) = spin l := decide_eq_true_iff.1 hb
        have h1 : ∀ m, walk spin m (spin l) = spin l := fun m => by rw [walk_mod (d := 1) e, Nat.mod_one]; rfl
        have := back l hl1
        rw [show p = (p - 1) + 1 by constructive_linarith, walk_add] at this
        have hs : spin l = l := (show walk spin (p - 1) (walk spin 1 l) = spin l from h1 (p - 1)).symm.trans this
        have h2 := (List.mem_filter.1 hl).2
        rw [show (decide (spin l = l)) = true from decide_eq_true_iff.2 hs] at h2
        exact absurd h2 Bool.false_ne_true
    · exact fun l hl => back l (List.mem_filter.1 hl).1
    · intro l hl k hk hkp e
      have h1 := walk_gcd p k (back l (List.mem_filter.1 hl).1) e
      rw [coprime_of_lt hp hk hkp] at h1
      have h2 := (List.mem_filter.1 hl).2
      rw [show (decide (spin l = l)) = true from decide_eq_true_iff.2 h1] at h2
      exact absurd h2 Bool.false_ne_true
  have hlen := List.length_eq_countP_add_countP (fun l => decide (spin l = l)) (l := strings a p)
  rw [strings_length, hF, List.countP_congr (q := fun l => !(decide (spin l = l))) fun l _ => by
    cases (decide (spin l = l)) <;> exact Iff.rfl, List.countP_eq_length_filter] at hlen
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
