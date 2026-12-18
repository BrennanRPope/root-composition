/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_10__GolfPigeonhole: proof golf, the pigeonhole principle in moves
  (tree 9.2.5.3.10)

  Brennan, Dec 11, 2026, picking the next hole: "Pigeonhole".

  The pigeonhole principle: put more pigeons than holes, and two pigeons share a hole. The proof in moves: if no two
  shared, the pigeons' holes would be a list with no repeats sitting inside the list of holes, and such a list is no
  longer than the one it sits in (core Lean's `List.Nodup.length_le_of_subset`; it was the candidate yield fits,
  dropped Dec 12, 2026 as a copy). So there would be no more pigeons than holes.

  On the helix: wind n + 1 different whole numbers onto the helix with n steps per turn (a number's hole is its
  remainder mod n, which column it stands in). Two of them stand in one column, so they differ by whole turns, a
  multiple of n (`two_share_a_column`).

  Core Lean only, no `sorry`.
-/

namespace Moves.ProofGolf.Pigeonhole

/-- A list of holes with the first copy of hole a taken out (core's `List.erase`, rebuilt here so the pigeonhole below
    needs no classical step). -/
def dropHole (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => if b = a then l else b :: dropHole a l

/-- A hole other than a is still there after a is taken out. -/
theorem mem_dropHole_of_ne {a x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≠ a → x ∈ dropHole a l
  | b :: l, hx, hxa => by
    by_cases hb : b = a
    · rw [dropHole, if_pos hb]
      cases hx with
      | head => exact absurd hb hxa
      | tail _ h => exact h
    · rw [dropHole, if_neg hb]
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ h => exact List.mem_cons_of_mem _ (mem_dropHole_of_ne h hxa)

/-- Taking out a hole that is there leaves one hole fewer. -/
theorem length_dropHole {a : Nat} : ∀ {l : List Nat}, a ∈ l → (dropHole a l).length + 1 = l.length
  | b :: l, ha => by
    by_cases hb : b = a
    · rw [dropHole, if_pos hb]; rfl
    · rw [dropHole, if_neg hb]
      cases ha with
      | head => exact absurd rfl hb
      | tail _ h => exact congrArg (· + 1) (length_dropHole h)

/-- The pigeonhole with the holes listed: pigeons all landing in a list of holes shorter than the pigeons' list
    collide. Proved by taking out the first pigeon's hole, step by step, with no classical step. -/
theorem collision_of_holes {α : Type} (f : α → Nat) : ∀ {P : List α} {H : List Nat}, P.Nodup →
    (∀ p ∈ P, f p ∈ H) → H.length < P.length → ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ f p = f q
  | [], _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | a :: P, H, hP, hf, hl => by
    have ha : a ∉ P := (List.nodup_cons.1 hP).1
    match List.decidableBEx (fun b => f a = f b) P with
    | isTrue ⟨b, hb, e⟩ =>
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, fun h => ha (h ▸ hb), e⟩
    | isFalse hno =>
      have hfa : f a ∈ H := hf a List.mem_cons_self
      have hlen := length_dropHole hfa
      obtain ⟨p, hp, q, hq, hpq, e⟩ := collision_of_holes f (H := dropHole (f a) H) (List.nodup_cons.1 hP).2
        (fun p hp => mem_dropHole_of_ne (hf p (List.mem_cons_of_mem _ hp)) fun e => hno ⟨p, hp, e.symm⟩)
        (Nat.lt_of_succ_lt_succ (by rw [Nat.succ_eq_add_one, hlen]; exact hl))
      exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, hpq, e⟩

/-- **yield collision witness pair** (candidate): more pigeons than holes, so two different pigeons land in one hole.
    Witness: hands back an object, for an example or a counterexample; see "What a witness is for" on page 9.2.5.
    Plain words: Put more pigeons than holes and two different pigeons share a hole; you get the pair back.
    Formal: for a duplicate-free list P and f with f p < n for p in P, and n < P.length: ∃ p q ∈ P, p ≠ q ∧ f p = f q.
Mathlib: `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`.
    Standard terms: pigeonhole principle (combinatorics; Mathlib `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`); hash collision (computer science).
    Was: yield shared hole witness pair (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_collision_witness_pair {α : Type} {P : List α} (hP : P.Nodup) {n : Nat} (f : α → Nat)
    (hf : ∀ p ∈ P, f p < n) (hmore : n < P.length) : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ f p = f q := by
  exact collision_of_holes f hP (fun p hp => List.mem_range.2 (hf p hp)) (List.length_range ▸ hmore)

/-- **On the helix**: of n + 1 different whole numbers wound onto the helix with n steps per turn, two stand in one
    column, so they differ by a multiple of n. -/
theorem two_share_a_column {P : List Nat} (hP : P.Nodup) {n : Nat} (hn : 0 < n) (hlen : P.length = n + 1) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p % n = q % n :=
  yield_collision_witness_pair hP (· % n) (fun p _ => Nat.mod_lt p hn) (hlen ▸ Nat.lt_succ_self n)

/-! ## Examples -/

/-- 4 numbers on the 3-helix: 2 and 11 stand in one column (11 − 2 = 9, three turns). -/
example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 :=
  two_share_a_column (by decide) (by decide) rfl

end Moves.ProofGolf.Pigeonhole
