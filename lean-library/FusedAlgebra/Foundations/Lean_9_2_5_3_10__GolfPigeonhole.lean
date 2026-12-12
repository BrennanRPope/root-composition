/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_10__GolfPigeonhole: proof golf, the pigeonhole principle in moves
  (tree 9.2.5.3.10)

  Brennan, Dec 11, 2026, picking the next hole: "Pigeonhole".

  The pigeonhole principle: put more pigeons than holes, and two pigeons share a hole. The proof in moves: if no two
  shared, the pigeons' holes would be a list with no repeats sitting inside the list of holes, and such a list is no
  longer than the one it sits in (yield fits). So there would be no more pigeons than holes.

  On the helix: wind n + 1 different whole numbers onto the helix with n steps per turn (a number's hole is its
  remainder mod n, which column it stands in). Two of them stand in one column, so they differ by whole turns, a
  multiple of n (`two_share_a_column`).

  Core Lean only, no `sorry`.
-/

namespace Moves.ProofGolf.Pigeonhole

/-- **yield fits** (candidate): a list with no repeats that sits inside another list is no longer than it. -/
theorem yield_fits {α : Type} {l m : List α} (hl : l.Nodup) (hsub : l ⊆ m) : l.length ≤ m.length :=
  hl.length_le_of_subset hsub

/-- **yield shared hole witness pair** (candidate): more pigeons than holes, so two different pigeons land in one hole.
Mathlib: `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`. -/
theorem yield_shared_hole_witness_pair {α : Type} [DecidableEq α] {P : List α} (hP : P.Nodup) {n : Nat} (f : α → Nat)
    (hf : ∀ p ∈ P, f p < n) (hmore : n < P.length) : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ f p = f q := by
  refine Classical.byContradiction fun hno => absurd (yield_fits (l := P.map f) (m := List.range n) ?_ ?_) ?_
  · exact List.pairwise_map.2 (hP.imp_of_mem fun hp hq hpq e => hno ⟨_, hp, _, hq, hpq, e⟩)
  · intro h hh; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh; exact List.mem_range.2 (hf p hp)
  · simp; omega

/-- **On the helix**: of n + 1 different whole numbers wound onto the helix with n steps per turn, two stand in one
    column, so they differ by a multiple of n. -/
theorem two_share_a_column {P : List Nat} (hP : P.Nodup) {n : Nat} (hn : 0 < n) (hlen : P.length = n + 1) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p % n = q % n :=
  yield_shared_hole_witness_pair hP (· % n) (fun p _ => Nat.mod_lt p hn) (by omega)

/-! ## Examples -/

/-- 4 numbers on the 3-helix: 2 and 11 stand in one column (11 − 2 = 9, three turns). -/
example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 :=
  two_share_a_column (by decide) (by decide) rfl

end Moves.ProofGolf.Pigeonhole
