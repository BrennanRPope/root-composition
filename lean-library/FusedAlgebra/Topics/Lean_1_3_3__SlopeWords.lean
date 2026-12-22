/-
  FusedAlgebra.Topics.Lean_1_3_3__SlopeWords: which words the slope proof reaches (tree 1.3.3)
  =============================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/1__dials/1_3_3__q-deformation-dial/README.md, sections 7 and 8.

  **What this is for.** The page finds the slope at q = 1 of Bradley's q-multiple zeta values. Section 7 does it for every
  word that does not start with the entries 2, 1; section 8 moves the remaining words onto those by two known identities,
  duality (Bradley) and Ohno's relation. This file checks the word patterns that make the move land where it should. The
  analysis and the two identities are cited on the page, not proved here.

  **The picture.** A word is a walk of steps x (flat, `false`) and y (up, `true`); an entry s is s − 1 steps flat and one up.
  The dual walks the same path backwards with flat and up swapped, a mirror in the diagonal (`dual_dual`). A word starts
  with 2, 1 when its walk opens x y y. If the last entry is 1 or 2, the walk ends y y or y x y, so its mirror opens x x or
  x y x, never x y y (`dual_good_of_ends`). Raising an entry puts one more flat step before an up step, and that never turns
  a good opening into a bad one (`raise_good`).

  Known: duality and Ohno's relation (Bradley 2005, Ohno 1999). Ours: the slope proof and these patterns. First proved
  here with Mathlib (`SlopeTwoOne.lean` in the page's folder).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SlopeWords

/-- A word in x = `false` (a flat step) and y = `true` (an up step). -/
abbrev Word := List Bool

/-- The word of a list of entries: s becomes s − 1 flat steps and one up. -/
def toWord : List Nat → Word
  | [] => []
  | s :: r => List.replicate (s - 1) false ++ true :: toWord r

/-- **Duality**: read the word backwards with x and y swapped. Shape: a mirror in the diagonal of the walk's box. -/
def dual (w : Word) : Word := (w.map not).reverse

theorem dual_append (u v : Word) : dual (u ++ v) = dual v ++ dual u := by
  unfold dual; rw [List.map_append, List.reverse_append]

/-- The mirror twice is the word itself. -/
theorem dual_dual : ∀ w : Word, dual (dual w) = w
  | [] => rfl
  | a :: w => by
    rw [show a :: w = [a] ++ w from rfl, dual_append, dual_append, dual_dual w]
    cases a <;> rfl

/-- The word starts with the entries 2, 1: its walk opens x y y. -/
abbrev Starts21 (w : Word) : Prop := ∃ t, w = false :: true :: true :: t

/-- The openings section 7 covers: x x (first entry at least 3) or x y x (first entry 2, second at least 2). -/
def Good (w : Word) : Prop := (∃ r, w = false :: false :: r) ∨ (∃ r, w = false :: true :: false :: r)

theorem good_not_starts21 {w : Word} (h : Good w) : ¬ Starts21 w := by
  rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> rintro ⟨t, ht⟩ <;> cases ht

/-- Last entry 1: the word ends y y and its mirror opens x x. -/
theorem dual_ends_one (u : Word) : dual (u ++ [true, true]) = false :: false :: dual u := by
  rw [dual_append]; rfl

/-- Last entry 2 after another entry: the word ends y x y and its mirror opens x y x. -/
theorem dual_ends_two (u : Word) : dual (u ++ [true, false, true]) = false :: true :: false :: dual u := by
  rw [dual_append]; rfl

/-- **A word ending in 1 or 2 has a mirror section 7 covers.** -/
theorem dual_good_of_ends (u : Word) :
    Good (dual (u ++ [true, true])) ∧ Good (dual (u ++ [true, false, true])) :=
  ⟨.inl ⟨dual u, dual_ends_one u⟩, .inr ⟨dual u, dual_ends_two u⟩⟩

/-- Raising one entry by 1, any number of times: put a flat step directly before an up step. Ohno's relation sums over
    the words reached this way. -/
inductive Raise : Word → Word → Prop
  | refl (w : Word) : Raise w w
  | step {w : Word} (u v : Word) : Raise w (u ++ true :: v) → Raise w (u ++ false :: true :: v)

/-- One more flat step keeps a good opening. -/
theorem good_of_raise_once : ∀ (u v : Word), Good (u ++ true :: v) → Good (u ++ false :: true :: v)
  | [], _, h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | [a], v, h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    exact .inl ⟨_, rfl⟩
  | [a, b], v, h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    exact .inl ⟨_, rfl⟩
  | a :: b :: c :: u, v, h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

/-- **Raising entries by any amounts keeps a good opening.** -/
theorem raise_good {w w' : Word} (h : Raise w w') (hw : Good w) : Good w' := by
  induction h with
  | refl => exact hw
  | step u v _ ih => exact good_of_raise_once u v ih

/-- **The right side of Ohno's relation is covered**: if the last entry of p is 2 after another entry, every word in the
    sum for the mirror of p has a good opening, so none starts with 2, 1. -/
theorem ohno_right_side_covered (u : Word) {w : Word} (h : Raise (dual (u ++ [true, false, true])) w) :
    Good w ∧ ¬ Starts21 w :=
  have g := raise_good h (dual_good_of_ends u).2
  ⟨g, good_not_starts21 g⟩

/-- Whole numbers add to 0 exactly when each one is 0. -/
theorem sum_eq_zero_iff : ∀ l : List Nat, l.sum = 0 ↔ ∀ x ∈ l, x = 0
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | a :: l => by
    rw [List.sum_cons, Nat.add_eq_zero_iff, sum_eq_zero_iff l, List.forall_mem_cons]

/-- **The left side of Ohno's relation names the word being solved for**: write the amounts added as c' and k, k for the
    last entry, with total m. The last entry grows by at most m, and by exactly m only when nothing else is raised. So every
    other word in the sum has a smaller last entry, and induction on it closes. -/
theorem ohno_left_side_last (c' : List Nat) (k m : Nat) (h : c'.sum + k = m) :
    k ≤ m ∧ (k = m ↔ ∀ x ∈ c', x = 0) := by
  refine ⟨h ▸ Nat.le_add_left k _, ?_⟩
  rw [← sum_eq_zero_iff, ← h]
  exact ⟨fun e => Nat.add_right_cancel (m := k) (by rw [Nat.zero_add]; exact e.symm), fun e => by rw [e, Nat.zero_add]⟩

/-! ## Examples from section 8 of the page -/

example : dual (toWord [2, 1]) = toWord [3] := rfl
example : dual (toWord [2, 1, 2]) = toWord [2, 3] := rfl
example : dual (toWord [2, 1, 1, 2]) = toWord [2, 4] := rfl
/-- (2, 1, 4) and (2, 1, 1, 3) are mirrors and both start with 2, 1, so duality alone can't reach them. -/
example : dual (toWord [2, 1, 4]) = toWord [2, 1, 1, 3] := rfl

end SlopeWords
