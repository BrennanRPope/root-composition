/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor: proof golf, Cantor's diagonal in moves (tree 9.2.5.3.8)

  Brennan, Dec 11, 2026, picking the next hole: "Cantor diagonal"; and on the call: "I'm excited about anything
  related to sets ... It feels very fundamental".

  Cantor's theorem: no list of sequences, one for each index, holds every sequence. The repo already proves it in
  three lines (`cantor`, page 0.3.6, for 0/1 sequences). This rework names the one trick as a move and puts the
  operation under it.

  **The move.** `yield_diagonal_missing_row_witness`: given any table f (row a, column x, entry f a x) and any step s that moves
  every value, the diagonal-then-step sequence g x = s (f x x) differs from row a at column a, so no row is g. This is
  Cantor's diagonal, and also the shape of Russell's paradox (page 7.1.5.1.1) and of Lawvere's fixed-point theorem
  (1969), read backwards: a step with no fixed point means no table is complete.

  **The step is the operation.** On dial k = −2 the operation on bits is a ◯[−2] b = a + b − 2ab, exclusive or, so
  a ◯[−2] 1 = 1 − a: the flip. It is the mirror about 1/2, and its only fixed point is 1/2, which is not a whole
  number. So the flip moves every whole number (`view_as_mirror_about_half_moves`), and Cantor follows for whole-number sequences.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Lean_0_1__Base

namespace Moves.ProofGolf.Cantor

open CircleOp

/-- **yield diagonal missing row witness** (candidate): a step that moves every value turns the diagonal into a sequence that
    no row of the table is.
    Witness: hands back an object, for an example or a counterexample; see "What a witness is for" on page 9.2.5.
    Plain words: Change every entry on the diagonal of a table and you get a row that is not in the table; you get that row back.
    Formal: for f : α → α → β and s with s b ≠ b for all b: ∀ a, f a ≠ (fun x => s (f x x)).
Mathlib: `Function.cantor_surjective`. -/
theorem yield_diagonal_missing_row_witness {α β : Type} (f : α → α → β) (s : β → β) (hs : ∀ b, s b ≠ b) :
    ∀ a, f a ≠ fun x => s (f x x) :=
  fun a h => hs (f a a) (congrFun h a).symm

/-- **view as mirror about half** (candidate; was flip): the operation on dial −2 with 1 is the mirror about 1/2, a ◯[−2] 1 = 1 − a. -/
theorem view_as_mirror_about_half (a : Int) : circK (-2) a 1 = 1 - a := by
  unfold circK; constructive_linarith

/-- **view as mirror about half**, second half: the mirror moves every whole number; its only fixed point would be 1/2. -/
theorem view_as_mirror_about_half_moves (a : Int) : circK (-2) a 1 ≠ a := by
  rw [view_as_mirror_about_half]
  intro h
  have h2 : (1 : Int) = a + a := by
    have := congrArg (· + a) h
    rw [Int.sub_add_cancel] at this
    exact this
  have h3 := congrArg (· % 2) h2
  rw [← Int.two_mul, Int.mul_emod_right] at h3
  exact absurd h3 (by decide)

/-- **Cantor by the flip**: no table of whole-number sequences, one row per index, holds every sequence. -/
theorem cantor_by_flip {α : Type} (f : α → α → Int) : ∃ g : α → Int, ∀ a, f a ≠ g :=
  ⟨_, yield_diagonal_missing_row_witness f (fun b => circK (-2) b 1) view_as_mirror_about_half_moves⟩

/-- The same move with `not` gives the repo's 0/1 version (`cantor`, page 0.3.6). -/
example {α : Type} (f : α → α → Bool) : ∃ g : α → Bool, ∀ a, f a ≠ g :=
  ⟨_, yield_diagonal_missing_row_witness f (fun b => !b) (by decide)⟩

/-- No list of sequences by natural numbers holds them all: row n of `fun n x => x * n` misses the flipped diagonal. -/
example : ∀ n : Nat, (fun x : Nat => ((x * n : Nat) : Int)) ≠ fun x => circK (-2) ((x * x : Nat) : Int) 1 :=
  yield_diagonal_missing_row_witness (fun n x => ((x * n : Nat) : Int)) _ view_as_mirror_about_half_moves

end Moves.ProofGolf.Cantor
