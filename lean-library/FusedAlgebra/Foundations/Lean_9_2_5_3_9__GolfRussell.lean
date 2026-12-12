/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_9__GolfRussell: proof golf, Russell's paradox in moves (tree 9.2.5.3.9)

  Brennan, Dec 11, 2026, picking the next hole: "Russell next".

  Russell's paradox: there is no set R whose members are exactly the sets that are not members of themselves. The repo
  already proves it for the append-only log (`naive_russell`, page 7.1.5.1.1). This rework writes it as the second
  use of yield diagonal missing row witness, the move from Cantor's diagonal (9.2.5.3.8).

  **The picture.** Lay out membership as a table: row s, column x, entry "is x in s". The diagonal says which sets
  contain themselves. Russell's R asks for its row to be the flipped diagonal. Then R's own column asks R's own entry
  to equal its own flip: the fixed point of the flip, which is 1/2, half a member. No bit is 1/2, so no such row.

  The flip is the operation on dial −2 with 1, as in 9.2.5.3.8 (`view_as_mirror_about_half_moves`). Membership may be any type of sets
  and any membership table; no rule about which sets exist is assumed.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor

namespace Moves.ProofGolf.Russell

open CircleOp Moves.ProofGolf.Cantor

/-- **Russell by the flip**: for any sets α and any membership table (1 = member, 0 = not, or any whole numbers),
    no set's row is the flipped diagonal "not a member of itself". -/
theorem russell_by_flip {α : Type} (mem : α → α → Int) : ¬ ∃ r, ∀ x, mem r x = circK (-2) (mem x x) 1 :=
  fun ⟨r, hr⟩ => yield_diagonal_missing_row_witness mem _ view_as_mirror_about_half_moves r (funext hr)

/-- The same with yes/no membership and `not` as the flip. -/
theorem russell_bool {α : Type} (mem : α → α → Bool) : ¬ ∃ r, ∀ x, mem r x = !(mem x x) :=
  fun ⟨r, hr⟩ => yield_diagonal_missing_row_witness mem (fun b => !b) (by decide) r (funext hr)

/-- The repo's log form (`naive_russell`, page 7.1.5.1.1: a log is `Nat → Nat → Bool`) is the case α = Nat. -/
example (P : Nat → Nat → Bool) : ¬ ∃ r, ∀ i, P r i = !(P i i) := russell_bool P

/-- R's own column: its entry would have to be its own flip, 2·m = 1, half a member. No whole number is. -/
example (m : Int) : m ≠ circK (-2) m 1 := (view_as_mirror_about_half_moves m).symm

end Moves.ProofGolf.Russell
