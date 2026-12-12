/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_11__GolfHalting: proof golf, the halting problem in moves (tree 9.2.5.3.11)

  Brennan, Dec 11, 2026, picking the next hole: "Halting problem".

  The halting problem: no program can tell, for every program p and input q, whether p halts on q. The proof in
  moves is the diagonal again, now on programs. Lay out a table: row p, column q, entry "does p halt on q". Suppose a
  checker h fills it in correctly. Build the contrary program d: on input q, it asks h whether q halts on q, and does
  the opposite (loops forever if yes, halts if no). Then d's row is the flipped diagonal, and yield diagonal missing row witness says
  no row is.

  **What is modelled.** Programs are any type `Prog` with a run relation `Halts p q`. The one thing assumed of the
  programming system is that the contrary program can be built from any checker (`ContraryExists`): any real language
  can, since d is "run h on (q, q); if yes, loop forever; else stop". Turing machines themselves are not built here.
  This is the standard abstract form (Kleene; Lawvere 1969).

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor

namespace Moves.ProofGolf.Halting

open Moves.ProofGolf.Cantor

/-- A checker h decides halting when it answers yes exactly when p halts on q. -/
def Decides {Prog : Type} (Halts : Prog → Prog → Prop) (h : Prog → Prog → Bool) : Prop :=
  ∀ p q, h p q = true ↔ Halts p q

/-- The programming system can build, from any checker h, the contrary program: on input q it halts exactly when
    h says q does not halt on itself. -/
def ContraryExists {Prog : Type} (Halts : Prog → Prog → Prop) : Prop :=
  ∀ h : Prog → Prog → Bool, ∃ d, ∀ q, Halts d q ↔ h q q = false

/-- **The halting problem in moves**: if the contrary program can always be built, no checker decides halting. -/
theorem halting_by_diagonal {Prog : Type} {Halts : Prog → Prog → Prop} (hc : ContraryExists Halts)
    (h : Prog → Prog → Bool) : ¬ Decides Halts h := fun hd => by
  obtain ⟨d, hd'⟩ := hc h
  exact yield_diagonal_missing_row_witness h (fun b => !b) (by decide) d (funext fun q => by
    simpa using (hd d q).trans (hd' q))

/-! ## Example -/

/-- The theorem's shape on a toy table, "p halts on q" when p·q is odd: the flipped diagonal is no row. -/
example : ∀ p : Nat, (fun q : Nat => p * q % 2 == 1) ≠ fun q => !(q * q % 2 == 1) :=
  yield_diagonal_missing_row_witness (fun p q => p * q % 2 == 1) _ (by decide)

end Moves.ProofGolf.Halting
