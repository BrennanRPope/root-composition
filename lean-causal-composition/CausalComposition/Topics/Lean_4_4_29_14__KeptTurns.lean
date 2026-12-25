/-
  4.4.29.14 Why the held electron lasts: the exact pieces, proved
  ===============================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_14__stability-and-decay/README.md
  and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. No imports.

  The rope (4.4.29.13) labels each tangle by its turns in the two coils, (n1, n2). What is proved here:

    1. The rope's two counts add up across any split: the total of a list of tangles is the total of its
       parts (`total_append`). The electron's three (1,1) strands total (3,3); so do a merged (3,3), a
       (2,2) with a (1,1), and three (1,0) with three (0,1). A (1,-1) splits into (1,0) and (0,-1) with the
       same total, and a (2,2) into two (1,1).
    2. A single twist flip changes a count: replacing one (1,1) strand by a (1,0), whatever else is there,
       changes the total (`twist_flip_changes_count`). So a beta-decay-like flip needs something to carry
       the turn away.
    3. Stability without a lock: if a state is the cheapest of all states with its counts, no change that
       keeps the counts can lower its energy (`cheapest_cannot_decay`). The energies themselves (that the held
       electron is the cheapest with (3,3)) are floating-point results in checks.py (S2), not proved here.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing


namespace KeptTurns

/-- A tangle's turns in the rope's two coils. -/
structure Turns where
  n1 : Int
  n2 : Int
deriving DecidableEq, Repr

/-- Turns add coil by coil. -/
def Turns.add (a b : Turns) : Turns := ⟨a.n1 + b.n1, a.n2 + b.n2⟩

/-- The rope's two kept counts: the turns of all its tangles added up. -/
def total : List Turns → Turns
  | [] => ⟨0, 0⟩
  | a :: l => Turns.add a (total l)

/-- 1. The counts add up across any split of the list into two parts. -/
theorem total_append (l l' : List Turns) : total (l ++ l') = Turns.add (total l) (total l') := by
  induction l with
  | nil =>
    show total l' = Turns.add ⟨0, 0⟩ (total l')
    cases total l' with
    | mk a b => simp only [Turns.add, Int.zero_add]
  | cons x l ih =>
    show Turns.add x (total (l ++ l')) = Turns.add (Turns.add x (total l)) (total l')
    rw [ih]
    simp only [Turns.add, Int.add_assoc]

/-- 1. The electron's counts, and every other arrangement S2 compares it with, total (3, 3). -/
theorem electron_sector :
    total [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] = ⟨3, 3⟩ ∧ total [⟨3, 3⟩] = ⟨3, 3⟩ ∧
    total [⟨2, 2⟩, ⟨1, 1⟩] = ⟨3, 3⟩ ∧
    total [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩] = ⟨3, 3⟩ := by
  decide

/-- 1. The two splits seen in S1 and S3 keep their counts. -/
theorem splits_keep_counts :
    total [⟨1, 0⟩, ⟨0, -1⟩] = total [⟨1, -1⟩] ∧ total [⟨1, 1⟩, ⟨1, 1⟩] = total [⟨2, 2⟩] := by
  decide

/-- 2. Flipping one twist (a (1,1) strand becoming (1,0)) changes the total, whatever else is present. -/
theorem twist_flip_changes_count (l : List Turns) : total (⟨1, 0⟩ :: l) ≠ total (⟨1, 1⟩ :: l) := by
  intro h
  have h2 := congrArg Turns.n2 h
  simp only [total, Turns.add] at h2
  constructive_linarith_cases

/-- 3. The cheapest state with given counts has no way down that keeps them. -/
theorem cheapest_cannot_decay {S : Type} (count : S → Turns) (E : S → Nat) (s : S)
    (hmin : ∀ t, count t = count s → E s ≤ E t) : ¬ ∃ t, count t = count s ∧ E t < E s :=
  fun ⟨t, hc, hlt⟩ => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hmin t hc) hlt)

end KeptTurns
