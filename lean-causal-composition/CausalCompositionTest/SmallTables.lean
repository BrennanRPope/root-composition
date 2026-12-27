/-
  Small whole-number tables, written row by row, and small lists, for the tests of the pages under 3.3.3.4. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_8__SquaresHere

namespace SmallTables

open EvenHere HiddenOrderForcesAdding

/-- The table with these rows. An entry that isn't given is 0. -/
def ofRows {m n : Nat} (rows : List (List Int)) : Tab (Fin m) (Fin n) := fun a b => (rows.getD a.val []).getD b.val 0

/-- The rows of a table, to compare with a list. -/
def rowsOf {m n : Nat} (table : Tab (Fin m) (Fin n)) : List (List Int) :=
  (List.finRange m).map fun a => (List.finRange n).map (table a)

/-- (3, 4) and (−4, 3): at right angles, and both of squared length 25. -/
def fiveTurn : Tab (Fin 2) (Fin 2) := ofRows [[3, 4], [-4, 3]]

theorem turn_fiveTurn : Turn fiveTurn 25 :=
  ⟨by decide, funext fun a => funext fun b => by revert a b; decide, funext fun a => funext fun b => by revert a b; decide⟩

/-- Three rows at right angles, each of squared length 9: 1 + 4 + 4. -/
def threeTurn : Tab (Fin 3) (Fin 3) := ofRows [[1, 2, 2], [2, 1, -2], [-2, 2, -1]]

theorem turn_threeTurn : Turn threeTurn 9 :=
  ⟨by decide, funext fun a => funext fun b => by revert a b; decide, funext fun a => funext fun b => by revert a b; decide⟩

/-- Two lists that hold both events are the two orders. -/
theorem eq_or_eq_of_perm : ∀ {l : List Step}, l.Perm [.here, .there] → l = [.here, .there] ∨ l = [.there, .here]
  | [.here, .there], _ => .inl rfl
  | [.there, .here], _ => .inr rfl
  | [.here, .here], same => absurd (same.mem_iff.2 (.tail _ (.head _)) : Step.there ∈ [Step.here, .here]) (by simp)
  | [.there, .there], same => absurd (same.mem_iff.2 (.head _) : Step.here ∈ [Step.there, .there]) (by simp)
  | [], same => absurd same.length_eq (by decide)
  | [_], same => absurd same.length_eq (by simp)
  | _ :: _ :: _ :: _, same => absurd same.length_eq (by simp)

/-- The first of the two as a setting. -/
def fiveSetting : Setting (Fin 2) := ⟨fiveTurn, 25, turn_fiveTurn⟩

/-- Nothing is before anything. -/
abbrev Unrelated (_ _ : Step) : Prop := False

theorem allowed_unrelated : Allowed Unrelated [.here, .there] ∧ Allowed Unrelated [.there, .here] :=
  ⟨⟨.refl _, by unfold WriteOrder.Legal; simp⟩, ⟨.swap .., by unfold WriteOrder.Legal; simp⟩⟩

/-- A log on two answers each, whose answers read their run alone. One setting on each menu. -/
def runOnlyLog (tie : Tab (Fin 2) (Fin 2)) (here far : Setting (Fin 2)) (x y : Nat → Fin 2) : TiedLog Nat (Fin 2) (Fin 2) where
  tie
  menu g := g = here
  farMenu f := f = far
  before := Unrelated
  clock _ _ := [.here, .there]
  allowed _ _ := allowed_unrelated.1
  answer s _ _ := x s
  farAnswer s _ _ := y s

/-- Is the run even or odd: runs 0 to 4 give 0, 1, 0, 1, 0. -/
def parity (s : Nat) : Fin 2 := Fin.ofNat 2 s

/-- The same for half the run, rounded down: runs 0 to 4 give 0, 0, 1, 1, 0. -/
def halfParity (s : Nat) : Fin 2 := Fin.ofNat 2 (s / 2)

/-- Three answers with arrows 1, −2 and 0, so with 1 cell, 4 cells and none. -/
def arrows (s : Fin 3) : Int := [1, -2, 0].getD s.val 0

/-- The four ends of two pairs, each with its pair and "is it the second end?": pair 0 first and first ends first. -/
def fourEnds : List (Fin 2 × Bool) := [(0, false), (0, true), (1, false), (1, true)]

end SmallTables
