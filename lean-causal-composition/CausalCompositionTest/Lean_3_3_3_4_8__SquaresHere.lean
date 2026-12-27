/-
  Tests of Lean_3_3_3_4_8__SquaresHere: lists of entries, arrows at right angles, and an answer split into cells.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalCompositionTest.SmallTables

open EvenHere SquaresHere SmallTables

/-! ## Lists of entries, each once -/

#guard (Entries.list : List (Fin 4)) = [0, 1, 2, 3]
#guard (Entries.list : List (Fin 0)) = []
#guard (Entries.list : List (Fin 2 ⊕ Fin 3)) = [.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]
#guard (Entries.list : List (Fin 2 × Fin 3)) = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
-- As many second entries as the first one says: none, one, two.
#guard (Entries.list : List ((a : Fin 3) × Fin a.val)).map (fun both => (both.1.val, both.2.val)) = [(1, 0), (2, 0), (2, 1)]

/-! ## Arrows at right angles -/

/-- (1, 1, 0) and (2, −2, 1): 2 − 2 = 0, and squared lengths 1 + 1 and 4 + 4 + 1. -/
private def acrossArrows : Tab (Fin 2) (Fin 3) := ofRows [[1, 1, 0], [2, -2, 1]]

example : Square acrossArrows fun s => [2, 9].getD s.val 0 := by unfold Square; decide
example : ¬ Square acrossArrows fun s => [9, 2].getD s.val 0 := by unfold Square; decide
-- (1, 1) and (1, 0) have the lengths, and their product is 1.
example : ¬ Square (ofRows [[1, 1], [1, 0]] : Tab (Fin 2) (Fin 2)) fun s => [2, 1].getD s.val 0 := by unfold Square; decide

/-! ## An answer and its cells -/

/-- Two answers with arrows 1 and −2, so with 1 and 4 cells. -/
private def arrows (s : Fin 2) : Int := [1, -2].getD s.val 0

/-- A far place, to read: the answer, or the answer and the number of the cell. -/
private def readPlace : Place arrows → Nat × Option Nat
  | .inl answer => (answer.val, none)
  | .inr cell => (cell.1.val, some cell.2.val)

#guard (Entries.list : List (Cell arrows)).map (fun cell => (cell.1.val, cell.2.val)) = [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)]
#guard (Entries.list : List (Place arrows)).map readPlace =
  [(0, none), (1, none), (0, some 0), (1, some 0), (1, some 1), (1, some 2), (1, some 3)]
#guard (Entries.list : List (Place arrows)).map source = [none, none, some 0, some 1, some 1, some 1, some 1]

/-- The entries of a table that aren't 0: the answer here, the two far places, and the arrow. -/
private def liveEntries (table : Tab (Fin 2) (Place arrows × Place arrows)) : List (Nat × (Nat × Option Nat) × (Nat × Option Nat) × Int) :=
  (Entries.list : List (Fin 2 × (Place arrows × Place arrows))).filterMap fun at_ =>
    if table at_.1 at_.2 = 0 then none else some (at_.1.val, readPlace at_.2.1, readPlace at_.2.2, table at_.1 at_.2)

-- Whole: each answer is recorded at both far places, with its arrow. Split: each of its cells is, with a unit arrow.
#guard liveEntries (whole arrows) = [(0, (0, none), (0, none), 1), (1, (1, none), (1, none), -2)]
#guard liveEntries (split arrows) = [(0, (0, some 0), (0, some 0), 1), (1, (1, some 0), (1, some 0), 1), (1, (1, some 1), (1, some 1), 1),
  (1, (1, some 2), (1, some 2), 1), (1, (1, some 3), (1, some 3), 1)]

-- The first far place stands alone, and the answer here goes with the second.
example (one other : Place arrows) : recut 1 (one, other) = (one, (1, other)) := rfl

/-! ## A zero arrow never happens -/

-- The still tie holds zeros off the diagonal. Two answers that agree in every run stay on it, and run 1 leaves it when one answer
-- reads the parity and the other the parity of the half.
example : NoZeroHappens (runOnlyLog still rest rest parity parity) [0, 1, 2, 5] := fun _ _ a b here far => by
  rw [here, far]; revert a b; decide
example : ¬ NoZeroHappens (runOnlyLog still rest rest parity halfParity) [0, 1, 3] := fun never =>
  absurd (never rest rest 1 0 rfl rfl (by decide)) (by decide)
-- Without that run both answers agree again, and a pair that isn't zero may or may not happen.
example : NoZeroHappens (runOnlyLog still rest rest parity halfParity) [0, 3, 4] := fun _ _ a b here far => by
  rw [here, far]; revert a b; decide

/-! ## Menus that hold enough -/

/-- One answer with arrow 2, so with four cells. -/
private def two (_ : Fin 1) : Int := 2

/-- Its first two cells. -/
private def cellZero : Cell two := ⟨0, 0, by decide⟩
private def cellOne : Cell two := ⟨0, 1, by decide⟩

/-- The three places cut both ways, with these menus. -/
private def home (menu : Setting (Fin 1) → Prop) (farMenu : Setting (Place two × Place two) → Prop) :
    TiedLog Nat (Fin 1) (Place two × Place two) where
  tie := whole two
  menu
  farMenu
  before := Unrelated
  clock _ _ := [.here, .there]
  allowed _ _ := allowed_unrelated.1
  answer _ _ _ := 0
  farAnswer _ _ _ := (.inl 0, .inl 0)

private def away (menu : Setting (Place two) → Prop) (farMenu : Setting (Fin 1 × Place two) → Prop) :
    TiedLog Nat (Place two) (Fin 1 × Place two) where
  tie e p := split two p.1 (e, p.2)
  menu
  farMenu
  before := Unrelated
  clock _ _ := [.here, .there]
  allowed _ _ := allowed_unrelated.1
  answer _ _ _ := .inl 0
  farAnswer _ _ _ := (0, .inl 0)

private abbrev Every {A : Type} [Entries A] [DecidableEq A] (_ : Setting A) : Prop := True

example : Enough (home Every Every) (away Every Every) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    (a_split_exists (x := two) fun _ => (by decide : (2 : Int) ≠ 0)).elim fun F split => ⟨F, trivial, split⟩,
    fun _ _ => ⟨trivial, trivial⟩⟩
-- With no setting on one menu, that menu lacks the setting at rest.
example : ¬ Enough (home (fun _ => False) Every) (away Every Every) := fun enough => enough.homeRests.1
example : ¬ Enough (home Every fun _ => False) (away Every Every) := fun enough => enough.homeRests.2
example : ¬ Enough (home Every Every) (away (fun _ => False) Every) := fun enough => enough.awayRests.1
example : ¬ Enough (home Every Every) (away Every fun _ => False) := fun enough => enough.awayRests.2
-- With only the setting at rest far away, nothing splits the arrow: 2 stays where the split table has 0.
example : ¬ Enough (home Every (· = rest)) (away Every Every) := fun enough =>
  enough.splits.elim fun F holds => holds.2.elim fun L onto => by
  have kept := congrFun (congrFun onto.2 0) (.inl 0, .inl 0)
  have none_left : (2 : Int) = L * 0 := by
    rw [holds.1, show (rest : Setting (Place two × Place two)).1 = still from rfl, transpose_still, times_still] at kept; exact kept
  rw [Int.mul_zero] at none_left
  exact absurd none_left (by decide)
-- With only the setting at rest on one menu of the other cut, two cells can't be exchanged.
example : ¬ Enough (home Every Every) (away (· = rest) Every) := fun enough =>
  absurd (congrArg (fun g : Setting (Place two) => g.1 (.inr cellZero) (.inr cellZero)) (enough.exchanges cellZero cellOne).1) (by decide)
example : ¬ Enough (home Every Every) (away Every (· = rest)) := fun enough =>
  absurd (congrArg (fun g : Setting (Fin 1 × Place two) => g.1 (0, .inr cellZero) (0, .inr cellZero))
    (enough.exchanges cellZero cellOne).2) (by decide)
