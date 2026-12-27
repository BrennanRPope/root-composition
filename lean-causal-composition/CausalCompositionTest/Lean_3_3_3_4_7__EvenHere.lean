/-
  Tests of Lean_3_3_3_4_7__EvenHere: whole-number tables, turns, and the log of two tied readings.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalCompositionTest.SmallTables

open EvenHere HiddenOrderForcesAdding SmallTables

/-! ## Tables -/

-- 1 + 2 + 5 + 10, and nothing to add.
#guard total (fun i : Fin 4 => (i.val * i.val : Int) + 1) = 18
#guard total (fun _ : Fin 0 => 7) = 0

/-- Two rows of three. -/
private def twoRows : Tab (Fin 2) (Fin 3) := ofRows [[1, 2, 3], [4, 5, 6]]

/-- Three rows of two. -/
private def threeRows : Tab (Fin 3) (Fin 2) := ofRows [[7, 8], [9, 10], [11, 13]]

-- 7 + 18 + 33, 8 + 20 + 39; 28 + 45 + 66, 32 + 50 + 78.
#guard rowsOf (times twoRows threeRows) = [[58, 67], [139, 160]]
-- The other way round is three by three: 7 + 32, 14 + 40, 21 + 48, and so on.
#guard rowsOf (times threeRows twoRows) = [[39, 54, 69], [49, 68, 87], [63, 87, 111]]
#guard rowsOf (transpose twoRows) = [[1, 4], [2, 5], [3, 6]]
#guard rowsOf (scaled (-3) twoRows) = [[-3, -6, -9], [-12, -15, -18]]
#guard rowsOf (still : Tab (Fin 3) (Fin 3)) = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
-- Row a of the new table is row a + 1 of the old one, and the last is the first.
#guard rowsOf (renamed (fun a => a + 1) threeRows) = [[9, 10], [11, 13], [7, 8]]

/-! ## Turns -/

example : Turn fiveTurn 25 ∧ Turn threeTurn 9 := ⟨turn_fiveTurn, turn_threeTurn⟩
-- The squared length is part of it.
example : ¬ Turn fiveTurn 5 := fun turn => absurd (congrFun (congrFun turn.rows 0) 0) (by decide)
-- (3, 4) and (4, 3) aren't at right angles: 12 + 12. (1, 0) and (0, 2) are, and one is longer.
example : ¬ Turn (ofRows [[3, 4], [4, 3]] : Tab (Fin 2) (Fin 2)) 25 :=
  fun turn => absurd (congrFun (congrFun turn.rows 0) 1) (by decide)
example : ¬ Turn (ofRows [[1, 0], [0, 2]] : Tab (Fin 2) (Fin 2)) 1 :=
  fun turn => absurd (congrFun (congrFun turn.rows 1) 1) (by decide)
-- A table of zeros has rows and columns of squared length 0, which isn't above 0.
example : ¬ Turn (ofRows [] : Tab (Fin 2) (Fin 2)) 0 := fun turn => absurd turn.positive (by decide)

/-- One row, (3, 4): its rows are as a turn's, and its columns 3 and 4 aren't at right angles. -/
private def oneRow : Tab (Fin 1) (Fin 2) := ofRows [[3, 4]]

example : times oneRow (transpose oneRow) = scaled 25 still ∧ ¬ Turn oneRow 25 :=
  ⟨funext fun a => funext fun b => by revert a b; decide, fun turn => absurd (congrFun (congrFun turn.columns 0) 1) (by decide)⟩
example : times (transpose (transpose oneRow)) (transpose oneRow) = scaled 25 still ∧ ¬ Turn (transpose oneRow) 25 :=
  ⟨funext fun a => funext fun b => by revert a b; decide, fun turn => absurd (congrFun (congrFun turn.rows 0) 1) (by decide)⟩

/-! ## Exchanging two rows -/

#guard (List.finRange 5).map (exchange 1 3) = [0, 3, 2, 1, 4]
#guard (List.finRange 5).map (exchange 4 4) = [0, 1, 2, 3, 4]

/-- The setting of the three rows. -/
private def threeSetting : Setting (Fin 3) := ⟨threeTurn, 9, turn_threeTurn⟩

#guard rowsOf (threeSetting.exchange 0 2).1 = [[-2, 2, -1], [2, 1, -2], [1, 2, 2]]
#guard rowsOf (rest : Setting (Fin 3)).1 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

-- With the tie [[1, 2], [−2, 1]], the setting makes (−5, 10) and (−10, −5). Its columns against the exchanged rows:
-- 50 + 50, 25 − 100, −100 + 25, −50 − 50. With nothing exchanged, 125 on the diagonal.
/-- The tie of these tests, whose two rows lean apart at a right angle: 1 and 2, then −2 and 1. -/
private def lean : Tab (Fin 2) (Fin 2) := ofRows [[1, 2], [-2, 1]]
private theorem turn_lean : Turn lean 5 :=
  ⟨by decide, funext fun a => funext fun b => by revert a b; decide, funext fun a => funext fun b => by revert a b; decide⟩
#guard rowsOf (undo ⟨5, turn_lean⟩ fiveSetting 0 1).1 = [[100, -75], [-75, -100]]
#guard rowsOf (undo ⟨5, turn_lean⟩ fiveSetting 1 1).1 = [[125, 0], [0, 125]]

/-! ## Orders of the two events -/

/-- The event here is before the far one. -/
private abbrev HereFirst (x y : Step) : Prop := x = .here ∧ y = .there

private theorem allowed_here_there : Allowed HereFirst [.here, .there] := ⟨.refl _, by unfold WriteOrder.Legal; simp⟩
private theorem not_allowed_there_here : ¬ Allowed HereFirst [.there, .here] := fun allowed =>
  absurd ⟨rfl, rfl⟩ (List.rel_of_pairwise_cons allowed.2 (.head _))
-- Each event once: neither one event twice nor one alone.
example : ¬ Allowed Unrelated [.here, .here] ∧ ¬ Allowed Unrelated [.here] :=
  ⟨fun allowed => absurd (eq_or_eq_of_perm allowed.1) (by simp), fun allowed => absurd allowed.1.length_eq (by simp)⟩

/-! ## The log of two readings -/

/-- A yes needs both answers. -/
private def bothOne (a : Fin 2) (b : Fin 3) : Bool := decide (a = 1) && decide (b = 1)

#guard says bothOne (some (fiveSetting, 1), some (threeSetting, 1)) = true
#guard says bothOne (some (fiveSetting, 1), some (threeSetting, 2)) = false
#guard says (fun _ _ => true) ((none, some (threeSetting, 1)) : Written (Fin 2) (Fin 3)) = false
#guard says (fun _ _ => true) ((some (fiveSetting, 1), none) : Written (Fin 2) (Fin 3)) = false

/-- Each answer adds up the run, one entry of its own setting and, when the other place is already written, an entry of
its setting and its answer. The clock writes here first when the setting's corner is 3. -/
private def reading : TiedLog Nat (Fin 2) (Fin 3) where
  tie := ofRows [[1, 0, 2], [0, 3, -1]]
  menu _ := True
  farMenu _ := True
  before := Unrelated
  clock g _ := if g.1 0 0 = 3 then [.here, .there] else [.there, .here]
  allowed g f := by split; exact allowed_unrelated.1; exact allowed_unrelated.2
  answer s g far := match far with
    | none => Fin.ofNat 2 ((s + g.1 0 0) % 2).toNat
    | some (f, b) => Fin.ofNat 2 ((s + g.1 0 1 + f.1 1 1 + b.val) % 2).toNat
  farAnswer s f near := match near with
    | none => Fin.ofNat 3 ((s + f.1 0 1) % 3).toNat
    | some (g, a) => Fin.ofNat 3 ((s + f.1 0 1 + g.1 0 1 + a.val) % 3).toNat

/-- How many runs give each pair of answers. -/
private def countsOf (count : (Fin 2 → Fin 3 → Bool) → Nat) : List (List Nat) :=
  (List.finRange 2).map fun a => (List.finRange 3).map fun b => count fun x y => decide (x = a) && decide (y = b)

/-- The two answers written so far. -/
private def answersIn (log : Written (Fin 2) (Fin 3)) : Option (Fin 2) × Option (Fin 3) := (log.1.map (·.2), log.2.map (·.2))

-- Run 1: 1 + 3 is even here, and 1 + 2 is a multiple of 3 far away. Written second, 1 + 2 + 4 + 0 leaves 1 far away and
-- 1 + 4 + 1 + 1 is odd here, and the answer already there stays.
#guard answersIn (reading.write fiveSetting threeSetting 1 (none, none) .here) = (some 0, none)
#guard answersIn (reading.write fiveSetting threeSetting 1 (none, none) .there) = (none, some 0)
#guard answersIn (reading.write fiveSetting threeSetting 1 (some (fiveSetting, 0), none) .there) = (some 0, some 1)
#guard answersIn (reading.write fiveSetting threeSetting 1 (none, some (threeSetting, 1)) .here) = (some 1, some 1)
-- The setting is written down beside the answer.
#guard (reading.write fiveSetting threeSetting 1 (none, none) .here).1.map (fun written => rowsOf written.1.1) = some [[3, 4], [-4, 3]]

-- Runs 0 to 3, here first: the corner 3 gives 1, 0, 1, 0, and then 2 + 4 more give 1, 1, 0, 0.
#guard countsOf (reading.countIn [0, 1, 2, 3] [.here, .there] fiveSetting threeSetting) = [[1, 1, 0], [1, 1, 0]]
-- Far first: 2 more give 2, 0, 1, 2, and then 4 + 1 more give 1, 0, 0, 0.
#guard countsOf (reading.countIn [0, 1, 2, 3] [.there, .here] fiveSetting threeSetting) = [[1, 1, 1], [0, 0, 1]]
-- Rows exchanged, the corner is −4 and the next entry 3. Here first: 0, 1, 0, 1 and 2, 1, 1, 0. Far first: 2, 0, 1, 2 and 0, 1, 1, 1.
#guard countsOf (reading.countIn [0, 1, 2, 3] [.here, .there] (fiveSetting.exchange 0 1) threeSetting) = [[0, 1, 1], [1, 1, 0]]
#guard countsOf (reading.countIn [0, 1, 2, 3] [.there, .here] (fiveSetting.exchange 0 1) threeSetting) = [[0, 0, 1], [1, 1, 1]]
-- One event alone, or no runs: no yes.
#guard reading.countIn [0, 1, 2, 3] [.here] fiveSetting threeSetting (fun _ _ => true) = 0
#guard reading.countIn [] [.here, .there] fiveSetting threeSetting (fun _ _ => true) = 0
-- The clock picks here first for the one setting and far first for the other.
#guard countsOf (reading.count [0, 1, 2, 3] fiveSetting threeSetting) = [[1, 1, 0], [1, 1, 0]]
#guard countsOf (reading.count [0, 1, 2, 3] (fiveSetting.exchange 0 1) threeSetting) = [[0, 0, 1], [1, 1, 1]]
-- Written first, runs 0 to 4: 1, 0, 1, 0, 1, and with the rows exchanged 0, 1, 0, 1, 0.
#guard (List.finRange 2).map (reading.first [0, 1, 2, 3, 4] fiveSetting) = [2, 3]
#guard (List.finRange 2).map (reading.first [0, 1, 2, 3, 4] (fiveSetting.exchange 0 1)) = [3, 2]

-- g · t is (3, 12, 2) and (−4, 9, −11). Against the rows of f: 3 + 24 + 4, 6 + 12 − 4, −6 + 24 − 2;
-- −4 + 18 − 22, −8 + 9 + 22, 8 + 18 + 11.
#guard rowsOf (reading.table fiveSetting threeSetting) = [[31, 14, 16], [-8, 23, 37]]
#guard rowsOf (reading.table rest threeSetting) = [[5, -2, -4], [4, 5, 7]]

/-! ## Does the order show? -/

example : ¬ reading.OrderNeverShows [0, 1, 2, 3] := fun hidden =>
  absurd (hidden fiveSetting threeSetting _ _ trivial trivial allowed_unrelated.1 allowed_unrelated.2 fun _ b => decide (b = 2)) (by decide)
-- With only one order allowed, or no setting on a menu, there is nothing to compare.
example : ({ reading with before := HereFirst, clock := fun _ _ => [.here, .there], allowed := fun _ _ => allowed_here_there } :
    TiedLog Nat (Fin 2) (Fin 3)).OrderNeverShows [0, 1, 2, 3] := fun _ _ l l' _ _ allowed allowed' ask => by
  have only : ∀ {l}, Allowed HereFirst l → l = [.here, .there] := fun allowed =>
    (eq_or_eq_of_perm allowed.1).elim id fun turned => absurd (turned ▸ allowed) not_allowed_there_here
  rw [only allowed, only allowed']
example : ({ reading with menu := fun _ => False } : TiedLog Nat (Fin 2) (Fin 3)).OrderNeverShows [0, 1, 2, 3] :=
  fun _ _ _ _ no => no.elim
example : ({ reading with farMenu := fun _ => False } : TiedLog Nat (Fin 2) (Fin 3)).OrderNeverShows [0, 1, 2, 3] :=
  fun _ _ _ _ _ no => no.elim

example : (runOnlyLog lean fiveSetting rest (Fin.ofNat 2) fun s => Fin.ofNat 2 (s / 2)).OrderNeverShows [0, 1, 2] :=
    fun _ _ l l' _ _ allowed allowed' _ => by
  rcases eq_or_eq_of_perm allowed.1 with e | e <;> rcases eq_or_eq_of_perm allowed'.1 with e' | e' <;> rw [e, e'] <;> rfl

/-! ## Does only the table count? -/

-- The mirror image: tie transposed, settings and answers trading ends. A pair (a, b) here is (b, a) there.
example : OnlyTheTableCounts (runOnlyLog lean fiveSetting rest parity halfParity)
    (runOnlyLog (transpose lean) rest fiveSetting halfParity parity)
    (fun a b => (b, a)) [0, 1, 2] :=
  fun _ _ _ _ _ _ here far here' far' _ _ _ _ => by rw [here, far, here', far']; rfl
-- One table, or one three times the other, and different answers: over runs 0, 1, 3 the answer here is 1 twice in the first log and
-- once in the other.
example : ¬ OnlyTheTableCounts (runOnlyLog lean fiveSetting rest parity halfParity)
    (runOnlyLog lean fiveSetting rest halfParity parity) Prod.mk [0, 1, 3] :=
  fun table => absurd (table fiveSetting rest fiveSetting rest 1 1 rfl rfl rfl rfl (by decide) (by decide) (fun _ _ => rfl)
    fun a _ => decide (a = 1)) (by decide)
example : ¬ OnlyTheTableCounts (runOnlyLog (scaled 3 lean) fiveSetting rest parity halfParity)
    (runOnlyLog lean fiveSetting rest halfParity parity)
    Prod.mk [0, 1, 3] :=
  fun table => absurd (table fiveSetting rest fiveSetting rest 1 3 rfl rfl rfl rfl (by decide) (by decide) (by decide)
    fun a _ => decide (a = 1)) (by decide)
example : ¬ OnlyTheTableCounts (runOnlyLog lean fiveSetting rest parity halfParity)
    (runOnlyLog (scaled 3 lean) fiveSetting rest halfParity parity)
    Prod.mk [0, 1, 3] :=
  fun table => absurd (table fiveSetting rest fiveSetting rest 3 1 rfl rfl rfl rfl (by decide) (by decide) (by decide)
    fun a _ => decide (a = 1)) (by decide)
-- Tables that no scale brings together ask for nothing, whatever the answers: (3, 4) against (1, 0), and no m above 0
-- has m · 4 = n · 0.
example : OnlyTheTableCounts (runOnlyLog still fiveSetting rest parity halfParity) (runOnlyLog still rest rest halfParity parity)
    Prod.mk [0, 1, 3] :=
  fun _ _ _ _ m n here far here' far' above _ same _ => by
    rw [here, far, here', far'] at same
    have corner : m * 4 = n * 0 := same 0 1
    rw [Int.mul_zero] at corner
    exact absurd corner (Int.ne_of_gt (Int.mul_pos above (by decide)))

-- Nor does a table of zeros on either side: 0 times (−5, 10) is no scale.
example : OnlyTheTableCounts (runOnlyLog lean fiveSetting rest parity halfParity)
    (runOnlyLog (ofRows []) fiveSetting rest halfParity parity) Prod.mk [0, 1, 3] :=
  fun _ _ _ _ m n here far here' far' above _ same _ => by
    rw [here, far, here', far'] at same
    have corner : m * 10 = n * 0 := same 0 1
    rw [Int.mul_zero] at corner
    exact absurd corner (Int.ne_of_gt (Int.mul_pos above (by decide)))
example : OnlyTheTableCounts (runOnlyLog (ofRows []) fiveSetting rest parity halfParity)
    (runOnlyLog lean fiveSetting rest halfParity parity) Prod.mk [0, 1, 3] :=
  fun _ _ _ _ m n here far here' far' _ above same _ => by
    rw [here, far, here', far'] at same
    have corner : m * 0 = n * 10 := same 0 1
    rw [Int.mul_zero] at corner
    exact absurd corner.symm (Int.ne_of_gt (Int.mul_pos above (by decide)))

/-! ## Do names matter? -/

/-- The answer here is the run's own name for a row, read off the setting: the first row when its corner is 3. -/
private def follows : TiedLog Nat (Fin 2) (Fin 2) :=
  { runOnlyLog lean fiveSetting rest parity halfParity with
    answer := fun s g _ => if g.1 0 0 = 3 then parity s else exchange 0 1 (parity s) }

-- Runs 0, 1, 2, 4: the parity is 1 once. A setting with its rows exchanged exchanges the counts 3 and 1, unless the answer ignores it.
#guard (List.finRange 2).map (fun a => follows.count [0, 1, 2, 4] fiveSetting rest fun x _ => decide (x = a)) = [3, 1]
example : follows.NamesDontMatter [0, 1, 2, 4] := fun _ _ i j here far => by rw [here, far]; revert i j; decide
example : ¬ (runOnlyLog lean fiveSetting rest parity halfParity).NamesDontMatter [0, 1, 2, 4] := fun names =>
  absurd (names fiveSetting rest 0 1 rfl rfl) (by decide)

/-! ## Menus that hold enough -/

/-- A log with these menus. -/
private def menuPair (menu farMenu : Setting (Fin 2) → Prop) : TiedLog Nat (Fin 2) (Fin 2) :=
  { runOnlyLog lean fiveSetting rest parity halfParity with menu, farMenu }

example : (menuPair (fun _ => True) fun _ => True).Enough ⟨5, turn_lean⟩ := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, trivial⟩
-- Each part can fail alone: an exchanged setting missing here, an undoing turn missing far away, no turn missing far away.
example : ¬ (menuPair (· = fiveSetting) fun _ => True).Enough ⟨5, turn_lean⟩ := fun enough =>
  absurd (congrArg (fun g : Setting (Fin 2) => g.1 0 0) (enough.exchanges fiveSetting 0 1 rfl)) (by decide)
example : ¬ (menuPair (fun _ => True) (· = rest)).Enough ⟨5, turn_lean⟩ := fun enough =>
  absurd (congrArg (fun f : Setting (Fin 2) => f.1 0 0) (enough.undoes fiveSetting 0 1 trivial)) (by decide)
example : ¬ (menuPair (fun _ => False) fun _ => False).Enough ⟨5, turn_lean⟩ := fun enough => enough.rests
