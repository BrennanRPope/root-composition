/-
  Tests of Lean_3_3_3_4_1__WriteOrder: counting answers, which write orders are legal, which swaps show, and the past count.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_1__WriteOrder

open WriteOrder SwapTheReads

/-! ## Counting answers -/

-- Runs 1 to 7 write (is it even, is it above 4): 5 and 7 write (no, yes), 2 and 4 write (yes, no), 1 and 3 neither, 6 both.
#guard [(false, false), (false, true), (true, false), (true, true)].map
  (fun pair => answers [1, 2, 3, 4, 5, 6, 7] (fun s => (s % 2 == 0, decide (4 < s))) pair.1 pair.2) = [2, 2, 2, 1]
#guard answers [2, 4, 4, 6, 7] (fun s => (s % 2 == 0, decide (4 < s))) true false = 3
#guard answers ([] : List Nat) (fun s => (s % 2 == 0, decide (4 < s))) false false = 0

/-- The first reading writes the start, and the second its opposite. -/
private def opposite : Writer Bool := fun start log _ _ => if log.isEmpty then start else !start

-- A first writes (start, opposite), and B first (opposite, start). Over both starts the table is the same, and over one it isn't.
example : OrderUnread opposite [true, false] := by unfold OrderUnread; decide
example : ¬ OrderUnread opposite [true] := by unfold OrderUnread; decide

/-- The second reading writes the first one's setting, and a first reading writes the start. -/
private def copies : Writer Bool := fun start log _ _ => (log.head?.map Reading.setting).getD start

-- With settings (yes, yes) A first writes (start, yes) and B first (yes, start). Over both starts A first counts (no, yes) once, and
-- B first counts (yes, no) once.
example : ¬ OrderUnread copies [true, false] := by unfold OrderUnread; decide

-- When each reading writes its own setting, the order never shows, also when the two settings differ.
example : OrderUnread (fun _ _ _ setting => setting : Writer Bool) [true] := by unfold OrderUnread; decide

/-! ## Legal write orders -/

/-- x is before y when it is smaller by at least 2, so neighbours like 3 and 4 are far apart. -/
private abbrev TwoBelow (x y : Nat) : Prop := x + 2 ≤ y

example : Legal TwoBelow [2, 1, 3, 5, 4] := by unfold Legal; decide
-- 3 is before 5. In [3, 2, 1] each neighbour may be written so, but 1 is before 3.
example : ¬ Legal TwoBelow [5, 3] := by unfold Legal; decide
example : ¬ Legal TwoBelow [3, 2, 1] := by unfold Legal; decide
example : Legal TwoBelow [3, 5] ∧ Legal TwoBelow [7] ∧ Legal TwoBelow [] := by unfold Legal; decide

/-! ## Swaps that show, and swaps that don't -/

-- A sum doesn't show an order, and the list itself does.
example : SwapChangesNothing (fun _ _ => False) (fun order : List Nat => order.sum) := fun l x y r _ _ => by
  change (l ++ x :: y :: r).sum = (l ++ y :: x :: r).sum
  rw [List.sum_append_nat, List.sum_append_nat]; simp only [List.sum_cons]; rw [Nat.add_left_comm x]
example : ¬ SwapChangesNothing (fun _ _ => False) (fun order : List Nat => order) := fun same =>
  absurd (same [] 3 5 [] id id) (by decide)
-- The third entry shows a swap only when something stands before the two.
example : ¬ SwapChangesNothing (fun _ _ => False) (fun order : List Nat => order.getD 2 0) := fun same =>
  absurd (same [7] 3 5 [] id id) (by decide)
-- When any two different numbers are related, no swap is asked about, so even the list itself will do.
example : SwapChangesNothing (fun x y => x < y) (fun order : List Nat => order) := fun l x y r less more => by
  rw [Nat.le_antisymm (Nat.le_of_not_lt more) (Nat.le_of_not_lt less)]
-- The same with larger before smaller, so neither way round is left out.
example : SwapChangesNothing (fun x y => y < x) (fun order : List Nat => order) := fun l x y r less more => by
  rw [Nat.le_antisymm (Nat.le_of_not_lt less) (Nat.le_of_not_lt more)]

/-! ## The past count -/

/-- x is before y when it divides y and isn't y. -/
private abbrev Divides (x y : Nat) : Prop := x ∣ y ∧ x ≠ y

-- Before 12: 1, 2, 3, 4, 6. Before 8: 1, 2, 4. Before 1: nothing. 5 isn't in the log, and 1 is before it.
#guard [12, 8, 1, 5].map (pastCount Divides [1, 2, 3, 4, 6, 8, 12]) = [5, 3, 0, 1]
-- The order of the log doesn't matter, and an entry that is there twice counts twice.
#guard pastCount Divides [12, 4, 3, 4] 12 = 3
#guard pastCount Divides [] 12 = 0
