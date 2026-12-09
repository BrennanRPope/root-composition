import JunkFix

/-! Core-Lean test cases for JunkFix. The expected warnings are in `Core_output.txt`, made with
`python3 tools/junkfix.py --jsonl /dev/null JunkFixTest/Core.lean` (run from this folder). -/

set_option linter.junkFix true

-- Flagged, fixed with an auto-parameter (omega proves the guard at direct uses).
theorem sub_le' (a b : Nat) : a - b ≤ a := Nat.sub_le a b
theorem div_le (a b : Nat) : a / b ≤ a := Nat.div_le_self a b
theorem pred_le' (n : Nat) : n.pred ≤ n := Nat.pred_le n
theorem two (a b c : Nat) : (a - b) / c ≤ a := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le a b)

-- Silent: a positive numeral, and a guard already given.
theorem lit_ok (a : Nat) : a / 2 ≤ a := Nat.div_le_self a 2
theorem guarded (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega

-- A product in the denominator is split into its factors; the numeral 2 needs nothing on ℚ.
theorem split (n h : Rat) : 1 / (2 * n * h) = 1 / (2 * n * h) := rfl
-- ...and a hypothesis on the whole product still counts.
theorem split_ok (n h : Rat) (hh : 2 * n * h ≠ 0) : 1 / (2 * n * h) = 1 / (2 * n * h) := rfl

-- In a field of unknown characteristic, 2 may be 0, so the guard names its type.
theorem char_unknown {L : Type} [Lean.Grind.Field L] (d : L) : d / 2 = d / 2 := rfl
theorem char_zero {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (d : L) : d / 2 = d / 2 := rfl

-- A guard on a variable bound inside the statement: listed, no automatic edit.
theorem inner (n : Nat) : ∀ m, m - n ≤ m := fun m => Nat.sub_le m n

-- No hypothesis can fix `head!`: advice only.
theorem head_bang (l : List Nat) : l.head! = l.head! := rfl
