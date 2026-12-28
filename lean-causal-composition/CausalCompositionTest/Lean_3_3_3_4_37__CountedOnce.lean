/-
  Worked values for 3.3.3.4.37: actions behind a reading, what is behind what on a line, a pair's table. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_37__CountedOnce

open CountedOnce LogOfEvents

-- The actions 5, 7 and 11 of three events: all, those from the second on, none.
def action (e : Nat) : Int := if e = 0 then 5 else if e = 1 then 7 else 11
#guard actionOf [0, 1, 2] action (fun _ => true) == 23
#guard actionOf [0, 1, 2] action (fun e => 1 ≤ e) == 18
#guard actionOf [0, 1, 2] action (fun _ => false) == 0

-- By light directions: (1, 2) is behind (3, 2) and behind itself. (4, 0) isn't behind (3, 2), and neither is (0, 3): both lie to the side.
#guard behindOnLine (1, 2) (3, 2) && behindOnLine (3, 2) (3, 2)
#guard !behindOnLine (4, 0) (3, 2) && !behindOnLine (0, 3) (3, 2)

-- Four events around a little square: before (0, 0) with 2, left (0, 1) with 3, right (1, 0) with 4, next (1, 1) with 10. Nothing is behind the far reading.
def square : List (Int × Int) := [(0, 0), (0, 1), (1, 0), (1, 1)]
def squareAction (e : Int × Int) : Int := 2 + e.2 + 2 * e.1 + 5 * e.1 * e.2
def behind (far : Int × Int → Unit → Bool) (reading : Int × Int) : Int := jointAction square squareAction behindOnLine far reading ()
#guard [behind (fun _ _ => false) (0, 0), behind (fun _ _ => false) (0, 1), behind (fun _ _ => false) (1, 0), behind (fun _ _ => false) (1, 1)] == [2, 5, 6, 19]
-- The far reading has the right one behind it: 4 is there from the start, and 5 + 6 - 2 + 10 = 19 becomes 9 + 6 - 6 + 10 = 19.
#guard [behind (fun e _ => e == (1, 0)) (0, 0), behind (fun e _ => e == (1, 0)) (0, 1), behind (fun e _ => e == (1, 0)) (1, 0), behind (fun e _ => e == (1, 0)) (1, 1)] == [6, 9, 6, 19]

-- A clock at 10 with neighbours at 12 and 7, and a rest of 3: 2 - 3 + 3.
#guard unitPull 3 10 12 7 == 2
#guard unitPull 0 4 4 4 == 0

-- A pair's table: two events with 2 and 3, reaching here by 5 and 7, there by 11 and 13. 2 · 11 · 5 + 3 · 13 · 7.
#guard pairTable [false, true] (fun e => if e then (3 : Int) else 2) (fun e (_ : Unit) => if e then 7 else 5) (fun e (_ : Unit) => if e then 13 else 11) () () == 383
