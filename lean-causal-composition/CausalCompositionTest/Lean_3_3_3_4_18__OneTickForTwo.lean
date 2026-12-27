/-
  Tests of Lean_3_3_3_4_18__OneTickForTwo: one tick that two paths share, the four ways of swinging, the tie it leaves, and their meeting as
  a step of the log. Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_18__OneTickForTwo

open EvenHere SquaresHere OnlyTheRecordCounts CircleOp
open OneTickForTwo hiding answer

/-- The four cells or ways, the second path moving first. -/
private def fourWays : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- Four values, one for each cell, in that order. -/
private def cells (ff ft tf tt : Int) (p q : Bool) : Int := if p then if q then tt else tf else if q then ft else ff

/-! ## One shared tick -/

-- Before 0, 1, 1, 0 and now 1, 2, 3, 5, with N = 2 and strengths 2 and 4. For the first cell 2·(2 − 0) + 2·(2 + 2) + 4·(1 + 1) = 20, so 10.
-- Then 2·3 + 2·6 − 4·2 = 10, 2·5 − 2·4 + 4·4 = 18 and 2·10 − 2·6 − 4·4 = −8, each over 2.
example : SharedTick 2 2 4 (cells 0 1 1 0) (cells 1 2 3 5) (cells 10 5 9 (-4)) := by unfold SharedTick; decide
-- One wrong cell is enough, and so are the strengths the other way round.
example : ¬ SharedTick 2 2 4 (cells 0 1 1 0) (cells 1 2 3 5) (cells 10 5 9 4) := by unfold SharedTick; decide
example : ¬ SharedTick 2 4 2 (cells 0 1 1 0) (cells 1 2 3 5) (cells 10 5 9 (-4)) := by unfold SharedTick; decide

/-! ## Four ways of swinging -/

#guard fourWays.map (fun way => (sign way.1 way.2 : Int)) = [1, 1, 1, -1]
-- 1 + 2 + 3 + 5, 1 − 2 + 3 − 5, 1 + 2 − 3 − 5, 1 − 2 − 3 + 5.
#guard fourWays.map (fun way => wave (cells 1 2 3 5) way.1 way.2) = [11, -3, -5, 1]
#guard fourWays.map (fun way => pull (3 : Int) 7 way.1 way.2) = [0, 7, 3, 10]
-- The first path's turn is 3, the second's 7, and both together 8.
#guard fourWays.map (fun way => turnOf (3 : Int) 7 8 way.1 way.2) = [1, 7, 3, 8]
-- 1·5 − 2·3.
#guard tie (cells 1 2 3 5) = -1

/-! ## What two ends find -/

/-- Rows 1, i and 2, 1 + i. -/
private def record (p q : Bool) : ComplexNumber Int := if p then if q then ⟨1, 1⟩ else ⟨2, 0⟩ else if q then ⟨0, 1⟩ else ⟨1, 0⟩

-- x = (1, 2) and y = (3, i): 1·(3 + i·i) + 2·(6 + (1 + i)·i) = 2 + 2·(5 + i).
#guard found record (⟨1, 0⟩, ⟨2, 0⟩) (⟨3, 0⟩, ⟨0, 1⟩) = ⟨12, 2⟩
-- The first and the second end aren't alike: x = (1, 0) reads the first row and y = (1, 0) the first column.
#guard found record (⟨1, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨1, 0⟩) = ⟨0, 1⟩
#guard found record (⟨0, 0⟩, ⟨1, 0⟩) (⟨1, 0⟩, ⟨0, 0⟩) = ⟨2, 0⟩
-- Square to (1 + 2i, 3 + i): minus the mirror image of the second, then the mirror image of the first.
#guard other (⟨1, 2⟩, (⟨3, 1⟩ : ComplexNumber Int)) = (⟨-3, 1⟩, ⟨1, -2⟩)
#guard OneTickForTwo.answer (⟨1, 2⟩, (⟨3, 1⟩ : ComplexNumber Int)) true = (⟨1, 2⟩, ⟨3, 1⟩)
#guard OneTickForTwo.answer (⟨1, 2⟩, (⟨3, 1⟩ : ComplexNumber Int)) false = (⟨-3, 1⟩, ⟨1, -2⟩)
-- 1·2 + i·(1 − i) = 2 + i + 1.
#guard overlap record = ⟨3, 1⟩

/-! ## The meeting as a step of the log -/

/-- A table on the four ways with one part, along or across. -/
private def along (part part' : Bool) (table : Tab OneTickForTwo.Pair.Ways OneTickForTwo.Pair.Ways) : List (List Int) :=
  fourWays.map fun x => fourWays.map fun y => table (x, part) (y, part')

#guard along false false signs = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
#guard along true true signs = along false false signs
#guard along false true signs = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

-- With 3, 1 and 2, since 9 = 1 + 2·4: hands of length 5.
#guard fourWays.map (meetingHands 3 1 2) = [(5, 0), (4, 3), (4, 3), (3, 4)]
-- Each hand turns its own way of swinging: along keeps the first number, and what across gives to along is the second one with a minus.
#guard along false false (spun (meetingHands 3 1 2)) = [[5, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 3]]
#guard along false true (spun (meetingHands 3 1 2)) = [[0, 0, 0, 0], [0, -3, 0, 0], [0, 0, -3, 0], [0, 0, 0, -4]]

/-- Two things that stood here, met with these numbers. -/
private def metOnce : Log OneTickForTwo.Pair := met (k := 3) (m := 1) (r := 2) (by decide) (by decide)

-- Along: 5 + 4 + 4 + 3, 5 − 4 + 4 − 3, the same, and 5 − 4 − 4 + 3. Across: 0 + 3 + 3 + 4, 0 − 3 + 3 − 4, the same, and 0 − 3 − 3 + 4.
#guard fourWays.map (fun cell => metOnce.record (cell, false)) = [16, 2, 2, 0]
#guard fourWays.map (fun cell => metOnce.record (cell, true)) = [10, -4, -4, -2]
-- 4 · 25 · 4, and 256 + 4 + 4 + 100 + 16 + 16 + 4.
#guard (metOnce.scale, metOnce.squares) = (400, 400)
