/-
  Tests of Lean_3_3_3_4_14__OnlyTheRecordCounts: a log of turns and readings, what it leaves on its record, and shares of the runs.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalCompositionTest.SmallTables
import CausalComposition.Topics.Lean_3_3_3_4_14__OnlyTheRecordCounts

open EvenHere SquaresHere OnlyTheRecordCounts SmallTables

/-- A path whose value can stand in two ways. -/
private abbrev twoWays : World := ⟨Fin 2⟩

/-- A path whose value can stand in three ways. -/
private abbrev threeWays : World := ⟨Fin 3⟩

#guard (Entries.list : List (twoWays.with threeWays).Ways) = ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (Fin 2 × Fin 3))

/-- The turn (3, 4), (−4, 3) of the first path, beside an idle second. The ways in order: (0, 0), (0, 1), (1, 0), (1, 1). -/
private def besideIdle : List (List Int) :=
  let ways : List (Fin 2 × Fin 2) := Entries.list
  ways.map fun x => ways.map fun y => onFirst (A := twoWays) (B := twoWays) fiveTurn x y

#guard besideIdle = [[3, 0, 4, 0], [0, 3, 0, 4], [-4, 0, 3, 0], [0, -4, 0, 3]]

/-! ## A log and its record -/

/-- One path, at rest at 1. -/
private def atRest : Log threeWays := .rest 1

/-- Then turned by the setting with rows (1, 2, 2), (2, 1, −2) and (−2, 2, −1). -/
private def turnedOnce : Log threeWays := .turn atRest threeTurn 9 turn_threeTurn

/-- Is the value at 0? The answer 1 is yes. -/
private def isZero (x : Fin 3) : Fin 2 := if x = 0 then 1 else 0

/-- Then read, with the answer no. -/
private def readNo : Log threeWays := .read turnedOnce twoWays isZero 0

/-- Then turned once more, the same way. -/
private def turnedTwice : Log threeWays := .turn readNo threeTurn 9 turn_threeTurn

/-- The arrows of a record, in order. -/
private def arrowsOf (log : Log threeWays) : List Int := (List.finRange 3).map log.record

-- The middle column of the turn. The answer no leaves out the first arrow, and the answer yes the other two.
#guard [atRest, turnedOnce, readNo].map arrowsOf = [[0, 1, 0], [2, 1, 2], [0, 1, 2]]
#guard arrowsOf (.read turnedOnce twoWays isZero 1) = [2, 0, 0]
-- The three rows against (0, 1, 2): 2 + 4, 1 − 4, 2 − 2.
#guard arrowsOf turnedTwice = [6, -3, 0]
-- A reading keeps the scale, and each turn brings its 9.
#guard [atRest, turnedOnce, readNo, turnedTwice].map Log.scale = [1, 9, 9, 81]
-- 4 + 1 + 4, then 1 + 4, then 36 + 9.
#guard [atRest, turnedOnce, readNo, turnedTwice].map Log.squares = [1, 9, 5, 45]

/-- A log with two paths, one of them fresh: the arrows, in order of the ways of both. -/
private def withFresh (log : Log threeWays) (start : Fin 2) : List Int :=
  (Entries.list : List (Fin 3 × Fin 2)).map (log.fresh twoWays start).record

-- The arrows stand where the fresh path is, and nothing elsewhere.
#guard withFresh turnedTwice 1 = [0, 6, 0, -3, 0, 0]
#guard withFresh readNo 0 = [0, 0, 1, 0, 2, 0]
#guard (turnedTwice.fresh twoWays 1).scale = 81

-- Where it began, and the same without its reading: rows against (2, 1, 2) give 2 + 2 + 4, 4 + 1 − 4, −4 + 2 − 2.
#guard turnedTwice.origin = (1 : Fin 3)
#guard arrowsOf turnedTwice.unread = [8, 1, -4]
#guard (turnedTwice.unread.scale, turnedTwice.unread.squares) = (81, 64 + 1 + 16)
#guard arrowsOf readNo.unread = arrowsOf turnedOnce

/-! ## Shares -/

-- 1 + 2 + 5, and nothing to add.
#guard addUp (fun a : Fin 3 => (a.val * a.val : Int) + 1) = 8
#guard addUp (fun _ : Fin 0 => (7 : Int)) = 0

/-- Squares over scale. The answers no and yes share out the runs, 5 ninths and 4 ninths of them, and another turn keeps the 5 ninths:
45 of 81. -/
private def shareOf (log : Log threeWays) : Moves.Fraction := squares_are_shares.share log
example : shareOf atRest = 1 ∧ shareOf readNo = 5 / 9 ∧ shareOf turnedTwice = 5 / 9 := by decide
example : shareOf (.read turnedOnce twoWays isZero 1) = 4 / 9 := by decide

-- No sharing gives every log the same share, 1: a reading with two answers would have 1 + 1.
example (shares : Shares Int) : ¬ ∀ log : Log threeWays, shares.share log = 1 := fun same => by
  have both := shares.splits atRest twoWays isZero
  rw [same atRest, funext fun answer => same (atRest.read twoWays isZero answer)] at both
  exact absurd (both : addUp (fun _ : Fin 2 => (1 : Int)) = 1) (by decide)

/-! ## Room and cells -/

/-- Two answers with arrows 1 and −2, so with 1 and 4 cells. -/
private def sides (s : Fin 2) : Int := [1, -2].getD s.val 0

#guard (Entries.list : List (room (S := twoWays) sides).Ways).length = 1 + 5

/-- The arrow at x cut into cells for the answer s: for each way of x's path, its place at rest and then the five cells. -/
private def cutOf (x s : Fin 2) : List (List Int) := (List.finRange 2).map fun way =>
  (Entries.list : List (room (S := twoWays) sides).Ways).map fun place => cut (X := twoWays) (S := twoWays) sides x s (way, place)

#guard cutOf 1 0 = [[0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]]
#guard cutOf 0 1 = [[0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0]]
