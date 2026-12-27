/-
  Tests of Lean_3_3_3_4__SwapTheReads: two readings written in either order, the CHSH sum of a run, and how many values a swap changes.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4__SwapTheReads

open SwapTheReads

/-! ## Two readings, either first -/

/-- First to write, A writes its setting and B the opposite of its own; the start can turn both over. Second to write, a place starts from
the value already there, turns it over when both settings are yes, and once more when the reading there is A's. -/
private def turning : Writer Bool := fun start log place setting => match log with
  | [] => (if place = .A then setting else !setting) ^^ start
  | earlier :: _ => (setting && earlier.setting) ^^ earlier.value ^^ decide (earlier.place = .A)

/-- The four setting pairs, A's setting first. -/
private def pairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

#guard [(Place.A, false), (.A, true), (.B, false), (.B, true)].map (fun at_ => first turning false at_.1 at_.2) = [false, true, true, false]
#guard first turning true .A false = true
-- After A: its value turned over, except when both settings are yes. After B: its value, turned over when both are yes.
#guard pairs.map (fun pair => second turning false .A pair.1 .B pair.2) = [true, true, false, true]
#guard pairs.map (fun pair => second turning false .B pair.1 .A pair.2) = [true, true, false, true]
-- A's value always comes first in the pair. When B is written first, A reads B's setting: with A yes and B no it writes B's yes.
#guard pairs.map (fun pair => writeAThenB turning false pair.1 pair.2) = [(false, true), (false, true), (true, false), (true, true)]
#guard pairs.map (fun pair => writeBThenA turning false pair.1 pair.2) = [(true, true), (false, false), (true, true), (true, false)]

/-- Each reading writes its own setting, whatever the log holds. -/
private def ownSetting : Writer Bool := fun _ _ _ setting => setting

example : OrderFree ownSetting true := by unfold OrderFree; decide
example : ¬ OrderFree turning false := by unfold OrderFree; decide

/-- Each reading writes its own setting. Only the reading at `mover` turns it over, when it comes second and both settings are yes. -/
private def secondTurns (mover : Place) : Writer Bool := fun _ log place setting =>
  setting ^^ (log.any fun earlier => decide (place = mover) && setting && earlier.setting)

-- One value at one setting pair is enough to show the order. At (yes, yes), A first and then B first: with B moving, (yes, no) and
-- (yes, yes); with A moving, (yes, yes) and (no, yes).
example : ¬ OrderFree (secondTurns .B) true := by unfold OrderFree; decide
example : ¬ OrderFree (secondTurns .A) true := by unfold OrderFree; decide
-- So is a pair whose settings differ, when equal settings show nothing.
example : ¬ OrderFree (fun _ log _ setting => setting ^^ log.any fun earlier => setting && !earlier.setting : Writer Bool) true := by
  unfold OrderFree; decide

/-! ## The CHSH sum, and what a swap changes -/

-- Same values count 1 and different ones −1, and the last setting pair is taken away: −1 − 1 − 1 − 1 and 1 + 1 + 1 + 1.
#guard chshOf (writeAThenB turning false) = -4
#guard chshOf (writeBThenA turning false) = 4
-- One place at a time decides each sign: here (yes, no) differ and the other pairs agree, so 1 + 1 − 1 − 1. Then 1 − 1 + 1 − 1.
-- With yes on both sides always, 1 + 1 + 1 − 1.
#guard chshOf (fun a b => (a, a && b)) = 0
#guard chshOf (fun a b => (a && b, b)) = 0
#guard chshOf (fun _ _ => (true, true)) = 2

#guard [(true, true), (true, false), (false, true), (false, false)].map (fun pair => changed pair.1 pair.2) = [0, 1, 1, 0]
-- B writes yes, yes, no, yes after A and yes, no, yes, no before it. A writes no, no, yes, yes and yes, no, yes, yes.
#guard changesAtB turning false = 3
#guard changesAtA turning false = 1
-- Only one value at (yes, yes) moves: B's, or A's.
#guard (changesAtB (secondTurns .B) true, changesAtA (secondTurns .B) true) = (1, 0)
#guard (changesAtB (secondTurns .A) true, changesAtA (secondTurns .A) true) = (0, 1)
#guard (changesAtB ownSetting true, changesAtA ownSetting true) = (0, 0)

/-- With no start, each its own setting: 1 − 1 − 1 − 1. With one, as above. -/
private def ownOrTurning : Writer (Option Bool) := fun start log place setting => match start with
  | none => ownSetting true log place setting
  | some turned => turning turned log place setting

-- −2 − 4 − 2, and 0 + 3 + 0.
#guard (totalSum ownOrTurning [none, some false, none], totalChanges ownOrTurning [none, some false, none]) = (-8, 3)
#guard (totalSum ownOrTurning [], totalChanges ownOrTurning []) = (0, 0)

/-! ## The forty runs -/

-- Half the runs have a yes as A's special setting, and here B's value is yes only when A's setting is yes and B's no.
#guard tally (fun start a b => (start.a₀, a && !b)) true false true true = 20
#guard tally (fun start a b => (start.a₀, a && !b)) false true true true = 0
-- The first value asked for is A's: at (no, yes) B writes no, and A writes yes in half the runs.
#guard tally (fun start a b => (start.a₀, a && !b)) false true true false = 20

-- The special pair is (yes, no): A then writes no, yes and B no, no, so the pairs agree, agree, differ, differ, and only (yes, no) is lost.
#guard [false, true].map (alone ⟨true, false, false, false⟩ .A) = [false, true]
#guard [false, true].map (alone ⟨true, false, false, false⟩ .B) = [false, false]
-- The special pair is (no, no), and the sign turned over: A writes yes, no and B no, yes, so only (no, no) is lost.
#guard [false, true].map (alone ⟨false, false, true, true⟩ .A) = [true, false]
#guard [false, true].map (alone ⟨false, false, true, true⟩ .B) = [false, true]
-- A asks with its own setting first, and so does B.
#guard pairs.map (fun pair => special ⟨true, false, false, false⟩ .A pair.1 pair.2) = [false, false, true, false]
#guard pairs.map (fun pair => special ⟨true, false, false, false⟩ .B pair.1 pair.2) = [false, true, false, false]
-- A run that makes up for the pair wins all four, and one that doesn't loses it. Only the values at that pair move with the order:
-- there A first writes (yes, yes) and B first (no, no), since whoever is second turns its own value over.
#guard chshOf (writeAThenB fortyWriter ⟨true, false, false, true⟩) = 4
#guard chshOf (writeAThenB fortyWriter ⟨true, false, false, false⟩) = 2
#guard pairs.map (fun pair => writeBThenA fortyWriter ⟨true, false, false, true⟩ pair.1 pair.2) =
  [(false, false), (false, false), (false, false), (true, false)]
-- Sixteen make up for their pair. Every pair is special in ten runs, four of them made up for.
#guard (fortyRuns.length, fortyRuns.countP (·.makesUp)) = (40, 16)
#guard pairs.map (fun pair => fortyRuns.countP fun s => s.a₀ == pair.1 && s.b₀ == pair.2) = [10, 10, 10, 10]
-- So six runs lose each pair: 34 agree and 6 differ, half of each for either sign, and at (yes, yes) the other way round.
#guard pairs.map (fun values => tally (writeAThenB fortyWriter) true false values.1 values.2) = [17, 3, 3, 17]
#guard pairs.map (fun values => tally (writeAThenB fortyWriter) true true values.1 values.2) = [3, 17, 17, 3]
