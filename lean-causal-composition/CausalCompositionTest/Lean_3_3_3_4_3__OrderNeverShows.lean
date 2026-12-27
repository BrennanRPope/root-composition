/-
  Tests of Lean_3_3_3_4_3__OrderNeverShows: starts with a coin and a number for each pair, the log they give, the histories behind the
  counts, and quantum theory's counts. Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalCompositionTest.SmallTables
import CausalComposition.Topics.Lean_3_3_3_4_3__OrderNeverShows

open PairsInASquare OrderNeverShows SmallTables

/-! ## Starts -/

/-- What a start holds for the two pairs. -/
private def held (start : Start (Fin 2)) : List (Bool × Nat) := [start 0, start 1]

/-- Yes and 4 for pair 0, no and 6 for pair 1. -/
private def given : Start (Fin 2) := fun p => if p = 0 then (true, 4) else (false, 6)

#guard held (turnCoin 0 given) = [(false, 4), (false, 6)]
#guard held (turnCoin 1 given) = [(true, 4), (true, 6)]
#guard held (put 1 (true, 9) given) = [(true, 4), (true, 9)]
#guard (startsFrom [(false, 1), (true, 5)] [(0 : Fin 2), 1]).map held =
  [[(false, 1), (false, 1)], [(false, 1), (true, 5)], [(true, 5), (false, 1)], [(true, 5), (true, 5)]]
-- A pair that isn't listed keeps no and 0.
#guard (startsFrom [(false, 1), (true, 5)] [(1 : Fin 2)]).map held = [[(false, 0), (false, 1)], [(false, 0), (true, 5)]]
#guard coinAndNumber 3 = [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]
#guard coinAndNumber 0 = []
-- 3 of 7 starts and the 4 left over. Past the box nothing is left over.
#guard (share 3 7 true, share 3 7 false) = (3, 4)
#guard share 9 7 false = 0

/-! ## The log -/

/-- The agreement count: the pair's number, the first setting, and twice the second. -/
private def countOf (p : Fin 2) (a b : Nat) : Nat := p.val + a + 2 * b

/-- Setting 3 at the first ends and 1 at the second ends. So the counts are 3 + 2 and 1 + 3 + 2. -/
private def fixedSetting (_ : Rec (End (Fin 2)) Nat) (event : End (Fin 2)) : Nat := if event.2 then 1 else 3

/-- The answers after these events. -/
private def answersAfter (order : List (End (Fin 2))) : List (Option Bool) :=
  fourEnds.map (answer ((shareLog countOf fixedSetting).run given order))

-- 4 is below 5, so pair 0 agrees; 6 isn't below 6, so pair 1 doesn't. First ends first, the answers start from the coins.
#guard answersAfter [(0, false), (1, false), (0, true), (1, true)] = [some true, some true, some false, some true]
-- Second ends first, they start from the opposites.
#guard answersAfter [(0, true), (1, true), (0, false), (1, false)] = [some false, some false, some false, some true]
#guard answersAfter [(1, true)] = [none, none, none, some true]
-- The settings are the log's own.
#guard fourEnds.map (fun event => ((shareLog countOf fixedSetting).run given fourEnds event).map Prod.snd) =
  [some 3, some 1, some 3, some 1]

/-- The record after both pairs, first ends first. -/
private def after : Rec (End (Fin 2)) Nat := (shareLog countOf fixedSetting).run given fourEnds

/-- Yes, yes, no, yes: the answers in it. -/
private def right (event : End (Fin 2)) : Bool := decide (event ≠ (1, false))

#guard answersAre [0, 1] right after
-- One wrong answer is enough, at either end, and only for a pair that is asked about. An answer that isn't written is wrong too.
#guard !answersAre [0, 1] (fun _ => true) after
#guard !answersAre [0] (fun event => event.2) after
#guard !answersAre [0] (fun event => !event.2) after
#guard answersAre [0] (fun _ => true) after
#guard !answersAre [0] (fun _ => true) (fun _ => none : Rec (End (Fin 2)) Nat)

/-! ## Histories -/

/-- Setting 3 at the first ends. A second end has 7 once its partner has answered yes, and otherwise 1. -/
private def readingSetting (record : Rec (End (Fin 2)) Nat) (event : End (Fin 2)) : Nat :=
  if event.2 then if answer record (event.1, false) = some true then 7 else 1 else 3

/-- The history with these answers, at each event. -/
private def historyOf (order : List (End (Fin 2))) : List (Option (Bool × Nat)) :=
  fourEnds.map (history readingSetting right order)

#guard historyOf [(0, false), (0, true)] = [some (true, 3), some (true, 7), none, none]
#guard historyOf [(0, true), (0, false)] = [some (true, 3), some (true, 1), none, none]
-- Pair 1's first end answers no, so its second end keeps 1. What is written stays written.
#guard historyOf [(1, false), (1, true)] = [none, none, some (false, 3), some (true, 1)]
#guard historyOf [(0, true), (0, false), (0, true)] = [some (true, 3), some (true, 1), none, none]
#guard fourEnds.map (settingIn readingSetting right [(0, false), (0, true), (1, true)]) = [3, 7, 3, 1]
-- An event that isn't in the history has the setting it would have with nothing written.
#guard settingIn readingSetting right [(0, false)] (0, true) = 1

-- What one pair's coin and number write: alone, the coin at a first end and its opposite at a second.
#guard fourEnds.map (fun event => written countOf fixedSetting (fun _ => none) event (true, 4)) = [true, false, true, false]
-- After a yes with setting 3 at pair 0's first end, the count is 5: agree with 4, differ with 5. The coin no longer matters.
#guard [(true, 4), (false, 4), (true, 5)].map
  (written countOf fixedSetting (writeGiven fixedSetting right (fun _ => none) (0, false)) (0, true)) = [true, true, false]
-- After a yes with setting 1 at its second end the count is the same 5.
#guard [(true, 4), (false, 4), (true, 5)].map
  (written countOf fixedSetting (writeGiven fixedSetting right (fun _ => none) (0, true)) (0, false)) = [true, true, false]

/-- Does pair p's coin and number give the right answers along this order? -/
private def fitsAlong (p : Fin 2) (order : List (End (Fin 2))) : Bool × Nat → Bool :=
  fits countOf fixedSetting right p (fun _ => none) order

-- Pair 0 needs the coin yes and a number below 5, and pair 1's events ask nothing of it.
#guard [(true, 4), (true, 5), (false, 4)].map (fitsAlong 0 [(1, false), (0, false), (1, true), (0, true)]) = [true, false, false]
-- Pair 1 needs the coin no and a number that isn't below 6. Second end first, the coin is still no, and the rest is the same.
#guard [(false, 6), (false, 5), (true, 6)].map (fitsAlong 1 [(1, false), (0, false), (1, true)]) = [true, false, false]
#guard [(false, 6), (false, 5), (true, 6)].map (fitsAlong 1 [(1, true), (1, false)]) = [true, false, false]
#guard fitsAlong 0 [(1, true)] (false, 9)

-- Which end of the pair comes first: yes for the second end, and no for the first end or for a pair that isn't there.
#guard firstEnd 1 [((0 : Fin 2), false), (1, true), (1, false)] = true
#guard firstEnd 0 [((1 : Fin 2), true), (0, false), (0, true)] = false
#guard firstEnd 0 [((1 : Fin 2), true)] = false

/-! ## Quantum theory's counts -/

#guard (pick true (3, 4), pick false (3, 4)) = ((3, 4), (-4, 3))
-- 3 + 8; 3·(−2) + 4; (−4) + 3·2; 8 + 3.
#guard [(true, true), (true, false), (false, true), (false, false)].map
  (fun both => amplitude both.1 both.2 (3, 4) (1, 2)) = [11, -2, 2, 11]
#guard (tied false false, tied false true, tied true false, tied true true) = (1, 0, 0, 1)
#guard (size (3, 4), size (-1, 2), size (0, -5)) = (25, 5, 25)
-- 121 + 4 = 25 · 5.
#guard (squared true true (3, 4) (1, 2), squared false true (3, 4) (1, 2)) = (121, 4)
-- In a box of 25 by 25: 121 · 1 · 5. In one of 50 by 50: 121 · 2 · 10.
#guard (quantumCount 25 (3, 4) (1, 2), quantumCount 50 (3, 4) (1, 2)) = (605, 2420)
-- 605 − 20. With (2, 1): 10 · 10 · 5 = 500, less 125.
#guard (balance 25 (3, 4) (1, 2), balance 25 (3, 4) (2, 1)) = (585, 375)
-- (0, 5) gives 500 − 125 with (1, 2) and 125 − 500 with (2, 1): 585 + 375 + 375 + 375, past twice 625.
#guard scoreCount 25 (3, 4) (0, 5) (1, 2) (2, 1) = 1710

/-! ## Three pairs, crossed -/

/-- The six ends of three pairs. -/
private def sixEnds : List (End (Fin 3)) := [(0, false), (1, false), (2, false), (0, true), (1, true), (2, true)]

-- Each first end is behind the other two pairs' second ends.
#guard sixEnds.map (fun x => sixEnds.filter fun y => decide (crossed x y)) =
  [[(1, true), (2, true)], [(0, true), (2, true)], [(0, true), (1, true)], [], [], []]
#guard straightOrder = sixEnds
-- In the turned order only pair 2 has its second end first.
#guard turnedOrder = [(0, false), (1, false), (2, true), (2, false), (0, true), (1, true)]
#guard [0, 1, 2].map (fun p : Fin 3 => firstEnd p turnedOrder) = [false, false, true]

/-- The settings when only pair p's first end has answered, and answered so. -/
private def wiredAfter (p : Fin 3) (yes : Bool) : List (Int × Int) := sixEnds.map fun event =>
  (wired (fun x => if x = (p, false) then some (yes, ⟨(1, 0), .head _⟩) else none) event).1

-- First ends read along (1, 0) or (1, 1). Pair 0's second end hears pair 1, pair 1's hears pair 2, and pair 2's hears pair 0.
#guard wiredAfter 1 true = [(1, 0), (1, 1), (1, 1), (12, 5), (12, -5), (12, -5)]
#guard wiredAfter 0 true = [(1, 0), (1, 1), (1, 1), (12, -5), (12, -5), (12, 5)]
#guard wiredAfter 1 false = [(1, 0), (1, 1), (1, 1), (12, -5), (12, -5), (12, -5)]
