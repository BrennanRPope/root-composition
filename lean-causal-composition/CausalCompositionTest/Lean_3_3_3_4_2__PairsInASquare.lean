/-
  Tests of Lean_3_3_3_4_2__PairsInASquare: rules that look at the far setting, two pairs wired in a square, and a log of pairs.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_2__PairsInASquare

open PairsInASquare

/-! ## Rules that look at the far setting -/

/-- When the start says so, A's value turns over with B's setting. B writes its own setting. -/
private def turnedHere : PairRule Bool := fun start a b => (a ^^ (start && b), b)

/-- The same with the ends exchanged. -/
private def turnedThere : PairRule Bool := fun start a b => (a, b ^^ (start && a))

example : ALooks turnedHere := ⟨true, false, by decide⟩
example : ¬ BLooks turnedHere := fun ⟨start, b, moves⟩ => by revert start b; decide
example : BLooks turnedThere := ⟨true, false, by decide⟩
example : ¬ ALooks turnedThere := fun ⟨start, a, moves⟩ => by revert start a; decide

/-! ## Two pairs in a square -/

/-- The answers (x, y) that fit, with A's setting on the first pair yes and B's on the second no. -/
private def answersOf (f g : Bool → Bool) (start start' : Bool) : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)].filter fun answer =>
    @decide (Answer turnedHere turnedThere start start' true false f g answer.1 answer.2) (inferInstanceAs (Decidable (_ ∧ _)))

-- A writes the opposite of g y, and B writes f x. Copied both ways, x would be its own opposite. With g turned round x is y, and y is x.
#guard answersOf id id true true = []
#guard answersOf id not true true = [(false, false), (true, true)]
-- With g always yes A writes no, and B then no or yes.
#guard answersOf id (fun _ => true) true true = [(false, false)]
#guard answersOf not (fun _ => true) true true = [(false, true)]
-- When a start looks at nothing, that end writes its own setting: A yes, and then B no; or B no, and then A the opposite of yes.
#guard answersOf not not false true = [(true, false)]
#guard answersOf not not true false = [(false, false)]

/-! ## A log of pairs -/

/-- Pair 0 agrees when the first setting is below the second, and pair 1 when it isn't. The settings are 3 and 4 at the first ends. The
second end of pair 0 has 5 after a yes at pair 1's first end and otherwise 2, and the second end of pair 1 has two more than the
setting at pair 0's first end, or 1 before that is written. -/
private def twoPairs : Pairs (Fin 2 × Bool) (Fin 2) Nat (Fin 2 → Bool) where
  pair := Prod.fst
  side := Prod.snd
  partner event := (event.1, !event.2)
  partner_partner _ := by simp only [Bool.not_not]
  pair_partner _ := rfl
  side_partner _ := rfl
  only_two x y := by obtain ⟨p, a⟩ := x; obtain ⟨q, b⟩ := y; revert p a q b; decide
  coin start := start
  agree _ p a b := decide (a < b) ^^ decide (p = 1)
  flip p start q := if q = p then !start q else start q
  coin_flip _ _ _ := rfl
  agree_flip _ _ := rfl
  setting record event := match event with
    | (0, false) => 3
    | (1, false) => 4
    | (0, true) => if (record (1, false)).map Prod.fst = some true then 5 else 2
    | (1, true) => ((record (0, false)).map fun entry => entry.2 + 2).getD 1

/-- The coins of the two pairs. -/
private def coinPair (zero one : Bool) : Fin 2 → Bool := fun p => if p = 0 then zero else one

/-- The four events, pair 0 first and first ends first. -/
private def events : List (Fin 2 × Bool) := [(0, false), (0, true), (1, false), (1, true)]

-- At a first end the own setting comes first, and at a second end the partner's: 3 < 4, but not 4 < 3. Pair 1 the other way round.
#guard events.map (fun event => twoPairs.agrees (coinPair true true) event 3 4) = [true, false, false, true]

#guard keep none (true, 3) = some (true, 3)
#guard keep (some (false, 7)) (true, 3) = some (false, 7)

/-- What is written at each of the four events. -/
private def writtenBy (order : List (Fin 2 × Bool)) : List (Option (Bool × Nat)) := events.map (twoPairs.run (coinPair true false) order)

#guard writtenBy [] = [none, none, none, none]
-- A second end that comes first writes the opposite of its coin.
#guard writtenBy [(0, true)] = [none, some (false, 2), none, none]
-- First ends first: yes and no, the coins. Then 3 < 2 fails, so pair 0 differs; and 4 < 5, so pair 1 differs too.
#guard writtenBy [(0, false), (1, false), (0, true), (1, true)] = [some (true, 3), some (false, 2), some (false, 4), some (true, 5)]
-- Second ends first: the opposites of the coins, with settings 1 and 2. Then 4 < 1 fails, so pair 1 agrees; and 3 < 2 fails, so
-- pair 0 differs.
#guard writtenBy [(1, true), (0, true), (1, false), (0, false)] = [some (true, 3), some (false, 2), some (true, 4), some (true, 1)]
-- Pair 1 done before pair 0's second end: its first end's yes makes that setting 5, and 3 < 5 agrees.
#guard writtenBy [(1, true), (1, false), (0, false), (0, true)] = [some (true, 3), some (true, 5), some (true, 4), some (true, 1)]
-- What is written stays, though the setting would now be 5.
#guard writtenBy [(1, true), (0, false), (1, true)] = [some (true, 3), none, none, some (true, 1)]

-- Of three starts, two have a yes for pair 0 and one for pair 1. An event that isn't in the order is never written.
#guard twoPairs.table [coinPair true true, coinPair true false, coinPair false false] [(0, false), (1, false)]
  (fun record => (record (0, false)).map Prod.fst = some true) = 2
#guard twoPairs.table [coinPair true true, coinPair true false, coinPair false false] [(0, false), (1, false)]
  (fun record => (record (1, false)).map Prod.fst = some true) = 1
#guard twoPairs.table [coinPair true true] [(0, false)] (fun record => (record (1, false)).isSome) = 0

/-! ## What the settings may read -/

/-- Each second end has the other pair's first end behind it. -/
private abbrev Behind (x y : Fin 2 × Bool) : Prop := x.2 = false ∧ y.2 = true ∧ x.1 ≠ y.1

example : twoPairs.Local Behind := fun record record' event same => match event with
  | (0, false) | (1, false) => rfl
  | (0, true) => by
    show (if (record (1, false)).map Prod.fst = some true then 5 else 2) = _; rw [same (1, false) ⟨rfl, rfl, by decide⟩]; rfl
  | (1, true) => by
    show ((record (0, false)).map fun entry => entry.2 + 2).getD 1 = _; rw [same (0, false) ⟨rfl, rfl, by decide⟩]; rfl
-- With nothing behind anything a setting may not look at the record, and pair 1's second end does.
example : ¬ twoPairs.Local fun _ _ => False := fun local_ =>
  absurd (local_ (fun _ => none) (fun _ => some (true, 8)) (1, true) fun _ no => no.elim) (by decide)

-- Ties on top: pair 0's first end leads, so it comes before its partner. Pair 1's tie has no direction here.
#guard events.map (fun x => events.filter fun y =>
    @decide (WithTies twoPairs Behind (fun event => decide (event = (0, false))) x y) (inferInstanceAs (Decidable (_ ∨ _)))) =
  [[(0, true), (1, true)], [], [(0, true)], []]
