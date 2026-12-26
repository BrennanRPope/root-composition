/-
  3.3.3.4.31 Do the axioms give two strands in one cell a turn?
  =============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_31__turn-for-each-two-strands/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A page says how many strands stand in a cell, and a tick turns the page by so many marks, `marks n` for n strands. The marks may be of any kind that adds and multiplies in any order. `rateAt` is how much one more strand adds: how fast the cell's clock turns. `turnForTwo` is how much that changes with each strand: what two strands get together beyond what each gets alone.

  1. `same_turns_for_two_if_and_only_if_marks_differ_by_own_zero`: two ticks have the same turns for two exactly when they differ by a zero of the cell's own that runs at one rate.
  2. `turn_for_two_is_one_for_all_if_and_only_if_pair_picks_add`: each two strands get one and the same turn exactly when two crowds put together get what each got and one such turn for each pick of one from either. With that turn nought: there is no turn for two exactly when the marks of crowds just add, as they do when meetings group.
  3. `turn_for_two_is_one_for_all_if_and_only_if_more_strands_only_run_zero`: it is also one for all exactly when strands standing by show in nothing but a zero of the cell's own that runs.
  4. `clock_with_two_rates_has_a_turn_for_two`: a clock of strands that can turn at two rates has a turn for some two strands.
  5. `turn_for_two_of_items_of_record`: one mark for each item of the strands' meeting on dial k gives a turn for two that is k at first and grows 1 + k times with each strand.
-/
import CausalComposition.Topics.Lean_3_3_3_4_30__WhatSetsAClocksRate

namespace TurnForEachTwoStrands

open CircleOp WhatSetsAClocksRate
open Lean.Grind (Semiring)
attribute [local instance] Semiring.natCast

variable {A : Type} [Lean.Grind.CommRing A]

/-- How many marks one more strand adds to the page's turn: how fast the cell's clock turns with so many strands there. -/
def rateAt (marks : Nat → A) (strands : Nat) : A := marks (strands + 1) - marks strands

/-- **The turn for two.** Two more strands together, less each of them alone, with so many strands standing by. -/
def turnForTwo (marks : Nat → A) (strands : Nat) : A := rateAt marks (strands + 1) - rateAt marks strands

/-- Two rules for the marks that differ by a zero of the cell's own: a turn once for all, and one that each strand brings along. -/
def DifferByOwnZero (marks others : Nat → A) : Prop := ∃ once each : A, ∀ strands : Nat, others strands = marks strands + (once + strands * each)

/-- **The turns for two are all that can be compared.** Plain words: a cell reads its strands against its own zero, and the zero may run. That adds the same turn for every strand. It changes no turn for two. And if two rules have the same turns for two, they differ by such a zero and by nothing else.

*Shape:* draw the marks over the count. Tilting the page and lifting it changes every height and no bend. -/
theorem same_turns_for_two_if_and_only_if_marks_differ_by_own_zero (marks others : Nat → A) :
    (∀ strands, turnForTwo others strands = turnForTwo marks strands) ↔ DifferByOwnZero marks others := by
  constructor
  · intro same
    have rates : ∀ strands, rateAt others strands = rateAt marks strands + (rateAt others 0 - rateAt marks 0) := fun strands => by
      induction strands with
      | zero => constructive_ring
      | succ strands known =>
        have step : rateAt others (strands + 1) = turnForTwo others strands + rateAt others strands := by show _ = rateAt others (strands + 1) - rateAt others strands + rateAt others strands; constructive_ring
        rw [step, same, known]; show rateAt marks (strands + 1) - rateAt marks strands + _ = _; constructive_ring
    refine ⟨others 0 - marks 0, rateAt others 0 - rateAt marks 0, fun strands => ?_⟩
    induction strands with
    | zero => rw [Semiring.natCast_zero]; constructive_ring
    | succ strands known =>
      have step : others (strands + 1) = rateAt others strands + others strands := by show _ = others (strands + 1) - others strands + others strands; constructive_ring
      rw [step, rates, known, Semiring.natCast_succ]; show marks (strands + 1) - marks strands + _ + _ = _; constructive_ring
  · rintro ⟨once, each, differ⟩ strands
    show others (strands + 1 + 1) - others (strands + 1) - (others (strands + 1) - others strands) = marks (strands + 1 + 1) - marks (strands + 1) - (marks (strands + 1) - marks strands)
    rw [differ, differ, differ, Semiring.natCast_succ, Semiring.natCast_succ]; constructive_ring

/-- If each two strands get the same turn, one more strand always adds one more such turn to the rate. -/
theorem rate_of_one_turn_for_two {marks : Nat → A} {turn : A} (one_for_all : ∀ strands, turnForTwo marks strands = turn) (strands : Nat) : rateAt marks strands = rateAt marks 0 + strands * turn := by
  induction strands with
  | zero => rw [Semiring.natCast_zero]; constructive_ring
  | succ strands known =>
    have step : rateAt marks (strands + 1) = turnForTwo marks strands + rateAt marks strands := by show _ = rateAt marks (strands + 1) - rateAt marks strands + rateAt marks strands; constructive_ring
    rw [step, one_for_all, known, Semiring.natCast_succ]; constructive_ring

/-- **One turn for each two is one turn for each pair pick.** Plain words: put two crowds into one cell. Each strand of the one can be picked with each strand of the other. The crowd's turn is what the two had, and one fixed turn for each such pick, whatever the crowds, exactly when each two strands get that one turn, whoever stands by. With the turn nought it says: there is no turn for two exactly when the turns of crowds just add.

*Shape:* two piles side by side, and between them the grid of pairs. Its squares are what is added, as in axiom 1's cross term. -/
theorem turn_for_two_is_one_for_all_if_and_only_if_pair_picks_add (marks : Nat → A) (turn : A) :
    (∀ strands, turnForTwo marks strands = turn) ↔ ∀ here come : Nat, marks (here + come) + marks 0 = marks here + marks come + here * come * turn := by
  constructor
  · intro one_for_all here come
    induction come with
    | zero => rw [Semiring.natCast_zero]; show marks here + marks 0 = _; constructive_ring
    | succ come known =>
      have more : ∀ n, marks (n + 1) = marks n + (rateAt marks 0 + n * turn) := fun n => by rw [← rate_of_one_turn_for_two one_for_all n]; show _ = marks n + (marks (n + 1) - marks n); constructive_ring
      show marks (here + come + 1) + marks 0 = _
      rw [more, more, Semiring.natCast_add, Semiring.natCast_succ, show marks (here + come) + (rateAt marks 0 + (here + come) * turn) + marks 0 = (marks (here + come) + marks 0) + (rateAt marks 0 + (here + come) * turn) by constructive_ring, known]
      constructive_ring
  · intro picks strands
    have two := picks strands 2
    have one := picks strands 1
    have alone := picks 1 1
    rw [Semiring.natCast_succ, Semiring.natCast_succ, Semiring.natCast_zero] at two
    rw [Semiring.natCast_succ, Semiring.natCast_zero] at one alone
    show marks (strands + 2) - marks (strands + 1) - (marks (strands + 1) - marks strands) = turn
    rw [show marks (strands + 2) - marks (strands + 1) - (marks (strands + 1) - marks strands) = (marks (strands + 2) + marks 0) - (marks (strands + 1) + marks 0) - (marks (strands + 1) + marks 0) + marks strands + marks 0 by constructive_ring, two, one,
      show marks strands + marks 2 + strands * (0 + 1 + 1) * turn - (marks strands + marks 1 + strands * (0 + 1) * turn) - (marks strands + marks 1 + strands * (0 + 1) * turn) + marks strands + marks 0 = (marks (1 + 1) + marks 0) - marks 1 - marks 1 by constructive_ring, alone]
    constructive_ring

/-- **Own motion, read on a clock made of strands.** Plain words: let more strands stand by in a cell. Say that this shows in nothing but a zero of the cell's own that runs: the clock moves, and all else is as before. That is so for any number standing by exactly when each two strands get one and the same turn. (One strand standing by is enough to ask for.)

*Shape:* slide along the curve of the marks. It looks the same from everywhere, up to a tilt, exactly when its bend is the same everywhere. -/
theorem turn_for_two_is_one_for_all_if_and_only_if_more_strands_only_run_zero (marks : Nat → A) :
    (∃ turn, ∀ strands, turnForTwo marks strands = turn) ↔ ∀ standing_by : Nat, DifferByOwnZero marks fun strands => marks (strands + standing_by) := by
  constructor
  · rintro ⟨turn, one_for_all⟩ standing_by
    refine (same_turns_for_two_if_and_only_if_marks_differ_by_own_zero marks _).1 fun strands => ?_
    show marks (strands + 1 + 1 + standing_by) - marks (strands + 1 + standing_by) - (marks (strands + 1 + standing_by) - marks (strands + standing_by)) = _
    rw [show strands + 1 + 1 + standing_by = strands + standing_by + 1 + 1 by rw [Nat.add_right_comm (strands + 1), Nat.add_right_comm strands], Nat.add_right_comm strands 1]
    exact (one_for_all (strands + standing_by)).trans (one_for_all strands).symm
  · intro only_runs
    have next := (same_turns_for_two_if_and_only_if_marks_differ_by_own_zero marks _).2 (only_runs 1)
    refine ⟨turnForTwo marks 0, fun strands => ?_⟩
    induction strands with
    | zero => rfl
    | succ strands known => exact (next strands).trans known

/-- **A clock that can turn at two rates has a turn for some two strands.** Plain words: a cell holds strands and nothing else, so its clock's rate goes by the count. If the rate with some count isn't the rate with none, then somewhere on the way two strands got a turn that they don't have alone. -/
theorem clock_with_two_rates_has_a_turn_for_two [DecidableEq A] {marks : Nat → A} {strands : Nat} (two_rates : rateAt marks strands ≠ rateAt marks 0) : ∃ fewer, fewer < strands ∧ turnForTwo marks fewer ≠ 0 := by
  induction strands with
  | zero => exact absurd rfl two_rates
  | succ strands known =>
    if nought : turnForTwo marks strands = 0 then
      have same : rateAt marks (strands + 1) = rateAt marks strands := by
        rw [show rateAt marks (strands + 1) = turnForTwo marks strands + rateAt marks strands by show _ = rateAt marks (strands + 1) - rateAt marks strands + rateAt marks strands; constructive_ring, nought]; constructive_ring
      have ⟨fewer, less, turned⟩ := known (same ▸ two_rates)
      exact ⟨fewer, Nat.lt_succ_of_lt less, turned⟩
    else exact ⟨strands, Nat.lt_succ_self strands, nought⟩

/-- How many pairs there are among so many strands: a newcomer makes one with each who is there. -/
def pairsAmong : Nat → Nat
  | 0 => 0
  | strands + 1 => pairsAmong strands + strands

/-- The turn that 3.3.3.4.30 puts in by hand (`pairTurn`) is one fixed turn for each pair. -/
theorem pairTurn_equal_one_turn_for_each_pair (turn : ComplexNumber A) (strands : Nat) : pairTurn turn strands = turn ^ pairsAmong strands := by
  induction strands with
  | zero => rfl
  | succ strands known => show turn ^ strands * pairTurn turn strands = turn ^ (pairsAmong strands + strands); rw [known, Semiring.pow_add]; exact Lean.Grind.CommSemiring.mul_comm _ _

/-! ## What a meeting's record would give -/

/-- **One mark for each item of the record.** Plain words: let n strands meet, one after the other, on dial k. The record has the strands, k items for each two, k·k for each three, and so on: `OwnZeroTick.dialMultiple k 1 n` of them. Give the page one turn for each item. Then two strands do get a turn, k of them. But the next two get 1 + k times as much, and so on: the turn for two grows with whoever stands by. On dial 0 there is none. -/
theorem turn_for_two_of_items_of_record (k turn : Int) (strands : Nat) : turnForTwo (fun n => OwnZeroTick.dialMultiple k 1 n * turn) strands = k * (1 + k) ^ strands * turn := by
  have lifted : ∀ n, 1 + k * OwnZeroTick.dialMultiple k 1 n = (1 + k) ^ n := fun n => by
    induction n with
    | zero => rw [Int.pow_zero]; show 1 + k * 0 = 1; rw [Int.mul_zero]; rfl
    | succ n known => rw [Int.pow_succ, ← known]; show 1 + k * (OwnZeroTick.dialMultiple k 1 n + 1 + k * OwnZeroTick.dialMultiple k 1 n * 1) = _; constructive_ring
  rw [← lifted strands]
  show (OwnZeroTick.dialMultiple k 1 strands + 1 + k * OwnZeroTick.dialMultiple k 1 strands * 1 + 1 + k * (OwnZeroTick.dialMultiple k 1 strands + 1 + k * OwnZeroTick.dialMultiple k 1 strands * 1) * 1) * turn - (OwnZeroTick.dialMultiple k 1 strands + 1 + k * OwnZeroTick.dialMultiple k 1 strands * 1) * turn -
    ((OwnZeroTick.dialMultiple k 1 strands + 1 + k * OwnZeroTick.dialMultiple k 1 strands * 1) * turn - OwnZeroTick.dialMultiple k 1 strands * turn) = _
  constructive_ring

end TurnForEachTwoStrands
