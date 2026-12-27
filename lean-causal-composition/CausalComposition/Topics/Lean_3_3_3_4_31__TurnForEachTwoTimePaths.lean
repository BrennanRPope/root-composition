/-
  3.3.3.4.31 Do the axioms give two paths in one cell a turn?
  =============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_31__turn-for-each-two-paths/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A page says how many paths run through a cell, and a tick turns the page by so many marks, `marks n` for n paths. The marks may be of any kind that adds and multiplies in any order. `rateAt` is how much one more path adds: how fast the cell's clock turns. `turnForTwo` is how much that changes with each path: what two paths get together beyond what each gets alone.

  1. `same_turns_for_two_if_and_only_if_marks_differ_by_own_zero`: two ticks have the same turns for two exactly when they differ by a zero of the cell's own that runs at one rate.
  2. `turn_for_two_is_one_for_all_if_and_only_if_pair_picks_add`: each two paths get one and the same turn exactly when two crowds put together get what each got and one such turn for each pick of one from either. With that turn nought: there is no turn for two exactly when the marks of crowds just add, as they do when meetings group.
  3. `turn_for_two_is_one_for_all_if_and_only_if_more_time_paths_only_run_zero`: it is also one for all exactly when paths standing by show in nothing but a zero of the cell's own that runs.
  4. `clock_with_two_rates_has_a_turn_for_two`: a clock of paths that can turn at two rates has a turn for some two paths.
  5. `turn_for_two_of_items_of_record`: one mark for each item of the paths' meeting on dial k gives a turn for two that is k at first and grows 1 + k times with each path.
-/
import CausalComposition.Topics.Lean_3_3_3_4_30__WhatSetsAClocksRate

namespace TurnForEachTwoTimePaths

open CircleOp WhatSetsAClocksRate
open Lean.Grind (Semiring)
attribute [local instance] Semiring.natCast

variable {A : Type} [Lean.Grind.CommRing A]

/-- How many marks one more path adds to the page's turn: how fast the cell's clock turns with so many paths there. -/
def rateAt (marks : Nat → A) (paths : Nat) : A := marks (paths + 1) - marks paths

/-- **The turn for two.** Two more paths together, less each of them alone, with so many paths standing by. -/
def turnForTwo (marks : Nat → A) (paths : Nat) : A := rateAt marks (paths + 1) - rateAt marks paths

/-- Two rules for the marks that differ by a zero of the cell's own: a turn once for all, and one that each path brings along. -/
def DifferByOwnZero (marks others : Nat → A) : Prop := ∃ once each : A, ∀ paths : Nat, others paths = marks paths + (once + paths * each)

/-- **The turns for two are all that can be compared.** Plain words: a cell reads its paths against its own zero, and the zero may run. That adds the same turn for every path. It changes no turn for two. And if two rules have the same turns for two, they differ by such a zero and by nothing else.

*Shape:* draw the marks over the count. Tilting the page and lifting it changes every height and no bend. -/
theorem same_turns_for_two_if_and_only_if_marks_differ_by_own_zero (marks others : Nat → A) :
    (∀ paths, turnForTwo others paths = turnForTwo marks paths) ↔ DifferByOwnZero marks others := by
  constructor
  · intro same
    have rates : ∀ paths, rateAt others paths = rateAt marks paths + (rateAt others 0 - rateAt marks 0) := fun paths => by
      induction paths with
      | zero => constructive_ring
      | succ paths known =>
        have step : rateAt others (paths + 1) = turnForTwo others paths + rateAt others paths := by show _ = rateAt others (paths + 1) - rateAt others paths + rateAt others paths; constructive_ring
        rw [step, same, known]; show rateAt marks (paths + 1) - rateAt marks paths + _ = _; constructive_ring
    refine ⟨others 0 - marks 0, rateAt others 0 - rateAt marks 0, fun paths => ?_⟩
    induction paths with
    | zero => rw [Semiring.natCast_zero]; constructive_ring
    | succ paths known =>
      have step : others (paths + 1) = rateAt others paths + others paths := by show _ = others (paths + 1) - others paths + others paths; constructive_ring
      rw [step, rates, known, Semiring.natCast_succ]; show marks (paths + 1) - marks paths + _ + _ = _; constructive_ring
  · rintro ⟨once, each, differ⟩ paths
    show others (paths + 1 + 1) - others (paths + 1) - (others (paths + 1) - others paths) = marks (paths + 1 + 1) - marks (paths + 1) - (marks (paths + 1) - marks paths)
    rw [differ, differ, differ, Semiring.natCast_succ, Semiring.natCast_succ]; constructive_ring

/-- If each two paths get the same turn, one more path always adds one more such turn to the rate. -/
theorem rateAt_eq_add_mul {marks : Nat → A} {turn : A} (one_for_all : ∀ paths, turnForTwo marks paths = turn) (paths : Nat) : rateAt marks paths = rateAt marks 0 + paths * turn := by
  induction paths with
  | zero => rw [Semiring.natCast_zero]; constructive_ring
  | succ paths known =>
    have step : rateAt marks (paths + 1) = turnForTwo marks paths + rateAt marks paths := by show _ = rateAt marks (paths + 1) - rateAt marks paths + rateAt marks paths; constructive_ring
    rw [step, one_for_all, known, Semiring.natCast_succ]; constructive_ring

/-- **One turn for each two is one turn for each pair pick.** Plain words: put two crowds into one cell. Each path of the one can be picked with each path of the other. The crowd's turn is what the two had, and one fixed turn for each such pick, whatever the crowds, exactly when each two paths get that one turn, whoever stands by. With the turn nought it says: there is no turn for two exactly when the turns of crowds just add.

*Shape:* two piles side by side, and between them the grid of pairs. Its squares are what is added, as in axiom 1's cross term. -/
theorem turn_for_two_is_one_for_all_if_and_only_if_pair_picks_add (marks : Nat → A) (turn : A) :
    (∀ paths, turnForTwo marks paths = turn) ↔ ∀ here come : Nat, marks (here + come) + marks 0 = marks here + marks come + here * come * turn := by
  constructor
  · intro one_for_all here come
    induction come with
    | zero => rw [Semiring.natCast_zero]; show marks here + marks 0 = _; constructive_ring
    | succ come known =>
      have more : ∀ n, marks (n + 1) = marks n + (rateAt marks 0 + n * turn) := fun n => by rw [← rateAt_eq_add_mul one_for_all n]; show _ = marks n + (marks (n + 1) - marks n); constructive_ring
      show marks (here + come + 1) + marks 0 = _
      rw [more, more, Semiring.natCast_add, Semiring.natCast_succ, show marks (here + come) + (rateAt marks 0 + (here + come) * turn) + marks 0 = (marks (here + come) + marks 0) + (rateAt marks 0 + (here + come) * turn) by constructive_ring, known]
      constructive_ring
  · intro picks paths
    have two := picks paths 2
    have one := picks paths 1
    have alone := picks 1 1
    rw [Semiring.natCast_succ, Semiring.natCast_succ, Semiring.natCast_zero] at two
    rw [Semiring.natCast_succ, Semiring.natCast_zero] at one alone
    show marks (paths + 2) - marks (paths + 1) - (marks (paths + 1) - marks paths) = turn
    rw [show marks (paths + 2) - marks (paths + 1) - (marks (paths + 1) - marks paths) = (marks (paths + 2) + marks 0) - (marks (paths + 1) + marks 0) - (marks (paths + 1) + marks 0) + marks paths + marks 0 by constructive_ring, two, one,
      show marks paths + marks 2 + paths * (0 + 1 + 1) * turn - (marks paths + marks 1 + paths * (0 + 1) * turn) - (marks paths + marks 1 + paths * (0 + 1) * turn) + marks paths + marks 0 = (marks (1 + 1) + marks 0) - marks 1 - marks 1 by constructive_ring, alone]
    constructive_ring

/-- **Own motion, read on a clock made of paths.** Plain words: let more paths stand by in a cell. Say that this shows in nothing but a zero of the cell's own that runs: the clock moves, and all else is as before. That is so for any number standing by exactly when each two paths get one and the same turn. (One path standing by is enough to ask for.)

*Shape:* slide along the curve of the marks. It looks the same from everywhere, up to a tilt, exactly when its bend is the same everywhere. -/
theorem turn_for_two_is_one_for_all_if_and_only_if_more_time_paths_only_run_zero (marks : Nat → A) :
    (∃ turn, ∀ paths, turnForTwo marks paths = turn) ↔ ∀ standing_by : Nat, DifferByOwnZero marks fun paths => marks (paths + standing_by) := by
  constructor
  · rintro ⟨turn, one_for_all⟩ standing_by
    refine (same_turns_for_two_if_and_only_if_marks_differ_by_own_zero marks _).1 fun paths => ?_
    show marks (paths + 1 + 1 + standing_by) - marks (paths + 1 + standing_by) - (marks (paths + 1 + standing_by) - marks (paths + standing_by)) = _
    rw [show paths + 1 + 1 + standing_by = paths + standing_by + 1 + 1 by rw [Nat.add_right_comm (paths + 1), Nat.add_right_comm paths], Nat.add_right_comm paths 1]
    exact (one_for_all (paths + standing_by)).trans (one_for_all paths).symm
  · intro only_runs
    have next := (same_turns_for_two_if_and_only_if_marks_differ_by_own_zero marks _).2 (only_runs 1)
    refine ⟨turnForTwo marks 0, fun paths => ?_⟩
    induction paths with
    | zero => rfl
    | succ paths known => exact (next paths).trans known

/-- **A clock that can turn at two rates has a turn for some two paths.** Plain words: a cell holds paths and nothing else, so its clock's rate goes by the count. If the rate with some count isn't the rate with none, then somewhere on the way two paths got a turn that they don't have alone. -/
theorem clock_with_two_rates_has_a_turn_for_two [DecidableEq A] {marks : Nat → A} {paths : Nat} (rates_differ : rateAt marks paths ≠ rateAt marks 0) : ∃ fewer, fewer < paths ∧ turnForTwo marks fewer ≠ 0 := by
  induction paths with
  | zero => exact absurd rfl rates_differ
  | succ paths known =>
    if nought : turnForTwo marks paths = 0 then
      have same : rateAt marks (paths + 1) = rateAt marks paths := by
        rw [show rateAt marks (paths + 1) = turnForTwo marks paths + rateAt marks paths by show _ = rateAt marks (paths + 1) - rateAt marks paths + rateAt marks paths; constructive_ring, nought]; constructive_ring
      have ⟨fewer, less, turned⟩ := known (same ▸ rates_differ)
      exact ⟨fewer, Nat.lt_succ_of_lt less, turned⟩
    else exact ⟨paths, Nat.lt_succ_self paths, nought⟩

/-- How many pairs there are among so many paths: a newcomer makes one with each who is there. -/
def pairsAmong : Nat → Nat
  | 0 => 0
  | paths + 1 => pairsAmong paths + paths

/-- The turn that 3.3.3.4.30 puts in by hand (`pairTurn`) is one fixed turn for each pair. -/
theorem pairTurn_equal_one_turn_for_each_pair (turn : ComplexNumber A) (paths : Nat) : pairTurn turn paths = turn ^ pairsAmong paths := by
  induction paths with
  | zero => rfl
  | succ paths known => show turn ^ paths * pairTurn turn paths = turn ^ (pairsAmong paths + paths); rw [known, Semiring.pow_add]; exact Lean.Grind.CommSemiring.mul_comm _ _

/-! ## What a meeting's record would give -/

/-- **One mark for each item of the record.** Plain words: let n paths meet, one after the other, on dial k. The record has the paths, k items for each two, k·k for each three, and so on: `OwnZeroTick.dialMultiple k 1 n` of them. Give the page one turn for each item. Then two paths do get a turn, k of them. But the next two get 1 + k times as much, and so on: the turn for two grows with whoever stands by. On dial 0 there is none. -/
theorem turn_for_two_of_items_of_record (k turn : Int) (paths : Nat) : turnForTwo (fun n => OwnZeroTick.dialMultiple k 1 n * turn) paths = k * (1 + k) ^ paths * turn := by
  have lifted : ∀ n, 1 + k * OwnZeroTick.dialMultiple k 1 n = (1 + k) ^ n := fun n => by
    induction n with
    | zero => rw [Int.pow_zero]; show 1 + k * 0 = 1; rw [Int.mul_zero]; rfl
    | succ n known => rw [Int.pow_succ, ← known]; show 1 + k * (OwnZeroTick.dialMultiple k 1 n + 1 + k * OwnZeroTick.dialMultiple k 1 n * 1) = _; constructive_ring
  rw [← lifted paths]
  show (OwnZeroTick.dialMultiple k 1 paths + 1 + k * OwnZeroTick.dialMultiple k 1 paths * 1 + 1 + k * (OwnZeroTick.dialMultiple k 1 paths + 1 + k * OwnZeroTick.dialMultiple k 1 paths * 1) * 1) * turn - (OwnZeroTick.dialMultiple k 1 paths + 1 + k * OwnZeroTick.dialMultiple k 1 paths * 1) * turn -
    ((OwnZeroTick.dialMultiple k 1 paths + 1 + k * OwnZeroTick.dialMultiple k 1 paths * 1) * turn - OwnZeroTick.dialMultiple k 1 paths * turn) = _
  constructive_ring

end TurnForEachTwoTimePaths
