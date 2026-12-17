# Motion in moves: Newton's first two laws in Root Composition Language (Dec 14, 2026)

**Tree [9.2.5.6-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_6__Motion.lean`

## What this is

Newton's first law, the same law in every steadily moving frame, and the second law with unit mass, proved as chains
of the proof language's moves on every dial. Brennan, Dec 14, 2026 (call): "I'm curious if we can start working our
way up to maybe Newton's laws"; "If there are already proofs in our repo, then I think we should redo them as RCL";
"I don't want to have two different ways to prove the same thing." Status: working, rungs 1 to 4 of the ladder
below. Parent: [9.2.5 Proof moves](../README.md). Lean:
[`Lean_9_2_5_6__Motion.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_6__Motion.lean), core Lean
only, no `sorry`, no real numbers (it is one of the files the no-reals check covers, [docs/REAL-FREE.md](../../../../docs/REAL-FREE.md)).

## The picture

A body's readings at ticks 0, 1, 2, … are a run. A steady run is a climb up the helix: it has two fields, a start
and a step, and the reading at tick n is the start composed with n copies of the step. Like a table whose one
difference column (SQL's LAG) is the same on every row, the step is a field of the run, not something worked out
from it.

A run "feels the pull p" when, two ticks apart, its readings compose to the middle reading twice and p:
x₂ ∘ x₀ = x₁ ∘ x₁ ∘ p. On dial 0 that is x₂ − 2·x₁ + x₀ = p, the second difference. Written this way it needs no
undo, so it reads at every value, the wall 1 + k·a = 0 included.

Then the laws are short chains of moves:

| Rung | Law | Lean | Moves |
|---|---|---|---|
| 1 | A run's step is a field; a steady run is a climb of lines | `SteadyRun`, `position_succ`, `view_as_affine_map_position` | regroup; view as affine map, climb |
| 2 | Law 1: a steady run feels no pull, and a run that feels no pull is the steady run with its first step | `steady_run_is_pulled_by_zero`, `run_with_no_pull_is_steady` | the step field, regroup, swap; squash and collapse to cancel |
| 3 | Law 1 in every steadily moving frame: composing with a steady run keeps the pull, so a pull-free run stays pull-free | `pulled_in_steady_frame`, `position_compose`, `undo_run_undoes` | regroup, swap; climbs of a composite compose |
| 4 | Law 2 with unit mass: the pull is the second step, (x₂ ⊖ x₁) ⊖ (x₁ ⊖ x₀) = p; the two-entry tick feels its pull and has no time direction | `pull_is_second_step`, `tick_is_pulled`, `tick_reverses` | regroup, swap, squash, collapse |

Rung 3 covers the frame as a whole run, not only a fixed shift: seeing a run from a frame that moves steadily is
composing it with the frame's undo run, which is itself a steady run (`undo_run_undoes`), and composing with any
steady run leaves the pull as it was. That is Galileo's relativity for Newton's second law, on every dial.

## One proof per fact: the old proofs replaced

Three proofs on page [6.2.9.3.1.1](../../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/6_2_9_3_1_1__two-entries/README.md)
(`Lean_6_2_9_3_1_1__TwoEntries.lean`) did the same facts by `grind` on dial 0. They keep their names and statements,
so nothing that cites them changes, and their proofs now read the theorems here on dial 0 (where −y undoes y,
`undo_dial_zero`, and the tick is the momentum rule with no loss, `tick_dial_zero`):

| Old theorem (kept) | Now proved from |
|---|---|
| `verlet_undoes` | `tick_reverses` |
| `verlet_free_steady` | `pull_is_second_step` with no pull, `tick_is_pulled` |
| `second_difference_is_pull` | `pull_is_second_step`, `tick_is_pulled` |

On dial 0 the last step of each is plain arithmetic (`omega`), since reading a dial-0 composition is reading a sum.

Left as they are, with the reason:

- `steady_forces_verlet`, `verlet_keeps_step`, `verlet_reverses`, `verlet_fair` (same file, section E) are proved on
  any operation that groups, commutes and undoes every value, a wider setting than one dial; the moves work on a
  dial, so swapping them in would narrow those statements. They are the same ideas as `run_with_no_pull_is_steady`,
  `tick_reverses` and `pulled_in_steady_frame`, in another setting (neither statement implies the other: a dial need
  not undo every value, and an abstract operation is not a dial). Whether to keep both is Brennan's call.
- `galileo` and `speed_chain` on page 4.1.5 (the speed ruler) are a different fact: speeds add (and, at q ≠ 0,
  compose as Einstein's), read on the plane of a frame's clock and position. Rung 3 here is about pulls, not speeds.

## Candidate fields and moves, with use counts

Counted in this file and in `Lean_6_2_9_3_1_1__TwoEntries.lean` (Dec 14, 2026), proofs only, not their own
statements. None is promoted; the register (`Lean_9_2_5__MoveExamples.lean`) is not changed.

| Candidate | Kind | Lean | Uses | Notes |
|---|---|---|---|---|
| step | field | `SteadyRun.step` (with `start`) | 5 | checked first as a field, per the fields rule (Dec 13); `position_succ` is its reading |
| is pulled by | test | `IsPulledBy` | 3 | Störmer–Verlet, a second difference; written without undo |
| yield pull by second step | yield | `pull_is_second_step` | 2 | Law 2 with unit mass |
| yield tick feels its pull | yield | `tick_is_pulled` | 3 | the Verlet tick against its relation |
| cancel by undo | shortcut | `cancel_right_of_undo` | 2 | squash then collapse; Mathlib `IsUnit.mul_right_cancel`, so by the Mathlib rule it stays a shortcut, not a move |
| compose steady runs field by field | yield | `position_compose` | 1 | Mathlib's `mul_pow` is `wpow_compose` under it |

The moves already in the language that these proofs use: compose and the operation's rules (`compose_zero` 11,
`compose_assoc` 3, `compose_comm` 2, regroup and swap as `ac_rfl` 7), view as affine map 1, climb 1.

## The ladder above

5. Law 3 from meetings: the steps two cells give each other undo each other (`is_undo`). A hunch to test: on a dial
   k ≠ 0 the two pulls are circle inverses, not negatives.
6. Speed and acceleration as limits ("climbs like", a second-order version of the antiderivative move's hypothesis).
7. Time as the helix: the tick as a plane value, so the step is a turn.
8. Mass: unit mass is assumed here; a mass that isn't put in by hand is open (unproven, or from knots).

## Assumptions

- Values live in a commutative semiring on a dial k (rungs 1 to 4); the dial-0 readings need a commutative ring.
- Unit mass: the pull is the second step itself (Law 2 as F = a). Mass is not derived.
- Law 1's converse (`run_with_no_pull_is_steady`) assumes every reading of the run can be undone (no reading at the
  wall); the forward half and the pull relation need no undo.
- A tick is one step of axiom 6's two-entry tick (page 6.2.9.3.1.1); the run is discrete. Nothing here is a limit, so
  nothing is compared with continuous mechanics yet (rung 6).
- Nothing is checked numerically; everything is proved in Lean.

## Known vs new

- Known: Newton's first and second laws (Newton 1687); Galilean invariance of the second law; the Störmer–Verlet
  scheme and its time reversibility (Störmer 1907, Verlet 1967); the second difference as discrete acceleration. On
  dial 0 everything here is that known math.
- Reframing: the same statements on every dial of a ∘ₖ b = a + b + k·ab at once, written without undo, and a steady
  run as a climb of affine maps (the helix picture). On dial 1 the steady run is geometric growth and "no pull" is a
  constant ratio, so Law 1 there is a constant growth rate; that this is one statement with dial 0 is the
  composition's, and we know of no source that states Newton's laws this way. Novelty: reframing, unsure.
- Not claimed: anything about real masses, forces or motions. Labels: rungs 1 to 4 are derived (proved in Lean from
  the operation); unit mass is unproven (assumed).
