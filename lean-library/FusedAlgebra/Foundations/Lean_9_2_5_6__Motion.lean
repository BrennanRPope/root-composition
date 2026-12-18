/-
  FusedAlgebra.Foundations.Lean_9_2_5_6__Motion: Newton's first two laws in moves (tree 9.2.5.6)
  ================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_6__motion/README.md. Core Lean 4 only (no mathlib, no
  `sorry`), and no real numbers: every value is an element of a commutative semiring (or ring) on a dial k.

  Brennan, Dec 14, 2026 (call): "I'm curious if we can start working our way up to maybe Newton's laws";
  "If there are already proofs in our repo, then I think we should redo them as RCL"; "I don't want to have two
  different ways to prove the same thing." So the dial-0 forms on page 6.2.9.3.1.1 (`verlet_free_steady`,
  `second_difference_is_pull`, `verlet_undoes`) are now read off the theorems here, and keep their names there.

  The picture. A body's readings at ticks 0, 1, 2, … are a run. A steady run is a climb up the helix: a start and a
  step, and the reading at tick n is the start composed with n copies of the step (the move climb). The step is a
  field of the run, like a column in a table, and each row is the last row composed with it (SQL's LAG, read
  backwards). Then:

    1. `SteadyRun`, `SteadyRun.position`, `position_succ`, `view_as_affine_map_position`: a run's step as a field,
       and the run as a climb of lines.
    2. Law 1. `steady_run_is_pulled_by_zero`: a steady run feels no pull. `run_with_no_pull_is_steady`: a run that
       feels no pull is the steady run with its first step (given that each reading can be undone).
    3. Law 1 in every steadily moving frame. `position_compose`: steady runs compose field by field.
       `pulled_in_steady_frame`: seen from a steadily moving frame, a run feels the same pull, so with no pull it is
       steady there too (Galileo's relativity, on every dial).
    4. Law 2 with unit mass. `pull_is_second_step`: the pull is the second step, (x₂ ⊖ x₁) ⊖ (x₁ ⊖ x₀) = p, written
       in the operation; `tick_is_pulled`: the two-entry tick feels its pull; `tick_reverses`: it has no time
       direction.

  "Pulled by p" is written without undo, x₂ ∘ x₀ = x₁ ∘ x₁ ∘ p, so it reads on every dial, also at values that have
  no undo (the wall 1 + k·a = 0). Undo enters only where a reading is cancelled.

  Mass and Law 3 are not here: unit mass is assumed (the pull is the second step itself), and action and reaction is
  rung 5 of the page's ladder.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Motion

open CircleOp SlopeIntercept Lean.Grind

/-! ## 1. A run's step as a field -/

/-- **Steady run** (fields `start`, `step`).
    Plain words: A body that moves the same amount every tick. You only need two numbers to know all of it: where it
    starts and how far it goes each tick.
    Formal: a pair (start, step); its reading at tick n is start ∘ₖ step^(∘ₖ n) (`SteadyRun.position`).
    Standard terms: uniform motion (physics); an arithmetic progression on dial 0, a geometric one on dial 1
    (mathematics); a table with a constant LAG difference (SQL); a linear tween (animation). -/
structure SteadyRun (R : Type) where
  start : R
  step : R

section Semiring
variable {R : Type} [CommSemiring R]

/-- The reading at tick n: the start composed with n copies of the step (the move climb). -/
def SteadyRun.position (k : R) (r : SteadyRun R) (n : Nat) : R := circK k r.start (wpow k r.step n)

/-- At tick 0 a steady run reads its start (collapse: no steps yet). -/
theorem position_zero (k : R) (r : SteadyRun R) : r.position k 0 = r.start := by
  unfold SteadyRun.position; simp only [wpow]; rw [CircleOp.circK_zero]

/-- **The step as a field.** Each reading is the last one composed with the step, so the step is the run's one
    difference column (regroup). -/
theorem position_succ (k : R) (r : SteadyRun R) (n : Nat) :
    r.position k (n + 1) = circK k (r.position k n) r.step := by
  unfold SteadyRun.position; simp only [wpow]; rw [CircleOp.circK_assoc]

/-- **A steady run is a climb of lines**: its line at tick n is the start's line followed by the step's line applied n
    times (view as affine map, then climb). -/
theorem view_as_affine_map_position (k : R) (r : SteadyRun R) (n : Nat) :
    view_as_affine_map k (r.position k n)
      = view_as_affine_map k r.start ⊚ Aff.iter (view_as_affine_map k r.step) n := by
  unfold SteadyRun.position
  rw [view_as_affine_map_compose, yield_affine_map_of_composition_power_equal_iterated_affine_map]

/-! ## 2. Law 1: no pull, steady run -/

/-- **is pulled by**: the run x feels the pull p. Read without undo: x(n+2) ∘ x(n) = x(n+1) ∘ x(n+1) ∘ p(n+1).
    Plain words: Two ticks apart, the readings combine to the middle reading twice, plus whatever pulled the body.
    Formal: the second difference of x in the operation is p; on dial 0, x(n+2) − 2·x(n+1) + x(n) = p(n+1).
    Standard terms: Newton's second law with unit mass, discretized (physics); the Störmer–Verlet scheme (numerical
    analysis); a second difference, a discrete acceleration (mathematics); a second-order recurrence (computer
    science). -/
def IsPulledBy (k : R) (x p : Nat → R) : Prop :=
  ∀ n, circK k (x (n + 2)) (x n) = circK k (circK k (x (n + 1)) (x (n + 1))) (p (n + 1))

/-- **Law 1, first half: a steady run feels no pull.** Two steps on from x(n), composed with x(n), is one step on,
    twice (the step field, then regroup and swap). -/
theorem steady_run_is_pulled_by_zero (k : R) (r : SteadyRun R) :
    IsPulledBy k (r.position k) (fun _ => 0) := by
  intro n
  rw [CircleOp.circK_zero, position_succ, position_succ]
  constructive_ac

/-- Cancelling a reading that can be undone (squash, then collapse).
    Mathlib: `IsUnit.mul_right_cancel`. -/
theorem cancel_right_of_undo {k a b c u : R} (hu : circK k c u = 0) (h : circK k a c = circK k b c) : a = b := by
  rw [← CircleOp.circK_zero k a, ← hu, ← CircleOp.circK_assoc, h, CircleOp.circK_assoc, hu, CircleOp.circK_zero]

/-- **Law 1: a run that feels no pull is steady.** If x feels no pull and each reading can be undone, x is the steady
    run with start x(0) and step s, where x(1) = x(0) ∘ s. Proof: both runs feel no pull and agree at ticks 0 and 1;
    each next reading is fixed by cancelling the reading two ticks back. -/
theorem run_with_no_pull_is_steady {k s : R} {x : Nat → R} (hx : IsPulledBy k x (fun _ => 0))
    (hu : ∀ n, ∃ u, circK k (x n) u = 0) (h1 : x 1 = circK k (x 0) s) :
    ∀ n, x n = (SteadyRun.mk (x 0) s).position k n := by
  let r : SteadyRun R := ⟨x 0, s⟩
  have two : ∀ n, x n = r.position k n ∧ x (n + 1) = r.position k (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨(position_zero k r).symm, ?_⟩
      rw [h1, position_succ, position_zero]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨u, hu'⟩ := hu n
      apply cancel_right_of_undo hu'
      have hr := steady_run_is_pulled_by_zero k r n
      simp only at hr
      rw [hx n, ih.1, ih.2, hr]
  intro n; exact (two n).1

/-! ## 3. Law 1 in every steadily moving frame -/

/-- Climbs of a composite compose: n copies of a ∘ b is n copies of a composed with n copies of b (regroup, swap).
    Mathlib: `mul_pow`. -/
theorem wpow_compose (k a b : R) (n : Nat) : wpow k (circK k a b) n = circK k (wpow k a n) (wpow k b n) := by
  induction n with
  | zero => simp only [wpow]; rw [CircleOp.circK_zero]
  | succ n ih => simp only [wpow]; rw [ih]; constructive_ac

/-- Two steady runs composed, field by field: starts composed, steps composed. -/
def SteadyRun.compose (k : R) (r q : SteadyRun R) : SteadyRun R := ⟨circK k r.start q.start, circK k r.step q.step⟩

/-- **Steady runs compose field by field**: composing two steady runs tick by tick is the steady run of the composed
    fields. Plain words: a body moving steadily, seen by an observer moving steadily, still moves steadily, and its
    step is the two steps combined. -/
theorem position_compose (k : R) (r q : SteadyRun R) (n : Nat) :
    (r.compose k q).position k n = circK k (r.position k n) (q.position k n) := by
  unfold SteadyRun.position SteadyRun.compose
  simp only
  rw [wpow_compose]; constructive_ac

/-- The undo of a steady run is a steady run: undo the start and undo the step, and the two runs compose to 0 at every
    tick. So seeing a run from a steadily moving frame (composing with the frame's undo) is composing with a steady
    run. -/
theorem undo_run_undoes (k : R) (r : SteadyRun R) {u v : R} (hu : circK k r.start u = 0)
    (hv : circK k r.step v = 0) (n : Nat) : circK k (r.position k n) ((SteadyRun.mk u v).position k n) = 0 := by
  rw [← position_compose]
  unfold SteadyRun.position SteadyRun.compose
  simp only
  rw [hu, hv]
  induction n with
  | zero => simp only [wpow]; rw [CircleOp.circK_zero]
  | succ n ih => simp only [wpow]; rw [CircleOp.circK_zero]; exact ih

/-- **The pull is the same in every steadily moving frame.** If x feels the pull p, then x composed tick by tick with
    any steady run f feels the same pull p. With p = 0 this is Law 1 in every steadily moving frame; with f the undo
    run of a frame (`undo_run_undoes`) it is the run seen from that frame.
    Standard terms: Galilean invariance of Newton's second law (physics); a steady run is a solution of the
    homogeneous recurrence, and adding one keeps the forcing (mathematics). -/
theorem pulled_in_steady_frame {k : R} {x p : Nat → R} (hx : IsPulledBy k x p) (f : SteadyRun R) :
    IsPulledBy k (fun n => circK k (x n) (f.position k n)) p := by
  intro n
  have hf := steady_run_is_pulled_by_zero k f n
  simp only at hf ⊢
  rw [CircleOp.circK_zero] at hf
  calc circK k (circK k (x (n + 2)) (f.position k (n + 2))) (circK k (x n) (f.position k n))
      = circK k (circK k (x (n + 2)) (x n)) (circK k (f.position k (n + 2)) (f.position k n)) := by constructive_ac
    _ = circK k (circK k (circK k (x (n + 1)) (x (n + 1))) (p (n + 1)))
          (circK k (f.position k (n + 1)) (f.position k (n + 1))) := by rw [hx n, hf]
    _ = circK k (circK k (circK k (x (n + 1)) (f.position k (n + 1)))
          (circK k (x (n + 1)) (f.position k (n + 1)))) (p (n + 1)) := by constructive_ac

/-! ## 4. Law 2 with unit mass: the pull is the second step -/

/-- **The two-entry tick** with pull f: from the last reading y and the one before, y' (with undo u'), the next
    reading is y ∘ (y ⊖ y') ∘ f = y ∘ y ∘ u' ∘ f. Standard terms: the Störmer–Verlet step (numerical analysis);
    axiom 6's tick (page 6.2.9.3.1.1). -/
def tick (k y u' f : R) : R := circK k (circK k (circK k y y) u') f

/-- **The tick feels its pull**: the tick's reading composed with y' is y ∘ y ∘ f (regroup, swap, squash, collapse). -/
theorem tick_is_pulled {k y y' u' f : R} (hu : circK k y' u' = 0) :
    circK k (tick k y u' f) y' = circK k (circK k y y) f := by
  unfold tick
  calc circK k (circK k (circK k (circK k y y) u') f) y'
      = circK k (circK k (circK k y y) f) (circK k y' u') := by constructive_ac
    _ = circK k (circK k y y) f := by rw [hu, CircleOp.circK_zero]

/-- **Law 2 with unit mass: the pull is the second step.** If three readings x₀, x₁, x₂ feel the pull p
    (x₂ ∘ x₀ = x₁ ∘ x₁ ∘ p, one tick of `IsPulledBy`) and u undoes x₁, then p = x₂ ∘ x₀ ∘ u ∘ u, which is
    (x₂ ⊖ x₁) ⊖ (x₁ ⊖ x₀) in the operation (regroup, swap, squash, collapse). On dial 0 it reads p = x₂ − 2·x₁ + x₀.
    For a run, apply it to `hx n` for `hx : IsPulledBy k x p`. -/
theorem pull_is_second_step {k x₀ x₁ x₂ p u : R} (hx : circK k x₂ x₀ = circK k (circK k x₁ x₁) p)
    (hu : circK k x₁ u = 0) : p = circK k (circK k (circK k x₂ x₀) u) u := by
  rw [hx]
  calc p
      = circK k (circK k (circK k x₁ u) (circK k x₁ u)) p := by
        rw [hu, CircleOp.circK_zero, CircleOp.circK_comm, CircleOp.circK_zero]
    _ = circK k (circK k (circK k (circK k x₁ x₁) p) u) u := by constructive_ac

/-- **The tick has no time direction**: run it forward from (y', y) to m, then from (y, m) with the same pull, and it
    returns y'. Both y' and the second tick, composed with m, are y ∘ y ∘ f (`tick_is_pulled` twice); cancel m. -/
theorem tick_reverses {k y y' u' u f : R} (hu' : circK k y' u' = 0) (hu : circK k (tick k y u' f) u = 0) :
    tick k y u f = y' := by
  apply cancel_right_of_undo hu
  rw [tick_is_pulled hu, ← tick_is_pulled hu', CircleOp.circK_comm]

end Semiring

/-! ## Dial 0: the readings with plus and minus -/

section Ring
variable {R : Type} [CommRing R]

/-- On dial 0 the tick is y + (y − y') + f, the momentum rule with no loss (page 6.2.9.3.1.1). -/
theorem tick_dial_zero (y y' f : R) : tick 0 y (-y') f = y + (y - y') + f := by
  unfold tick; simp only [circK_weight_zero]; constructive_ring

/-- On dial 0, −y' undoes y'. -/
theorem undo_dial_zero (y' : R) : circK 0 y' (-y') = 0 := by
  rw [circK_weight_zero]; constructive_ring

end Ring

end Moves.Motion
