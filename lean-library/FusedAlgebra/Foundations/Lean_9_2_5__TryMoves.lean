/-
  FusedAlgebra.Foundations.Lean_9_2_5__TryMoves: an ordered try-list of moves, and setting the stretch aside (tree 9.2.5)
  ======================================================================================================================

  Moves are tried in order, the ones likelier to work first. The candidate move from the Lee–Yang work (set a
  helix's stretch aside and keep only its turning, perspective to orthographic) is built in as a tactic that tries it.

  * **Setting the stretch aside** (candidate move, verb not yet chosen: compress, dolly, level and untaper are on
    the table). A point of the helix is r·u: a stretch r > 0 times a unit arrow u. Scaling by r never changes a
    sign, so any statement about where the point turns (which half-plane, which quadrant) can be read off u
    alone; products and climbs carry the stretch along as one factor (`stretch_aside_cmul`,
    `stretch_aside_climb`). The condition is the one the Lee–Yang page names: the radius is never zero (here,
    positive). `view_as_directions_by_removing_positive_scale_factors` is the tactic: it strips positive stretches off signs and turns.
  * **try_moves**: tries every move in the register, most used first, and reports which one closed the goal. The
    order comes from the use counts (`Lean_9_2_5__MoveCounts`, kept current by `tools/move_counts.py`); ties keep
    the order measured in `topics/9__reviews/9_2_5__proof-moves/try-list/`. A helix in the goal moves
    `view_as_directions_by_removing_positive_scale_factors` to the front. Unfolding the operation and bare `grind` come last: they close more goals,
    but a proof they close is arithmetic, not a chain of moves.

  Core Lean 4 only (no mathlib, no `sorry`); setting the stretch aside is stated over any ordered field and proved
  without the axiom of choice.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__Reflect
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5__MoveCounts
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.TryMoves

open CircleOp Lean.Grind Moves Moves.Shortcuts

set_option linter.unusedSectionVars false

/-! ## 1. Setting the stretch aside -/

section StretchAside
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- A point at stretch r along the arrow u. -/
def scale (r : K) (u : K × K) : K × K := (r * u.1, r * u.2)

/-- The n-th point of a helix with step z: z multiplied by itself n times (a power of z as an arrow pair). -/
def cpow (z : K × K) : Nat → K × K
  | 0 => (1, 0)
  | n + 1 => cmul (cpow z n) z

@[simp] theorem scale_fst (r : K) (u : K × K) : (scale r u).1 = r * u.1 := rfl
@[simp] theorem scale_snd (r : K) (u : K × K) : (scale r u).2 = r * u.2 := rfl

/-- A positive stretch never changes a sign. Backward: a positive times a positive is positive. Forward: if x were
    at most 0, so would r·x be. -/
theorem stretch_aside_pos {r x : K} (hr : 0 < r) : 0 < r * x ↔ 0 < x := by
  constructor
  · intro h
    exact OrderedFieldFacts.lt_of_le_imp_false fun hx => by
      have h1 : r * x ≤ r * 0 := yield_product_monotone_in_one_input .weak .second hx (OrderedFieldFacts.le_of_lt hr)
      have h2 : r * (0 : K) = 0 := by constructive_ring
      constructive_linarith
  · intro h; exact yield_product_keeps_sign_above_zero .strict hr h

theorem stretch_aside_neg {r x : K} (hr : 0 < r) : r * x < 0 ↔ x < 0 := by
  constructor
  · intro h
    exact OrderedFieldFacts.lt_of_le_imp_false fun hx => by
      have h1 : r * 0 ≤ r * x := yield_product_monotone_in_one_input .weak .second hx (OrderedFieldFacts.le_of_lt hr)
      have h2 : r * (0 : K) = 0 := by constructive_ring
      constructive_linarith
  · intro h
    have h1 : 0 < r * -x := (stretch_aside_pos hr).2 (by constructive_linarith)
    have h2 : r * -x = -(r * x) := by constructive_ring
    constructive_linarith

/-- Stretches multiply out of a product: (r·u)(ρ·v) = (r·ρ)·(u·v). -/
theorem stretch_aside_cmul (r ρ : K) (u v : K × K) :
    cmul (scale r u) (scale ρ v) = scale (r * ρ) (cmul u v) := by
  unfold cmul scale; simp only [Prod.mk.injEq]; constructor <;> constructive_ring

/-- **The helix, stretch set aside**: n steps of r·u are rⁿ times n steps of u. The turning is the climb of the
    arrow alone; the stretch is one factor rⁿ. -/
theorem stretch_aside_climb (r : K) (u : K × K) : ∀ n, cpow (scale r u) n = scale (r ^ n) (cpow u n)
  | 0 => by unfold cpow scale; simp only [Prod.mk.injEq]; rw [Semiring.pow_zero]; constructor <;> constructive_ring
  | n + 1 => by
    rw [cpow, cpow, stretch_aside_climb r u n, stretch_aside_cmul, view_as_power_with_one_factor_split_off]

/-- The turn of a point (which side of each axis it is on) is the turn of its arrow. -/
theorem stretch_aside_side (r : K) (u : K × K) (hr : 0 < r) :
    (0 < (scale r u).1 ↔ 0 < u.1) ∧ (0 < (scale r u).2 ↔ 0 < u.2) :=
  ⟨stretch_aside_pos hr, stretch_aside_pos hr⟩

/-- Squared sizes: the stretch comes out squared. -/
theorem stretch_aside_size (r : K) (u : K × K) : size2 (scale r u) = r * r * size2 u := by
  unfold size2 scale; simp only; constructive_ring

end StretchAside

/-- **view_as_directions_by_removing_positive_scale_factors**: strip positive stretches (hypotheses `0 < r` in context) off signs, products and
    climbs, leaving a goal about the arrows alone. A product of two such stretches counts as one. It never
    unfolds `scale` itself, so the stretch stays one visible factor until a sign or a projection asks for it.
    Plain words: When a size factor is known to be positive, take it off and work with the directions alone.
    Formal: a tactic: removes factors r with `0 < r` in context from signs, products and climbs (`stretch_aside_pos`, `_neg`, `_cmul`), leaving a goal about the arrows.
    Was: set the stretch aside (set_stretch_aside) (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
macro "view_as_directions_by_removing_positive_scale_factors" : tactic =>
  `(tactic| simp (disch := first | assumption | (apply yield_product_keeps_sign_above_zero .strict <;> assumption)) only [stretch_aside_pos, stretch_aside_neg, stretch_aside_cmul,
      stretch_aside_climb, stretch_aside_size, scale_fst, scale_snd])

/-! ## 2. try_moves: the moves in order, most likely first -/

/-- **by_numbers**: the reverse of `yield_equal_aggregates_by_equal_affine_maps`. An equation between chains of lines on one dial goes back to an
    equation between numbers (fold each chain of lines into the line of one composition), and `constructive_ac` settles it.
    Not an RCL move: dropped Dec 12, 2026 as a wrapper (Lean's `decide` and Mathlib's `ring` do the same job). -/
macro "by_numbers" : tactic => `(tactic| (simp only [← view_as_affine_map_compose]; congr 1; constructive_ac))

/-- The time budget for one try, in thousands of heartbeats (the unit of `maxHeartbeats`, whose default is 200000).
    A try that uses it up stops, `try_moves` warns, and the next move runs: a move that runs on forever is skipped, and
    the skip is always reported. -/
def moveBudget : Nat := 20000

open Lean Meta Elab Tactic in
/-- Run one try within a budget. Returns `true` if it closed the goal. A try that fails puts the proof back as it
    was; one that runs out of budget does the same and logs a warning naming the move and the goal. -/
def tryOneMove (name src : String) (budget : Nat) (goal : Expr) : TacticM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic src | return false
  let s ← saveState
  tryCatchRuntimeEx
    (do
      withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
        evalTactic stx
      if (← getUnsolvedGoals).isEmpty then return true
      s.restore; return false)
    (fun e => do
      s.restore
      if e.isRuntime then
        logWarning m!"try_moves: skipped {name}: it ran out of its budget ({budget} thousand heartbeats) on the goal {goal}"
      return false)

open Lean Meta Elab Tactic in
/-- The list `try_moves` works through: every move in the register, most used first, setting the stretch aside first
    when a helix point is in the goal, and the two fallbacks last. -/
def tryList (goal : Expr) : List (String × String × Nat) :=
  let helix := (goal.find? fun e => e.isConstOf ``scale || e.isConstOf ``cpow).isSome
  let table := if helix then
      (moveTable.filter (·.1.startsWith "set the stretch aside")) ++
        (moveTable.filter (! ·.1.startsWith "set the stretch aside"))
    else moveTable
  table ++ [
    ("unfolding the operation, then grind (not a move)", "(simp only [CircleOp.circK, CircleOp.chain, List.foldr] <;> grind)", 0),
    ("grind (not a move)", "grind", 0)]

open Lean Meta Elab Tactic in
/-- Work through the list within a budget per try. -/
def runTryMoves (budget : Nat) : TacticM Unit := do
  let goal ← getMainTarget
  for (name, src, uses) in tryList goal do
    if ← tryOneMove name src budget goal then
      logInfo m!"try_moves: closed by {name} ({uses} uses so far)"
      return
  throwError "try_moves: nothing on the list closed the goal"

open Lean Meta Elab Tactic in
/-- **try_moves**: try every move in the register, most used first (`moveTable`, written by
    `tools/move_counts.py` from the use counts), and report which one closed the goal and its kind. Moves with no
    uses yet are tried too, after the rest. When a helix point (`scale` or `cpow`) shows up, setting the stretch aside
    goes to the front. Unfolding the
    operation and bare `grind` come last: they close more goals than any one move, but a proof they close is
    arithmetic, not a chain of moves, and the report says so. Each try has a budget (`moveBudget`; write
    `try_moves n` for another, in thousands of heartbeats), so a move that would run on forever is skipped with a
    warning and the next one runs. -/
syntax "try_moves" (ppSpace num)? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| try_moves $[$n]?) => runTryMoves (n.map (·.getNat) |>.getD moveBudget)


section Examples
variable {R : Type} [CommSemiring R]

example (k a b c : R) : circK k a (circK k b c) = circK k c (circK k b a) := by try_moves
example (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by try_moves
example (r x y : Rat) (hr : 0 < r) (h : 0 < x) : 0 < (scale r (x, y)).1 := by try_moves
example (r : Rat) (u v : Rat × Rat) (hr : 0 < r) (h : 0 < (cmul u v).1) :
    0 < (cmul (scale r u) (scale r v)).1 := by try_moves
-- Since Dec 12, 2026 (move set 2.0) by_numbers is out of the register, so try_moves no longer closes this one; written
-- out, it is lift's fact backwards and `constructive_ac` (page 9.2.5; the choice-free stand-in for core's `ac_rfl`).
example (k a b c : R) : view_as_affine_map k (circK k a (circK k b c)) = view_as_affine_map k c ⊚ view_as_affine_map k b ⊚ view_as_affine_map k a := by
  simp only [← view_as_affine_map_compose]; congr 1; constructive_ac

end Examples

end Moves.TryMoves
