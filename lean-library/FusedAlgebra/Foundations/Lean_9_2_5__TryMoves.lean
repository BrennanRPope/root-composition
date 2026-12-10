/-
  FusedAlgebra.Foundations.Lean_9_2_5__TryMoves: an ordered try-list of moves, and setting the stretch aside (tree 9.2.5)
  ======================================================================================================================

  Brennan, Dec 10, 2026 (call): "in general, I'd like the things that are more likely to work at the top of the
  list and then things that are less likely to work at the at the bottom of the list". And on the candidate move
  from the Lee–Yang work (set a helix's stretch aside and keep only its turning, perspective to orthographic), he
  asked whether we "should build that in as part of a tactic", and said yes to a tactic that tries it.

  * **Setting the stretch aside** (candidate move, verb not yet chosen: compress, dolly, level and untaper are on
    the table). A point of the helix is r·u: a stretch r > 0 times a unit arrow u. Scaling by r never changes a
    sign, so any statement about where the point turns (which half-plane, which quadrant) can be read off u
    alone; products and climbs carry the stretch along as one factor (`stretch_aside_cmul`,
    `stretch_aside_climb`). The condition is the one the Lee–Yang page names: the radius is never zero (here,
    positive). `set_stretch_aside` is the tactic: it strips positive stretches off signs and turns.
  * **try_moves**: tries the moves in order, most likely to work first, and reports which one closed the goal.
    The order is measured, not guessed: `topics/9__reviews/9_2_5__proof-moves/try-list/` runs every move on a set
    of goals in the library's recurring shapes and counts which close what. A helix in the goal moves
    `set_stretch_aside` to the front. Unfolding the operation and bare `grind` come last: they close more goals,
    but a proof they close is arithmetic, not a chain of moves.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__Reflect
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts

namespace Moves.TryMoves

open CircleOp Lean.Grind Moves Moves.Shortcuts

set_option linter.unusedSectionVars false

/-! ## 1. Setting the stretch aside -/

section StretchAside

/-- A point at stretch r along the arrow u. -/
def scale (r : Rat) (u : Rat × Rat) : Rat × Rat := (r * u.1, r * u.2)

/-- The n-th point of a helix with step z: z multiplied by itself n times (a power of z as an arrow pair). -/
def cpow (z : Rat × Rat) : Nat → Rat × Rat
  | 0 => (1, 0)
  | n + 1 => cmul (cpow z n) z

@[simp] theorem scale_fst (r : Rat) (u : Rat × Rat) : (scale r u).1 = r * u.1 := rfl
@[simp] theorem scale_snd (r : Rat) (u : Rat × Rat) : (scale r u).2 = r * u.2 := rfl

/-- A positive stretch never changes a sign. -/
theorem stretch_aside_pos {r x : Rat} (hr : 0 < r) : 0 < r * x ↔ 0 < x := by
  constructor
  · intro h
    rcases Classical.em (0 < x) with hx | hx
    · exact hx
    · have : x ≤ 0 := by grind
      have := Rat.mul_le_mul_of_nonneg_left this (by grind : (0 : Rat) ≤ r); grind
  · intro h; exact Rat.mul_pos hr h

theorem stretch_aside_neg {r x : Rat} (hr : 0 < r) : r * x < 0 ↔ x < 0 := by
  have := stretch_aside_pos (x := -x) hr
  constructor
  · intro h; have : 0 < r * -x := by grind
    grind
  · intro h; have : 0 < r * -x := (stretch_aside_pos hr).2 (by grind)
    grind

/-- Stretches multiply out of a product: (r·u)(ρ·v) = (r·ρ)·(u·v). -/
theorem stretch_aside_cmul (r ρ : Rat) (u v : Rat × Rat) :
    cmul (scale r u) (scale ρ v) = scale (r * ρ) (cmul u v) := by
  unfold cmul scale; simp only [Prod.mk.injEq]; constructor <;> grind

/-- **The helix, stretch set aside**: n steps of r·u are rⁿ times n steps of u. The turning is the climb of the
    arrow alone; the stretch is one factor rⁿ. -/
theorem stretch_aside_climb (r : Rat) (u : Rat × Rat) : ∀ n, cpow (scale r u) n = scale (r ^ n) (cpow u n)
  | 0 => by unfold cpow scale; simp only [Prod.mk.injEq]; rw [Semiring.pow_zero]; constructor <;> grind
  | n + 1 => by
    rw [cpow, cpow, stretch_aside_climb r u n, stretch_aside_cmul, Semiring.pow_succ]

/-- The turn of a point (which side of each axis it is on) is the turn of its arrow. -/
theorem stretch_aside_side (r : Rat) (u : Rat × Rat) (hr : 0 < r) :
    (0 < (scale r u).1 ↔ 0 < u.1) ∧ (0 < (scale r u).2 ↔ 0 < u.2) :=
  ⟨stretch_aside_pos hr, stretch_aside_pos hr⟩

/-- Squared sizes: the stretch comes out squared. -/
theorem stretch_aside_size (r : Rat) (u : Rat × Rat) : size2 (scale r u) = r * r * size2 u := by
  unfold size2 scale; simp only; grind

end StretchAside

/-- **set_stretch_aside**: strip positive stretches (hypotheses `0 < r` in context) off signs, products and
    climbs, leaving a goal about the arrows alone. A product of two such stretches counts as one. It never
    unfolds `scale` itself, so the stretch stays one visible factor until a sign or a projection asks for it. -/
macro "set_stretch_aside" : tactic =>
  `(tactic| simp (disch := first | assumption | (apply Rat.mul_pos <;> assumption)) only [stretch_aside_pos, stretch_aside_neg, stretch_aside_cmul,
      stretch_aside_climb, stretch_aside_size, scale_fst, scale_snd])

/-! ## 2. try_moves: the moves in order, most likely first -/

open Lean Meta Elab Tactic in
/-- **try_moves**: try each move in order, most likely first; the first that closes the goal wins, and its name is
    reported. Each move is followed by `grind` on whatever it leaves. The order is the measured one (closes /
    25 goals, see `topics/9__reviews/9_2_5__proof-moves/try-list/`): `circ_ac` 5, `by_lines` 4, `by_slopes` 4,
    folding lines back to numbers 2, `carry` 1, `moves_normalize` then `circ_ac` 1. When a helix point (`scale`
    or `cpow`) shows up, `set_stretch_aside` goes to the front (6 of the 6 helix goals, none of the others), as
    Brennan asked. Unfolding the operation (13) and bare `grind` (6) close more but are not moves, so they come
    last and are reported as such. Each name carries its kind (camera or query, see `Lean_9_2_5__CameraQuery`). -/
elab "try_moves" : tactic => do
  let goal ← getMainTarget
  let helix := (goal.find? fun e => e.isConstOf ``scale || e.isConstOf ``cpow).isSome
  let aside : String × TSyntax `tactic := ("set_stretch_aside [camera]", ← `(tactic| (set_stretch_aside <;> grind)))
  let moves : List (String × TSyntax `tactic) := [
    ("circ_ac [camera]", ← `(tactic| circ_ac)),
    ("by_lines [camera]", ← `(tactic| (by_lines <;> grind))),
    ("by_slopes [camera, then query]", ← `(tactic| (by_slopes <;> grind))),
    ("folding lines back to numbers, then circ_ac [camera]", ← `(tactic| (simp only [← lift_compose]; congr 1; circ_ac))),
    ("carry [camera, then query]", ← `(tactic| (carry <;> grind))),
    ("moves_normalize, then circ_ac [camera]", ← `(tactic| (moves_normalize; circ_ac)))]
  let fallbacks : List (String × TSyntax `tactic) := [
    ("unfolding the operation, then grind (not a move)", ← `(tactic| (simp only [circK, turn] <;> grind))),
    ("grind (not a move)", ← `(tactic| grind))]
  let tries := (if helix then aside :: moves else moves ++ [aside]) ++ fallbacks
  for (name, tac) in tries do
    let s ← saveState
    try
      evalTactic tac
      if (← getUnsolvedGoals).isEmpty then
        logInfo m!"try_moves: closed by {name}"
        return
      else s.restore
    catch _ => s.restore
  throwError "try_moves: nothing on the list closed the goal"

section Examples
variable {R : Type} [CommSemiring R]

example (k a b c : R) : circK k a (circK k b c) = circK k c (circK k b a) := by try_moves
example (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by try_moves
example (r x y : Rat) (hr : 0 < r) (h : 0 < x) : 0 < (scale r (x, y)).1 := by try_moves
example (r : Rat) (u v : Rat × Rat) (hr : 0 < r) (h : 0 < (cmul u v).1) :
    0 < (cmul (scale r u) (scale r v)).1 := by try_moves
example (k a b c : R) : lift k (circK k a (circK k b c)) = lift k c ⊚ lift k b ⊚ lift k a := by try_moves

end Examples

end Moves.TryMoves
