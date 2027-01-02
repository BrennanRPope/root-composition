/-
  6.2.9.3.1.1 Two entries from no time direction: does axiom 5 follow?
  ====================================================================

  Companion: topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/
  6_2_9_3_1_1__two-entries/README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  One proof per fact (a rule of the repo since Dec 14, 2026):
  `verlet_undoes`, `verlet_free_steady` and `second_difference_is_pull` keep their names and statements here, and are
  now read on dial 0 off the proofs in moves on page 9.2.5.6 (`Moves.Motion.tick_reverses`,
  `Moves.Motion.pull_is_second_step`).

  Axiom 5 (flagged) says each point's next entry is written from its last x entries, with x = 2 used so far and a
  memory dial μ. This file asks whether "no time direction" (a run read backwards obeys the same rule; C35 makes time
  directionless) decides x and μ, in algebra only.

  A. `one_entry_undoes`, `one_entry_no_pull`: a one-entry rule with no time direction undoes itself, so a linear sync
     pull a ↦ a − c·a is allowed only with c = 0 (no pull) or c = 2 (a flip). One entry can't hold a pull.
  B. `two_entry_undoes`, `verlet_undoes`, `undoing_forces_no_loss`: a two-entry rule with no time direction satisfies
     G a (G a b) = b; the momentum rule a + μ·(a − b) + F(a) does for every pull F when μ = 1 (Verlet), and for no
     other μ once F is not zero.
  C. (round 2) `three_entry_conditions`, `three_entry_exists`, `three_entry_ghost`, `verlet_still`, `verlet_flip`:
     no time direction alone doesn't stop at two entries (three-entry rules with any pull b exist), but every linear
     three-entry rule with no time direction carries a motion its pull doesn't set: a value that stays put (c = 1) or
     flips each tick (c = −1). The two-entry rule with a pull w has neither, unless w = 0 (no pull) or w = 4 (the flip
     at the edge of stability).
  D. (round 3) `one_entry_not_steady`, `steady_two_entry`, `steady_forces_no_loss`, `verlet_free_steady`,
     `second_difference_is_pull`, `three_steady_geometric`, `geometric_steady`, `three_steady_squares`: ask only that
     with no pull a frame's clock runs steady (its reading changes by the same amount each tick, any rate allowed).
     One entry can't; a two-entry linear rule must be the Verlet step x + (x − y), so μ = 1 with no further reading,
     and then whatever departs from steady is the pull. A three-entry rule that keeps steady clocks also runs
     1, c, c², … (steady only if c = 1) or, when c = 1, the squares: a motion no pull set, unless it ignores its oldest
     entry (c = 0).
  E. (round 4, Dec 4) `fair_one_entry`, `fair_one_entry_one_rate`, `steady_forces_verlet`, `verlet_keeps_step`,
     `verlet_reverses`, `verlet_fair`, `speedup_fair`, `speedup_keeps_steady`, `speedup_reverses`,
     `speedup_runs_faster`, `faster_not_steady`, `squares_on_dial0`: on the operation itself, for any rule (no
     linearity). A one-entry update fair to every zero of turn is composing with one built-in value, so it has one
     rate. A two-entry update that continues every steady run, at every rate, must be y ∘ (y ⊖ y'), and then every
     run is steady, it has no time direction and it is fair. But a three-entry rule built by the operation alone is
     fair, keeps every steady run, has no time direction, and also runs a frame that speeds up with no pull. So the
     operation (with fair zeros, undo and no time direction) doesn't force axiom 5; what is left is "two entries".
  F. (round 4) `moving_squares`, `tick_keeps_area`: the two-entry step with a linear pull w keeps area, and its moving
     part squares to w(w − 4): dual numbers with no pull (and at the grain's edge w = 4), complex for 0 < w < 4,
     split outside. The pull picks the number system.
  G. (round 5, Dec 4) `two_entry_is_move`, `three_entry_not_move`, `four_entry_not_move`, `speedup_not_move`,
     `pull_sign`: the number-systems rule (C115) asks of a move that doing it twice is p·(once) + q. Every two-entry
     tick passes; a three- or four-entry tick passes only if it ignores every entry past the second. So a frame's tick
     that is a two-part turn (axiom 6's kind) reads two entries, and the speed-up rule is no turn of any plane.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_6__Motion
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

open Lean.Grind
namespace TwoEntries

/-! ## A. Reading one entry: a rule with no time direction only flips or stands still -/
def iter {R : Type} (g : R → R) (a : R) : Nat → R
  | 0 => a
  | n + 1 => g (iter g a n)

/-- If every run of the one-entry rule, read backwards, obeys the same rule, the rule undoes itself. -/
theorem one_entry_undoes {R : Type} (g : R → R)
    (h : ∀ s : Nat → R, (∀ n, s (n + 1) = g (s n)) → ∀ n, s n = g (s (n + 1))) (a : R) :
    g (g a) = a := by
  have := h (iter g a) (fun _ => rfl) 0
  simp only [iter] at this
  exact this.symm

/-- So a linear sync pull a ↦ a − c·a with no time direction has c = 0 (no pull) or c = 2 (a flip). -/
theorem one_entry_no_pull {R : Type} [CommRing R] (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (c : R)
    (h : ∀ a : R, (a - c * a) - c * (a - c * a) = a) : c = 0 ∨ c = 2 := by
  have h1 := h 1
  have : c * (c - 2) = 0 := by constructive_arith
  rcases hdom _ _ this with h | h
  · exact Or.inl h
  · exact Or.inr (by constructive_arith)

/-! ## B. Reading two entries: a pull with no time direction exists, and forces no loss -/
def run2 {R : Type} (G : R → R → R) (b a : R) : Nat → R × R
  | 0 => (b, a)
  | n + 1 => let p := run2 G b a n; (p.2, G p.2 p.1)

/-- If every run of the two-entry rule, read backwards, obeys the same rule, then G a (G a b) = b. -/
theorem two_entry_undoes {R : Type} (G : R → R → R)
    (h : ∀ s : Nat → R, (∀ n, s (n + 2) = G (s (n + 1)) (s n)) → ∀ n, s n = G (s (n + 1)) (s (n + 2)))
    (a b : R) : G a (G a b) = b := by
  let s : Nat → R := fun n => (run2 G b a n).1
  have hs : ∀ n, s (n + 2) = G (s (n + 1)) (s n) := by
    intro n; simp only [s, run2]
  have := h s hs 0
  simp only [s, run2] at this
  exact this.symm

/-- The momentum rule: next = a + μ·(a − b) + F(a), with a the last entry, b the one before. -/
def momentum {R : Type} [CommRing R] (μ : R) (F : R → R) (a b : R) : R := a + μ * (a - b) + F a

/-- With μ = 1 (the Verlet step, no loss) it undoes itself for every pull F. -/
theorem verlet_undoes {R : Type} [CommRing R] (F : R → R) (a b : R) : momentum 1 F a (momentum 1 F a b) = b := by
  -- read on dial 0, where the momentum rule is the tick and −y undoes y; then the tick has no time direction (9.2.5.6)
  have e : ∀ y, momentum 1 F a y = Moves.Motion.tick 0 a (-y) (F a) := by
    intro y; rw [Moves.Motion.tick_dial_zero]; unfold momentum; constructive_ring
  rw [e, e]
  exact Moves.Motion.tick_reverses (Moves.Motion.undo_dial_zero b) (Moves.Motion.undo_dial_zero _)

/-- And no other memory dial does, once there is any pull at all. -/
theorem undoing_forces_no_loss {R : Type} [CommRing R] (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (μ : R) (F : R → R)
    (h : ∀ a b, momentum μ F a (momentum μ F a b) = b) (hF : ∃ a, F a ≠ 0) : μ = 1 := by
  obtain ⟨a, ha⟩ := hF
  have h00 := h 0 0
  have h01 := h 0 1
  have ha0 := h a 0
  have ha1 := h a 1
  unfold momentum at h00 h01 ha0 ha1
  have e : (1 - μ) * F a = 0 := by constructive_arith
  rcases hdom _ _ e with h | h
  · constructive_arith
  · exact absurd h ha
end TwoEntries

/-! ## C. Three entries: allowed, but with a motion no pull sets (round 2) -/
namespace TwoEntries.Three
def step3 {R : Type} [CommRing R] (a b c : R) (x y z : R) : R := a * x + b * y + c * z

/-- A three-entry linear rule (x newest) with no time direction: read backwards, it obeys the same rule. -/
theorem three_entry_conditions {R : Type} [CommRing R] (a b c : R)
    (h : ∀ x y z : R, z = step3 a b c y x (step3 a b c x y z)) :
    c * c = 1 ∧ a + c * b = 0 ∧ b + c * a = 0 := by
  have h1 := h 0 0 1
  have h2 := h 0 1 0
  have h3 := h 1 0 0
  unfold step3 at h1 h2 h3
  exact ⟨by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- Such rules exist with any pull b (c = 1, a = −b), so no time direction alone doesn't stop at two entries. -/
theorem three_entry_exists {R : Type} [CommRing R] (b : R) :
    ∀ x y z : R, z = step3 (-b) b 1 y x (step3 (-b) b 1 x y z) := by
  intro x y z; unfold step3; constructive_ring

/-- But each carries the motion s n = cⁿ, whatever its pull: it stays put (c = 1) or flips each tick (c = −1). -/
theorem three_entry_ghost {R : Type} [CommRing R] (a b c : R) (hc : c * c = 1) (hab : a + c * b = 0) :
    c * c * c = step3 a b c (c * c) c 1 := by
  unfold step3; constructive_arith

/-- The two-entry rule with pull w stays put only with no pull ... -/
theorem verlet_still {R : Type} [CommRing R] (w : R) (h : momentum 1 (fun a => -(w * a)) 1 1 = 1) : w = 0 := by
  unfold momentum at h; constructive_arith

/-- ... and flips each tick only at w = 4, the edge of stability. -/
theorem verlet_flip {R : Type} [CommRing R] (w : R) (h : momentum 1 (fun a => -(w * a)) (-1) 1 = 1) : w = 4 := by
  unfold momentum at h; constructive_arith
end TwoEntries.Three

/-! ## D. (round 3) A steady clock with no pull: two entries and no loss, nothing else -/
namespace TwoEntries.Steady
open TwoEntries TwoEntries.Three

/-- One entry can't keep every steady clock: from the reading alone it can't tell the rate. -/
theorem one_entry_not_steady (g : Int → Int) : ¬ ∀ r m : Int, g r = r + m := by
  intro h; have h0 := h 0 0; have h1 := h 0 1; constructive_linarith

/-- A two-entry linear rule (newest x, older y) that keeps every steady clock is x + (x − y): the Verlet step. -/
theorem steady_two_entry (a b : Int) (h : ∀ r m : Int, a * (r + m) + b * r = r + 2 * m) : a = 2 ∧ b = -1 := by
  have h1 := h 0 1; have h2 := h 1 0; constructor <;> constructive_arith

/-- The momentum rule with no pull keeps every steady clock only with no loss, μ = 1. -/
theorem steady_forces_no_loss (μ : Int) (h : ∀ r m : Int, momentum μ (fun _ => 0) (r + m) r = r + 2 * m) : μ = 1 := by
  have h1 := h 0 1; simp only [momentum] at h1; constructive_arith

/-- With no loss and no pull, every run is a steady clock: each step repeats the last change. -/
theorem verlet_free_steady (a b : Int) : momentum 1 (fun _ => 0) a b - a = a - b := by
  -- the pull is the second step (9.2.5.6), with no pull, read on dial 0
  have h := Moves.Motion.pull_is_second_step (p := 0)
    (Moves.Motion.tick_is_pulled (y := a) (f := 0) (Moves.Motion.undo_dial_zero b)) (Moves.Motion.undo_dial_zero a)
  simp only [Moves.Motion.tick_dial_zero, CircleOp.circK_weight_zero] at h
  simp only [momentum]; constructive_linarith

/-- With no loss, whatever departs from a steady clock is the pull: the second difference is F. -/
theorem second_difference_is_pull (F : Int → Int) (a b : Int) : momentum 1 F a b - 2 * a + b = F a := by
  -- the pull is the second step (9.2.5.6), read on dial 0
  have h := Moves.Motion.pull_is_second_step
    (Moves.Motion.tick_is_pulled (y := a) (f := F a) (Moves.Motion.undo_dial_zero b)) (Moves.Motion.undo_dial_zero a)
  simp only [Moves.Motion.tick_dial_zero, CircleOp.circK_weight_zero] at h
  simp only [momentum]; constructive_linarith

/-- A three-entry linear rule that keeps every steady clock also runs the geometric run 1, c, c², c³, … -/
theorem three_steady_geometric (a b c : Int)
    (h : ∀ r m : Int, step3 a b c (r + 2 * m) (r + m) r = r + 3 * m) (n : Int) :
    step3 a b c (n * c * c) (n * c) n = n * c * c * c := by
  have h1 := h 0 1; have h2 := h 1 0; simp only [step3] at h1 h2 ⊢
  have ea : a = c + 2 := by constructive_arith
  have eb : b = -1 - 2 * c := by constructive_arith
  subst ea; subst eb; constructive_ring

/-- That geometric run is a steady clock only if c = 1. -/
theorem geometric_steady (c : Int) (h : c - 1 = c * c - c) : c = 1 := by
  have e : (c - 1) * (c - 1) = 0 := by constructive_arith
  rcases Int.mul_eq_zero.mp e with h | h <;> constructive_linarith

/-- When c = 1 the rule also runs the squares 0, 1, 4, 9, …, which is no steady clock (its change grows by 2). -/
theorem three_steady_squares (a b : Int)
    (h : ∀ r m : Int, step3 a b 1 (r + 2 * m) (r + m) r = r + 3 * m) (k : Int) :
    step3 a b 1 ((k + 2) * (k + 2)) ((k + 1) * (k + 1)) (k * k) = (k + 3) * (k + 3) := by
  have h1 := h 0 1; have h2 := h 1 0; simp only [step3] at h1 h2 ⊢
  have ea : a = 3 := by constructive_arith
  have eb : b = -3 := by constructive_arith
  subst ea; subst eb; constructive_ring

end TwoEntries.Steady

set_option linter.unusedSimpArgs false
/-! ## E. (round 4) From the operation alone: what it forces, and what it leaves open -/
namespace TwoEntries.FromOperation

/-- What is used about the operation: it groups, commutes, has a do-nothing value (0 for a + b + k·ab), and every
value has an undo (axiom 6). The operation a + b + k·ab has all four wherever 1 + k·a isn't 0. -/
structure Ops (R : Type) where
  e : R
  op : R → R → R
  undo : R → R
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  e_op : ∀ a, op e a = a
  op_undo : ∀ a, op a (undo a) = e

variable {R : Type} (O : Ops R)

theorem op_e (a : R) : O.op a O.e = a := by rw [O.comm]; exact O.e_op a

/-- The operation groups, in the form that the facts about undo ask for (page 0.1). -/
instance : Std.Associative O.op := ⟨O.assoc⟩
/-- The do-nothing value changes nothing, in the same form. -/
instance : Std.LawfulIdentity O.op O.e where
  left_id := O.e_op
  right_id := op_e O

/-- A value carried with its undo (`InvertibleUnder`, page 0.1). -/
def invertible (a : R) : CircleOp.InvertibleUnder O.op O.e a := .ofUndoForAll O.undo O.op_undo a

theorem undo_op (a : R) : O.op (O.undo a) a = O.e := (invertible O a).inverse_comp

/-- Composing with a value and then with its undo gives back what you started with. -/
theorem cancel (a b : R) : O.op (O.op a b) (O.undo b) = a := (invertible O b).comp_inverse_cancel_right a

theorem undo_unique (a b : R) (h : O.op a b = O.e) : b = O.undo a := (invertible O a).eq_inverse_of_comp_right h

theorem undo_undo (a : R) : O.undo (O.undo a) = a :=
  (undo_unique O (O.undo a) a (undo_op O a)).symm

theorem undo_op_op (a b : R) : O.undo (O.op a b) = O.op (O.undo a) (O.undo b) :=
  (((invertible O a).comp (invertible O b)).eq_inverse_of_comp_right (O.op_undo _)).trans (O.comm _ _)

theorem lc (a b c : R) : O.op a (O.op b c) = O.op b (O.op a c) := by
  rw [← O.assoc, O.comm a b, O.assoc]

theorem cancel_l (a b : R) : O.op a (O.op (O.undo a) b) = b := by rw [← O.assoc, O.op_undo, O.e_op]

theorem cancel_l' (a b : R) : O.op (O.undo a) (O.op a b) = b := by rw [← O.assoc, undo_op, O.e_op]

theorem skip1 (a b : R) : O.op a (O.op b (O.undo a)) = b := by rw [lc O, O.op_undo, op_e]

theorem skip1' (a b c : R) : O.op a (O.op b (O.op (O.undo a) c)) = O.op b c := by rw [lc O, cancel_l]

theorem skip2 (a b c : R) : O.op a (O.op b (O.op c (O.undo a))) = O.op b c := by rw [lc O, skip1]

theorem skip2' (a b c d : R) : O.op a (O.op b (O.op c (O.op (O.undo a) d))) = O.op b (O.op c d) := by
  rw [lc O, skip1']

theorem skip3 (a b c d : R) : O.op a (O.op b (O.op c (O.op d (O.undo a)))) = O.op b (O.op c d) := by
  rw [lc O, skip2]

theorem skip3' (a b c d f : R) :
    O.op a (O.op b (O.op c (O.op d (O.op (O.undo a) f)))) = O.op b (O.op c (O.op d f)) := by
  rw [lc O, skip2']

/-- The step from one entry to the next, read by the operation: `b ⊖ a`. -/
def step (a b : R) : R := O.op b (O.undo a)

/-- A steady run: each entry is the last one composed with the same step r. -/
def steady (p r : R) : Nat → R
  | 0 => p
  | n + 1 => O.op (steady p r n) r

/-- **Fair to zeros forces the operation.** A one-entry update that treats every zero of turn alike (relabelling all
readings by composing with c relabels the result the same way, axiom 2) is composing with one fixed value. -/
theorem fair_one_entry (T : R → R) (hT : ∀ c y, T (O.op c y) = O.op c (T y)) (y : R) :
    T y = O.op y (T O.e) := by
  have := hT y O.e; rwa [op_e] at this

/-- So a one-entry update can't keep every steady rate: it composes with one built-in step. -/
theorem fair_one_entry_one_rate (T : R → R) (hT : ∀ c y, T (O.op c y) = O.op c (T y)) (p r : R)
    (hs : T p = O.op p r) : r = T O.e := by
  have h := fair_one_entry O T hT p
  rw [hs] at h
  have := congrArg (fun x => O.op (O.undo p) x) h
  simp only [← O.assoc, undo_op, O.e_op] at this; exact this

/-- **Two entries, any rule at all.** If a two-entry update (newest first) continues every steady run steadily,
at every rate, it is the operation's Verlet step y ∘ (y ⊖ y'). No linearity, no memory dial, no fairness assumed. -/
theorem steady_forces_verlet (T : R → R → R) (hS : ∀ p r, T (O.op p r) p = O.op (O.op p r) r) (y y' : R) :
    T y y' = O.op y (step O y' y) := by
  have hy : O.op y' (step O y' y) = y := by
    unfold step; rw [O.comm y (O.undo y'), ← O.assoc, O.op_undo, O.e_op]
  have := hS y' (step O y' y); rwa [hy] at this

/-- The Verlet step of the operation. -/
def verlet (y y' : R) : R := O.op y (step O y' y)

/-- With two entries every run is steady: any start is already a steady run, and the step never changes. -/
theorem verlet_keeps_step (y y' : R) : step O y (verlet O y y') = step O y' y := by
  unfold verlet step
  simp only [O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1', skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- It has no time direction: read backwards, the run obeys the same rule. -/
theorem verlet_reverses (y y' : R) : verlet O y (verlet O y y') = y' := by
  unfold verlet step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1', skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- It treats every zero of turn alike. -/
theorem verlet_fair (c y y' : R) : verlet O (O.op c y) (O.op c y') = O.op c (verlet O y y') := by
  unfold verlet step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1', skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- **What the operation leaves open.** A three-entry update built by the operation alone: compose the last entry with
its last step and with the change of step, y ∘ (y ⊖ y') ∘ ((y ⊖ y') ⊖ (y' ⊖ y'')). -/
def speedup (y y' y'' : R) : R := O.op (O.op y (step O y' y)) (step O (step O y'' y') (step O y' y))

/-- It treats every zero of turn alike (axiom 2). -/
theorem speedup_fair (c y y' y'' : R) :
    speedup O (O.op c y) (O.op c y') (O.op c y'') = O.op c (speedup O y y' y'') := by
  unfold speedup step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1',
    skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- It keeps every steady run steady, at every rate. -/
theorem speedup_keeps_steady (p r : R) :
    speedup O (O.op (O.op p r) r) (O.op p r) p = O.op (O.op (O.op p r) r) r := by
  unfold speedup step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1',
    skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- It has no time direction: read backwards, the run obeys the same rule (so every step can be undone). -/
theorem speedup_reverses (y y' y'' : R) : speedup O y' y (speedup O y y' y'') = y'' := by
  unfold speedup step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1',
    skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- But with no pull it also runs a frame that speeds up: steps r, r ∘ d, r ∘ d ∘ d, … for any d. -/
theorem speedup_runs_faster (p r d : R) :
    speedup O (O.op (O.op p r) (O.op r d)) (O.op p r) p
      = O.op (O.op (O.op p r) (O.op r d)) (O.op (O.op r d) d) := by
  unfold speedup step
  simp only [undo_op_op, undo_undo, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1',
    skip2, skip2', skip3, skip3', O.e_op, op_e]

/-- Such a run is steady only if d does nothing. -/
theorem faster_not_steady (p r d : R) (h : step O (O.op p r) (O.op (O.op p r) (O.op r d)) = step O p (O.op p r)) :
    d = O.e := by
  unfold step at h
  simp only [undo_op_op, O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1',
    skip2, skip2', skip3, skip3', O.e_op, op_e] at h
  have := congrArg (fun x => O.op x (O.undo r)) h
  simp only [O.assoc, O.comm, lc O, O.op_undo, undo_op, cancel_l, cancel_l', skip1, skip1', skip2, skip2', skip3,
    skip3', O.e_op, op_e] at this
  exact this

/-- The plain dial (k = 0, a + b) as a case of the operation. -/
def dial0 : Ops Int where
  e := 0
  op a b := a + b
  undo a := -a
  assoc a b c := by constructive_linarith
  comm a b := by constructive_linarith
  e_op a := by constructive_linarith
  op_undo a := by constructive_linarith

/-- On the plain dial the free run 0, 1, 4 goes on to 9: the squares, a motion no pull set. -/
theorem squares_on_dial0 : speedup dial0 4 1 0 = 9 := by decide

end TwoEntries.FromOperation

/-! ## F. (round 4) The pull picks the number system -/
namespace TwoEntries.PullSystem

/-- The two-entry step with a linear pull w (per tick², toward 0): (newest, last) ↦ ((2 − w)·newest − last, newest). -/
def tick {R : Type} [CommRing R] (w : R) (v : R × R) : R × R := ((2 - w) * v.1 - v.2, v.1)

/-- Its moving part J = 2·tick − (2 − w), which squares to w(w − 4) times what it acts on. -/
def moving {R : Type} [CommRing R] (w : R) (v : R × R) : R × R :=
  (2 * (tick w v).1 - (2 - w) * v.1, 2 * (tick w v).2 - (2 - w) * v.2)

/-- **The pull picks the number system.** The moving part squares to w(w − 4): zero with no pull (dual numbers, a
steady clock), negative for 0 < w < 4 (complex, ringing), positive for w < 0 or w > 4 (split, running away). -/
theorem moving_squares {R : Type} [CommRing R] (w : R) (v : R × R) :
    moving w (moving w v) = ((w * w - 4 * w) * v.1, (w * w - 4 * w) * v.2) := by
  simp only [moving, tick]; ext <;> simp <;> constructive_ring

/-- The step keeps area (determinant 1): no loss, so no time direction (C35). -/
theorem tick_keeps_area {R : Type} [CommRing R] (w a b c d : R) :
    (tick w (a, b)).1 * (tick w (c, d)).2 - (tick w (a, b)).2 * (tick w (c, d)).1 = a * d - b * c := by
  simp only [tick]; constructive_ring

end TwoEntries.PullSystem

/-! ## G. (round 5) Two-part turns read two entries -/
namespace TwoEntries.TwoPart

/-- A two-entry tick (newest, last) ↦ (a·newest + b·last, newest). -/
def tick2 {R : Type} [CommRing R] (a b : R) (v : R × R) : R × R := (a * v.1 + b * v.2, v.1)

/-- **Every two-entry tick is a move of the number-systems rule:** doing it twice is p·(once) + q with p = a, q = b,
so it runs in one of the operation's planes (C115). -/
theorem two_entry_is_move {R : Type} [CommRing R] (a b : R) (v : R × R) :
    tick2 a b (tick2 a b v) = (a * (tick2 a b v).1 + b * v.1, a * (tick2 a b v).2 + b * v.2) := by
  simp only [tick2]

/-- A three-entry tick (newest, last, the one before) ↦ (a·x + b·y + c·z, x, y). -/
def tick3 {R : Type} [CommRing R] (a b c : R) (v : R × R × R) : R × R × R :=
  (a * v.1 + b * v.2.1 + c * v.2.2, v.1, v.2.1)

/-- **No three-entry tick is such a move unless it ignores its oldest entry:** if doing it twice is always
p·(once) + q, then c = 0. -/
theorem three_entry_not_move {R : Type} [CommRing R] (a b c p q : R)
    (h : ∀ v : R × R × R, tick3 a b c (tick3 a b c v)
      = (p * (tick3 a b c v).1 + q * v.1, p * (tick3 a b c v).2.1 + q * v.2.1,
         p * (tick3 a b c v).2.2 + q * v.2.2)) : c = 0 := by
  have h1 := congrArg (fun w => w.2.1) (h (0, 0, 1))
  simp only [tick3] at h1; constructive_arith

/-- A four-entry tick. -/
def tick4 {R : Type} [CommRing R] (a b c d : R) (v : R × R × R × R) : R × R × R × R :=
  (a * v.1 + b * v.2.1 + c * v.2.2.1 + d * v.2.2.2, v.1, v.2.1, v.2.2.1)

/-- Four entries: a move of the rule reads none past the second (c = 0 and d = 0). -/
theorem four_entry_not_move {R : Type} [CommRing R] (a b c d p q : R)
    (h : ∀ v : R × R × R × R, tick4 a b c d (tick4 a b c d v)
      = (p * (tick4 a b c d v).1 + q * v.1, p * (tick4 a b c d v).2.1 + q * v.2.1,
         p * (tick4 a b c d v).2.2.1 + q * v.2.2.1, p * (tick4 a b c d v).2.2.2 + q * v.2.2.2)) :
    c = 0 ∧ d = 0 := by
  have h1 := congrArg (fun w => w.2.1) (h (0, 0, 0, 1))
  have h2 := congrArg (fun w => w.2.1) (h (0, 0, 1, 0))
  have h3 := congrArg (fun w => w.2.2.1) (h (0, 0, 0, 1))
  simp only [tick4] at h1 h2 h3
  constructor <;> constructive_arith

/-- The round-4 speed-up rule (3, −3, 1) is not a move of any plane. -/
theorem speedup_not_move {R : Type} [CommRing R] (p q : R) (hne : (1 : R) ≠ 0)
    (h : ∀ v : R × R × R, tick3 3 (-3) 1 (tick3 3 (-3) 1 v)
      = (p * (tick3 3 (-3) 1 v).1 + q * v.1, p * (tick3 3 (-3) 1 v).2.1 + q * v.2.1,
         p * (tick3 3 (-3) 1 v).2.2 + q * v.2.2)) : False :=
  hne (three_entry_not_move 3 (-3) 1 p q h)

/-- With a pull w the steady tick is (2 − w, −1), and the rule's sign p² + 4q is w(w − 4): the plane round 4 found. -/
theorem pull_sign {R : Type} [CommRing R] (w : R) : (2 - w) * (2 - w) + 4 * (-1) = w * w - 4 * w := by constructive_ring

end TwoEntries.TwoPart
