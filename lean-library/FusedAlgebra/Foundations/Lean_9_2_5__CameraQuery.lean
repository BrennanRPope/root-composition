/-
  FusedAlgebra.Foundations.Lean_9_2_5__CameraQuery: two kinds of move, camera and query (tree 9.2.5)
  ==================================================================================================

  The SQL-type operators and the graphics-type operators do different jobs: one is about the data in the shapes,
  the other about moving the shapes around. Root Composition Language writes the split in (Dec 10, 2026).

  * A **query move** asks the data a question and leaves the shape alone: it reads a number (an intercept, a slope,
    an order gap) or answers yes or no (is unimodal, do two lines commute), or bounds a value (yield bound by unimodal maximum, join).
  * A **camera move** changes how a shape is seen without changing the shape: lifting numbers to lines, regrouping,
    setting a helix's stretch aside. The rule: **a
    camera move must say which property it keeps**, because it only counts in a proof if it keeps what is being
    tested. `Keeps f P Q` says it: P holds before the move exactly when Q holds after it. `test_after` is the step
    that uses it: test in the easier view, conclude about the original.

  Moves that do both jobs are flagged on the page: split (a camera move to turn-and-stretch that reads the two
  parts off at once), `view_as_composed_affine_maps` and its slopes setting (lift, then read slopes).

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__TryMoves
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.CameraQuery

open CircleOp Lean.Grind Moves Moves.Shortcuts Moves.TryMoves

set_option linter.unusedSectionVars false

/-! ## 1. What a camera move keeps -/

/-- The camera move f keeps the property P (read as Q after the move): P x holds exactly when Q (f x) does. -/
def Keeps {α β : Type} (f : α → β) (P : α → Prop) (Q : β → Prop) : Prop := ∀ x, Q (f x) ↔ P x

/-- The camera move f keeps equality: two things look the same after it only if they were the same. -/
def KeepsEq {α β : Type} (f : α → β) : Prop := ∀ a b, f a = f b ↔ a = b

/-- **test_after**: test after the camera move, conclude before it.
    Not an RCL move: the move test after was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `Function.Injective.eq_iff`. -/
theorem test_after {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} (h : Keeps f P Q) (x : α)
    (hq : Q (f x)) : P x := (h x).1 hq

theorem test_after_eq {α β : Type} {f : α → β} (h : KeepsEq f) {a b : α} (e : f a = f b) : a = b := (h a b).1 e

/-! ## 2. The lift keeps equality (and carries composition) -/

section Lift
variable {R : Type} [CommSemiring R]

/-- Lifting to lines keeps equality: this is what makes `yield_equal_aggregates_by_equal_affine_maps` a sound camera move. -/
theorem view_as_affine_map_keeps_eq (k : R) : KeepsEq (view_as_affine_map k) := fun _ _ => ⟨yield_equal_numbers_by_equal_affine_maps, fun h => h ▸ rfl⟩

-- `view_as_affine_map_keeps_compose`: same statement as `Moves.view_as_affine_map_compose`, kept there (one proof per fact, Dec 17, 2026).

/-- Composing with a fixed value c on the right (a right translation, axiom 6's turn) moves the shape, and keeps
    equality whenever c can be undone (some c′ with c ∘ c′ = 0): compose with c′ and you are where you started.
    Was turn_keeps_eq (the move turn was dropped in the move review, Dec 14, 2026). -/
theorem right_composition_keeps_eq {k c c' : R} (h : circK k c c' = 0) : KeepsEq (fun v => circK k v c) := by
  intro a b
  constructor
  · intro e
    have back : ∀ v, circK k (circK k v c) c' = v := fun v => by
      rw [CircleOp.circK_assoc, h]; unfold circK; constructive_ring
    have e' : circK k a c = circK k b c := e
    rw [← back a, ← back b, e']
  · intro e; rw [e]

end Lift

/-! ## 3. Setting the stretch aside: what it keeps and what it drops -/

section Aside
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- A nonzero factor can be taken back off: r·x = 0 with r ≠ 0 means x = 0. -/
private theorem eq_zero_of_mul_eq_zero {r x : K} (hr : r ≠ 0) (h : r * x = 0) : x = 0 := by
  have : r⁻¹ * (r * x) = x := by
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm r⁻¹ r, yield_equal_one_from_product_with_inverse .second _ hr, Semiring.one_mul]
  rw [← this, h]; constructive_ring

/-- With the radius never zero, the zero crossings stay where they are (first part). -/
theorem aside_keeps_zero_fst {r : K} (hr : r ≠ 0) : Keeps (scale r) (fun u => u.1 = 0) (fun v => v.1 = 0) := by
  intro u
  simp only [scale_fst]
  exact ⟨eq_zero_of_mul_eq_zero hr, fun h => by rw [h]; constructive_ring⟩

theorem aside_keeps_zero_snd {r : K} (hr : r ≠ 0) : Keeps (scale r) (fun u => u.2 = 0) (fun v => v.2 = 0) := by
  intro u
  simp only [scale_snd]
  exact ⟨eq_zero_of_mul_eq_zero hr, fun h => by rw [h]; constructive_ring⟩

/-- With the radius positive, every sign stays (which side of each axis, so which quadrant). -/
theorem aside_keeps_sign_fst {r : K} (hr : 0 < r) : Keeps (scale r) (fun u => 0 < u.1) (fun v => 0 < v.1) :=
  fun _ => stretch_aside_pos hr

theorem aside_keeps_sign_snd {r : K} (hr : 0 < r) : Keeps (scale r) (fun u => 0 < u.2) (fun v => 0 < v.2) :=
  fun _ => stretch_aside_pos hr

/-- The turning stays: r·u lies on the ray of u (the cross term vanishes, and with r > 0 the signs agree). -/
theorem aside_keeps_ray (r : K) (u : K × K) : (scale r u).1 * u.2 - (scale r u).2 * u.1 = 0 := by
  simp only [scale_fst, scale_snd]; constructive_ring

-- `aside_keeps_product` (Turning composes the same way after the move): same statement as `Moves.TryMoves.stretch_aside_cmul`, kept there (one proof per fact, Dec 17, 2026).

/-- **What it drops: the size.** A stretch of 2 multiplies the squared size by 4, so the move cannot be used to
    test a size. Kept as a bound on the move. -/
theorem aside_drops_size : size2 (scale 2 ((1 : K), (0 : K))) ≠ size2 ((1 : K), (0 : K)) := by
  intro h
  have e1 : size2 (scale 2 ((1 : K), (0 : K))) = 4 := by unfold size2 scale; simp only; constructive_ring
  have e2 : size2 ((1 : K), (0 : K)) = 1 := by unfold size2; simp only; constructive_ring
  rw [e1, e2] at h
  have : (1 : K) < 4 := by constructive_linarith
  rw [h] at this; exact OrderedFieldFacts.lt_irrefl _ this

end Aside

/-! ## 4. A query move can lose what a camera move keeps -/

/-- Reading the slope is a query, not a camera move: on the dial 0 every line has slope 1, so the slope alone
    cannot tell 1 from 2. This is why `view_as_composed_affine_maps` and its slopes setting, which lift and then read slopes, prove only slope
    statements; they do both jobs. Was: `stretch_drops_eq`. -/
theorem slope_does_not_determine_element_on_dial_zero : (view_as_affine_map (0 : Int) 1).slope = (view_as_affine_map (0 : Int) 2).slope ∧ (1 : Int) ≠ 2 := by
  constructor
  · rfl
  · decide

section Examples

/-- Using the rule: a sign tested after setting the stretch aside is a sign of the original point. -/
example (r x y : Rat) (hr : 0 < r) (h : 0 < (scale r (x, y)).1) : 0 < x :=
  test_after (aside_keeps_sign_fst hr) (x, y) h

/-- Using the rule with the lift: equal lines mean equal numbers. -/
example (k a b : Int) (h : view_as_affine_map k a = view_as_affine_map k b) : a = b := test_after_eq (view_as_affine_map_keeps_eq k) h

end Examples

end Moves.CameraQuery
