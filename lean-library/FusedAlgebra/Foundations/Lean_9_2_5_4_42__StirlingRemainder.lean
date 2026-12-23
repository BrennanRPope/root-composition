/-
# Stirling's formula with its remainder, on brackets of fractions (page 9.2.5.4.42)

Rung 3 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md): the bound moves are built up from the most
fundamental pieces they depend on.

The gap d(n) = log n! − (n + ½)·log n + n falls from n to n + 1 by exactly (n + ½)·log(1 + 1/n) − 1 (log turns
times into plus), and Robbins' step (page 9.2.5.4.41) pins that fall between 1/(12n + 1) − 1/(12n + 13) and
1/(12n) − 1/(12(n + 1)). Adding the falls up (the candidate move **yield bound across many steps by telescoping
step bounds**) shows the gaps settle on one number C, and for every n ≥ 1:

    C + 1/(12n + 1) ≤ log n! − (n + ½)·log n + n ≤ C + 1/(12n).

That C = log √(2π) is the next rung. Core Lean only, no real-number type.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_41__StirlingStep
import FusedAlgebra.Foundations.Lean_9_2_5_4_40__RootOfNumber

namespace Moves.Limits.StirlingRemainder

open Moves.Limits Moves.Limits.Bracket Moves.Limits.LogAll CircleOp.E CircleOp.Cube Moves
open Moves.Limits.StirlingStep Moves.Limits.AreaLog Moves.Limits.GammaStepOfNumber Moves.Limits.ToInfinity
open Moves.Limits.GammaFractions Moves.Limits.GammaTForm

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

-- `cast_succ'`: same statement as core's `Lean.Grind.Semiring.natCast_succ`, kept there (one proof per fact, Dec 18, 2026):
-- ((k + 1 : ℕ) : α) = k + 1.

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## Bracket helpers -/

theorem log_congr {y y' : α} {hy : 0 < y} {hy' : 0 < y'} (e : y = y') : log y hy = log y' hy' := by
  subst e; rfl

/-! ## The telescoping move -/

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- `side.boundsStep X Y q`: with `.above`, X is at most Y + q; with `.below`, Y + q is at most X. -/
def _root_.Moves.LineSide.boundsStep : LineSide → Bracket α → Bracket α → α → Prop
  | .above, X, Y, q => X ≤ add Y (ofRat q)
  | .below, X, Y, q => add Y (ofRat q) ≤ X

/-- **yield bound across many steps by telescoping step bounds** (candidate move, query level; a flow move).

    Layman's: if every step down a chain of numbers is at most (or at least) the drop of a staircase u, then any
    run of steps is at most (or at least) the drop of the staircase over that run: the steps in between cancel in
    pairs, like a telescope folding shut.

    Formal: for numbers D : ℕ → Bracket, fractions u : ℕ → ℚ and a side, if for every j, D j is bounded by
    D (j + 1) + (u j − u (j + 1)) on that side, then for every j and m, D j is bounded by D (j + m) + (u j − u (j + m))
    on that side. `.above`: D j ≤ D (j + m) + (u j − u (j + m)); `.below`: D (j + m) + (u j − u (j + m)) ≤ D j.

    A flow move: it does no work of its own. It reads each step bound as a bound on one rise of D, adds the bounds up
    with `telescope_le` (`.above`) or `le_telescope` (`.below`), and folds the staircase's steps with `rsum_telescope`.

    Standard terms: telescoping sum (a sum of differences collapses to its ends); Mathlib `Finset.sum_range_sub`
    with `Finset.sum_le_sum`; in computer science, a difference of prefix sums. -/
theorem yield_bound_across_many_steps_by_telescoping_step_bounds (side : LineSide) (D : Nat → Bracket α)
    (u : Nat → α) (h : ∀ j, side.boundsStep (D j) (D (j + 1)) (u j - u (j + 1))) :
    ∀ j m, side.boundsStep (D j) (D (j + m)) (u j - u (j + m)) := by
  intro j m
  have total := Moves.Limits.Integral.rsum_telescope (fun k => u (j + k)) m
  cases side
  · have t := Moves.Limits.HalfSquare.telescope_le (fun k => D (j + k)) (fun k => u (j + (k + 1)) - u (j + k)) m
      (fun k _ n => by
        have := h (j + k) n
        simp only [add, ofRat, sub, neg, ← Nat.add_assoc] at this ⊢; constructive_linarith)
    intro n; have := t n; rw [total] at this
    simp only [add, ofRat, sub, neg, Nat.add_zero] at this ⊢; constructive_linarith
  · have t := Moves.Limits.HalfSquare.le_telescope (fun k => D (j + k)) (fun k => u (j + (k + 1)) - u (j + k)) m
      (fun k _ n => by
        have := h (j + k) n
        simp only [add, ofRat, sub, neg, ← Nat.add_assoc] at this ⊢; constructive_linarith)
    intro n; have := t n; rw [total] at this
    simp only [add, ofRat, sub, neg, Nat.add_zero] at this ⊢; constructive_linarith

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## The gap and its fall -/

/-- The gap at a fraction N > 0 with factorial value F > 0: log F − (N + ½)·log N + N. -/
def gapAt (N F : α) (hN : 0 < N) (hF : 0 < F) : Bracket α :=
  add (sub (log F hF) (scale (N + 1 / 2) (log N hN))) (ofRat N)

theorem gapAt_congr {N N' F F' : α} {hN : 0 < N} {hF : 0 < F} {hN' : 0 < N'} {hF' : 0 < F'}
    (e1 : N = N') (e2 : F = F') : gapAt N F hN hF = gapAt N' F' hN' hF' := by
  subst e1; subst e2; rfl

/-- **The fall of the gap**: one step on, log turns times into plus, so
    gap(N) = gap(N + 1) + ((N + ½)·log((N + 1)/N) − 1), for every N > 0 and F > 0. -/
theorem gapAt_fall (N F : α) (hN : 0 < N) (hF : 0 < F) (hL : 0 < (N + 1) * N⁻¹) :
    gapAt N F hN hF ≈ add (gapAt (N + 1) (F * (N + 1)) (by constructive_linarith) (OrderedFieldFacts.mul_pos hF (by constructive_linarith)))
      (sub (scale (N + 1 / 2) (log ((N + 1) * N⁻¹) hL)) (ofRat (1 : α))) := by
  have hN1 : (0 : α) < N + 1 := by constructive_linarith
  have e1 := yield_log_of_product_equal_sum_of_logs hF hN1
  have e2 : log (N + 1) hN1 ≈ add (log N hN) (log ((N + 1) * N⁻¹) hL) := by
    have hm : N * N⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hN)
    have e := yield_log_of_product_equal_sum_of_logs hN hL
    rw [log_congr (y' := N + 1) (hy' := hN1)
      (Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (N + 1) hm (by constructive_ring))] at e
    exact e
  have c0 : (0 : α) ≤ N + 1 + 1 / 2 := by constructive_linarith
  -- replace the two logs of the later step by their sums
  have r : gapAt (N + 1) (F * (N + 1)) (by constructive_linarith) (OrderedFieldFacts.mul_pos hF (by constructive_linarith)) ≈
      add (sub (add (log F hF) (add (log N hN) (log ((N + 1) * N⁻¹) hL)))
        (scale (N + 1 + 1 / 2) (add (log N hN) (log ((N + 1) * N⁻¹) hL)))) (ofRat (N + 1)) := by
    unfold gapAt
    refine add_congr (sub_congr (equal_trans e1 (add_congr (equal_refl _) e2))
      (scale_congr_of_nonneg c0 e2)) (equal_refl _)
  refine equal_trans ?_ (add_congr (equal_symm r) (equal_refl _))
  unfold gapAt
  bracket_ring

/-! ## Gaps at whole numbers -/

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem nat_pos (j : Nat) : (0 : α) < ((j + 1 : Nat) : α) := OrderedFieldFacts.natCast_pos.mpr (Nat.succ_pos j)

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **The Stirling gap** d(n) = log n! − (n + ½)·log n + n at n = j + 1. -/
def gap (j : Nat) : Bracket α :=
  gapAt ((j + 1 : Nat) : α) (fact (j + 1) : α) (nat_pos (α := α) j) (fact_cast_pos (α := α) _)

/-- Robbins' fall of the gap at n = j + 1: (n + ½)·log(1 + 1/n) − 1. -/
def fall (j : Nat) : Bracket α :=
  sub (scale (((j + 1 : Nat) : α) + 1 / 2)
    (log ((((j + 1 : Nat) : α) + 1) * ((j + 1 : Nat) : α)⁻¹) (step_pos (α := α) (j + 1) (by constructive_linarith)))) (ofRat (1 : α))

theorem gap_fall (j : Nat) : gap (α := α) j ≈ add (gap (j + 1)) (fall j) := by
  have e := gapAt_fall ((j + 1 : Nat) : α) (fact (j + 1) : α) (nat_pos (α := α) j) (fact_cast_pos (α := α) _)
    (step_pos (α := α) (j + 1) (by constructive_linarith))
  have g : gapAt (((j + 1 : Nat) : α) + 1) ((fact (j + 1) : α) * (((j + 1 : Nat) : α) + 1))
      (by have := nat_pos (α := α) j; constructive_linarith)
      (OrderedFieldFacts.mul_pos (fact_cast_pos (α := α) _) (by have := nat_pos (α := α) j; constructive_linarith)) = gap (j + 1) := by
    unfold gap
    apply gapAt_congr
    · rw [Lean.Grind.Semiring.natCast_succ (j + 1)]
    · show _ = (((j + 1 + 1) * fact (j + 1) : Nat) : α)
      rw [OrderedFieldFacts.natCast_mul, Lean.Grind.Semiring.natCast_succ (j + 1)]; constructive_linarith
  rw [g] at e
  exact e

end GenericNumber3
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The ceiling staircase u j = 1/(12n) and the floor staircase v j = 1/(12n + 1), n = j + 1. -/
def ceilStair (j : Nat) : α := (12 * ((j + 1 : Nat) : α))⁻¹
def floorStair (j : Nat) : α := (12 * ((j + 1 : Nat) : α) + 1)⁻¹

theorem ceilStair_nonneg (j : Nat) : (0 : α) ≤ ceilStair j :=
  OrderedFieldFacts.le_of_lt (yield_inverse_keeps_sign_above_zero .strict (by have := nat_pos (α := α) j; constructive_linarith))

theorem floorStair_nonneg (j : Nat) : (0 : α) ≤ floorStair j :=
  OrderedFieldFacts.le_of_lt (yield_inverse_keeps_sign_above_zero .strict (by have := nat_pos (α := α) j; constructive_linarith))

theorem cast_succ_le (j m : Nat) : ((j + 1 : Nat) : α) ≤ ((j + m + 1 : Nat) : α) :=
  OrderedFieldFacts.natCast_le_natCast_of_le (by constructive_linarith)


theorem ceilStair_anti (j m : Nat) : (ceilStair (j + m) : α) ≤ ceilStair j :=
  OrderedFieldFacts.inv_le_inv_of_le (by have := nat_pos (α := α) j; constructive_linarith) (by have := cast_succ_le (α := α) j m; constructive_linarith)

theorem floorStair_anti (j m : Nat) : (floorStair (j + m) : α) ≤ floorStair j :=
  OrderedFieldFacts.inv_le_inv_of_le (by have := nat_pos (α := α) j; constructive_linarith) (by have := cast_succ_le (α := α) j m; constructive_linarith)

/-- 1/(12n + 1) − 1/(12n + 13) ≤ 1/(3(2n + 1)²) for n ≥ 1 (36(2n + 1)² ≤ (12n + 1)(12n + 13) is 23 ≤ 24n). -/
theorem floor_drop_le (j : Nat) :
    (floorStair j : α) - floorStair (j + 1) ≤
      (2 * ((j + 1 : Nat) : α) + 1)⁻¹ * (2 * ((j + 1 : Nat) : α) + 1)⁻¹ * 3⁻¹ := by
  unfold floorStair
  rw [Lean.Grind.Semiring.natCast_succ (j + 1)]
  generalize hx : ((j + 1 : Nat) : α) = x
  have hx1 : (1 : α) ≤ x := by rw [← hx]; exact one_le_natCast (by constructive_linarith)
  have ha : 0 < 12 * x + 1 := by constructive_linarith
  have hb : 0 < 12 * (x + 1) + 1 := by constructive_linarith
  have hs : 0 < 2 * x + 1 := by constructive_linarith
  have key : 36 * ((2 * x + 1) * (2 * x + 1)) ≤ (12 * x + 1) * (12 * (x + 1) + 1) := by
    have : 23 ≤ 24 * x := by constructive_linarith
    have e : (12 * x + 1) * (12 * (x + 1) + 1) = 36 * ((2 * x + 1) * (2 * x + 1)) + (24 * x - 23) := by constructive_ring
    rw [e]; generalize 36 * ((2 * x + 1) * (2 * x + 1)) = P; constructive_linarith
  have hp : 0 < 36 * ((2 * x + 1) * (2 * x + 1)) := OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.mul_pos hs hs)
  have I := OrderedFieldFacts.inv_le_inv_of_le hp key
  rw [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev] at I
  have ma : (12 * x + 1) * (12 * x + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have mb : (12 * (x + 1) + 1) * (12 * (x + 1) + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  generalize (12 * x + 1)⁻¹ = A at *
  generalize (12 * (x + 1) + 1)⁻¹ = B at *
  generalize (2 * x + 1)⁻¹ = S at *
  have e1 : A = (12 * (x + 1) + 1) * B * A := Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-A) mb (by constructive_ring)
  have e2 : B = (12 * x + 1) * A * B := Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-B) ma (by constructive_ring)
  have eAB : A - B = 12 * (B * A) := by constructive_linarith
  constructive_linarith

end Generic
section GenericNumber4
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- The fall pinned between the two staircases' drops. -/
theorem fall_between (j : Nat) :
    ofRat (floorStair j - floorStair (j + 1)) ≤ fall (α := α) j ∧ fall (α := α) j ≤ ofRat (ceilStair j - ceilStair (j + 1)) := by
  obtain ⟨B1, B2⟩ := stirling_step (α := α) (j + 1) (by constructive_linarith)
  have hc : (0 : α) ≤ ((j + 1 : Nat) : α) + 1 / 2 := by have := nat_pos (α := α) j; constructive_linarith
  have hs : (2 * ((j + 1 : Nat) : α) + 1) * (2 * ((j + 1 : Nat) : α) + 1)⁻¹ = 1 :=
    OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by have := nat_pos (α := α) j; constructive_linarith))
  have hhalf : (((j + 1 : Nat) : α) + 1 / 2) * (2 * (2 * ((j + 1 : Nat) : α) + 1)⁻¹) = 1 := by constructive_linarith
  have hfd := floor_drop_le (α := α) j
  constructor
  · intro n
    have b := B1 n
    simp only [fall, sub, add, neg, ofRat, Moves.Limits.GammaStep.scale_lo hc, Moves.Limits.GammaStep.scale_hi hc] at b ⊢
    have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left b hc
    generalize (2 * ((j + 1 : Nat) : α) + 1)⁻¹ = S at *
    generalize ((j + 1 : Nat) : α) + 1 / 2 = c at *
    generalize (log (α := α) _ _).hi n = H at *
    have e : c * (2 * S * (1 + S * S * 3⁻¹)) = (c * (2 * S)) * (1 + S * S * 3⁻¹) := by constructive_linarith
    rw [e, hhalf] at m
    constructive_linarith
  · intro n
    have b := B2 n
    simp only [fall, sub, add, neg, ofRat] at b ⊢
    rw [Moves.Limits.GammaStep.scale_lo hc]
    have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left b hc
    unfold ceilStair
    rw [Lean.Grind.Semiring.natCast_succ (j + 1)]
    generalize (2 * ((j + 1 : Nat) : α) + 1)⁻¹ = S at *
    generalize ((j + 1 : Nat) : α) + 1 / 2 = c at *
    generalize (log (α := α) _ _).lo n = H at *
    generalize (12 * ((j + 1 : Nat) : α))⁻¹ - (12 * (((j + 1 : Nat) : α) + 1))⁻¹ = W at *
    have e : c * (2 * S * (1 + W)) = (c * (2 * S)) * (1 + W) := by constructive_linarith
    rw [e, hhalf] at m
    constructive_linarith

/-- One step: the gap falls by at most the ceiling staircase's drop. -/
theorem gap_step_above (j : Nat) : LineSide.above.boundsStep (gap (α := α) j) (gap (j + 1)) (ceilStair j - ceilStair (j + 1)) :=
  le_of_equal_le (equal_symm (gap_fall j)) (equal_refl _) (add_le_add (le_refl _) (fall_between j).2)

/-- One step: the gap falls by at least the floor staircase's drop. -/
theorem gap_step_below (j : Nat) : LineSide.below.boundsStep (gap (α := α) j) (gap (j + 1)) (floorStair j - floorStair (j + 1)) :=
  le_of_equal_le (equal_refl _) (equal_symm (gap_fall j)) (add_le_add (le_refl _) (fall_between j).1)

/-- Over any run of steps: d(n) ≤ d(n + m) + (1/(12n) − 1/(12(n + m))). -/
theorem gap_run_above (j m : Nat) : gap (α := α) j ≤ add (gap (j + m)) (ofRat (ceilStair j - ceilStair (j + m))) :=
  yield_bound_across_many_steps_by_telescoping_step_bounds .above gap ceilStair gap_step_above j m

/-- Over any run of steps: d(n + m) + (1/(12n + 1) − 1/(12(n + m) + 1)) ≤ d(n). -/
theorem gap_run_below (j m : Nat) : add (gap (j + m)) (ofRat (floorStair j - floorStair (j + m))) ≤ gap (α := α) j :=
  yield_bound_across_many_steps_by_telescoping_step_bounds .below gap floorStair gap_step_below j m

/-! ## The number the gaps settle on -/

end GenericNumber4
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem ceilStair_small (ε : α) (hε : 0 < ε) : ∃ j, ceilStair j ≤ ε := by
  obtain ⟨k, hk⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge ε⁻¹
  refine ⟨k, ?_⟩
  have hi : 0 < ε⁻¹ := OrderedFieldFacts.inv_pos.mpr hε
  have hle : ε⁻¹ ≤ 12 * ((k + 1 : Nat) : α) := by
    have : (k : α) ≤ ((k + 1 : Nat) : α) := OrderedFieldFacts.natCast_le_natCast_of_le (by constructive_linarith)
    have := nat_pos (α := α) k
    constructive_linarith
  have := OrderedFieldFacts.inv_le_inv_of_le hi hle
  rw [OrderedFieldFacts.inv_inv] at this
  exact this

end Generic
section GenericNumber5
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- The gaps as a settling run of numbers: past gap j, every later gap stays within 1/(12n) of it. -/
def gaps : OutwardAreas α where
  area := gap
  tail := ceilStair
  tail_nonneg := ceilStair_nonneg
  tail_small := ceilStair_small
  settle j m h := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    constructor
    · have a := gap_run_above (α := α) j k
      have := ceilStair_nonneg (α := α) (j + k)
      intro n; have b := a n; simp only [add, ofRat] at b ⊢; constructive_linarith
    · have a := gap_run_below (α := α) j k
      have w : (0 : α) ≤ floorStair j - floorStair (j + k) := by have := floorStair_anti (α := α) j k; constructive_linarith
      have := ceilStair_nonneg (α := α) j
      have c := le_trans (le_add_of_zero_le (ofRat_le_ofRat w)) a
      intro n; have b := c n; simp only [add, ofRat] at b ⊢; constructive_linarith

/-- **The log-factorial constant** C, the number log n! − (n + ½)·log n + n settles on. Also called Stirling's
    constant (the old name was `stirlingConstant`). -/
def logFactorialConstant : Bracket α := gaps.toInfinity

/-- **Stirling's formula with Robbins' remainder**: for every whole number n ≥ 1 (n = j + 1),
    C + 1/(12n + 1) ≤ log n! − (n + ½)·log n + n ≤ C + 1/(12n).

    The gap falls at every step by Robbins' step (page 9.2.5.4.41); added up, the falls telescope, so the gaps
    settle on C and stay between C plus the floor staircase and C plus the ceiling staircase. One argument for
    every n, no cases. (Robbins, 1955: log n! = (n + ½)·log n − n + log √(2π) + r_n, 1/(12n + 1) < r_n < 1/(12n);
    that C = log √(2π) is the next rung.) -/
theorem stirling_with_remainder (j : Nat) :
    add (logFactorialConstant (α := α)) (ofRat (floorStair j)) ≤ gap j ∧ gap j ≤ add (logFactorialConstant (α := α)) (ofRat (ceilStair j)) := by
  constructor
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨k, hk⟩ := ceilStair_small (ε / 2) (by constructive_linarith)
    have hk' := ceilStair_anti (α := α) k j
    have hv := floorStair_nonneg (α := α) (j + k)
    have hvu : (floorStair (j + k) : α) ≤ ceilStair (j + k) :=
      OrderedFieldFacts.inv_le_inv_of_le (by have := nat_pos (α := α) (j + k); constructive_linarith) (by constructive_linarith)
    have hjk : (ceilStair (j + k) : α) ≤ ε / 2 := by rw [Nat.add_comm]; constructive_linarith
    have a := (yield_area_to_end_within_tail_bound_of_area_to_infinity (gaps (α := α)) (j + k)).2
    have b := gap_run_below (α := α) j k
    have s1 : add logFactorialConstant (ofRat (floorStair j)) ≤
        add (add (gap (j + k)) (ofRat (ceilStair (j + k)))) (ofRat (floorStair j)) :=
      add_le_add a (le_refl _)
    have s2 : add (add (gap (j + k)) (ofRat (floorStair j - floorStair (j + k))))
          (ofRat (ceilStair (j + k) + floorStair (j + k))) ≤
        add (gap j) (ofRat (ceilStair (j + k) + floorStair (j + k))) :=
      add_le_add b (le_refl _)
    have s3 : add (add (gap (α := α) (j + k)) (ofRat (ceilStair (j + k)))) (ofRat (floorStair j)) ≤
        add (add (gap (j + k)) (ofRat (floorStair j - floorStair (j + k))))
          (ofRat (ceilStair (j + k) + floorStair (j + k))) := by
      intro n; have := (gap (α := α) (j + k)).lo_le_hi n; simp only [add, ofRat]; constructive_linarith
    have s4 : add (gap (α := α) j) (ofRat (ceilStair (j + k) + floorStair (j + k))) ≤ add (gap j) (ofRat ε) := by
      intro n; have := (gap (α := α) j).lo_le_hi n; simp only [add, ofRat]; constructive_linarith
    exact le_trans s1 (le_trans s3 (le_trans s2 s4))
  · exact (yield_area_to_end_within_tail_bound_of_area_to_infinity (gaps (α := α)) j).1

end GenericNumber5
end Moves.Limits.StirlingRemainder
