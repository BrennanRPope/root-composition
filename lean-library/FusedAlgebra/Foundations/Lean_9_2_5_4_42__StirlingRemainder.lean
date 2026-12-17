/-
# Stirling's formula with its remainder, on brackets of fractions (page 9.2.5.4.42)

Rung 3 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md). Brennan, Dec 15, 2026, on a call: "work on the bound
moves as much as we can, if there's anything they depend on, then let's work on [that]. I want to work our way
fundamental to more complex stuff."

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

theorem cast_succ' (k : Nat) : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by push_cast; rfl

/-! ## Bracket helpers -/

/-- Walk a number's build, scalings included, down to points at step n. -/
macro "holds_chain_scaled" : tactic => `(tactic| repeat (first
  | with_reducible apply sub_holds | with_reducible apply add_holds | with_reducible apply mul_holds
  | with_reducible apply neg_holds | with_reducible apply scale_holds | with_reducible apply ofRat_holds
  | apply holds_lo))

/-- An identity of numbers, scalings included, that is an identity of fractions at every step. -/
macro "bracket_ring_scaled" : tactic =>
  `(tactic| (apply equal_of_points; intro n; apply Exists.intro; apply Exists.intro; refine ⟨?ha, ?hb, ?hc⟩; (case ha => holds_chain_scaled); (case hb => holds_chain_scaled); (case hc => grind)))

theorem sub_congr {x x' y y' : Bracket} (hx : x ≈ x') (hy : y ≈ y') : sub x y ≈ sub x' y' :=
  add_congr hx (neg_congr hy)

theorem log_congr {y y' : Rat} {hy : 0 < y} {hy' : 0 < y'} (e : y = y') : log y hy = log y' hy' := by
  subst e; rfl

/-! ## The telescoping move -/

/-- `side.boundsStep X Y q`: with `.above`, X is at most Y + q; with `.below`, Y + q is at most X. -/
def _root_.Moves.LineSide.boundsStep : LineSide → Bracket → Bracket → Rat → Prop
  | .above, X, Y, q => X ≤ add Y (ofRat q)
  | .below, X, Y, q => add Y (ofRat q) ≤ X

/-- **yield bound across many steps by telescoping step bounds** (candidate move, query level).

    Layman's: if every step down a chain of numbers is at most (or at least) the drop of a staircase u, then any
    run of steps is at most (or at least) the drop of the staircase over that run: the steps in between cancel in
    pairs, like a telescope folding shut.

    Formal: for numbers D : ℕ → Bracket, fractions u : ℕ → ℚ and a side, if for every j, D j is bounded by
    D (j + 1) + (u j − u (j + 1)) on that side, then for every j and m, D j is bounded by D (j + m) + (u j − u (j + m))
    on that side. `.above`: D j ≤ D (j + m) + (u j − u (j + m)); `.below`: D (j + m) + (u j − u (j + m)) ≤ D j.

    Standard terms: telescoping sum (a sum of differences collapses to its ends); Mathlib `Finset.sum_range_sub`
    with `Finset.sum_le_sum`; in computer science, a difference of prefix sums. -/
theorem yield_bound_across_many_steps_by_telescoping_step_bounds (side : LineSide) (D : Nat → Bracket)
    (u : Nat → Rat) (h : ∀ j, side.boundsStep (D j) (D (j + 1)) (u j - u (j + 1))) :
    ∀ j m, side.boundsStep (D j) (D (j + m)) (u j - u (j + m)) := by
  intro j m
  induction m with
  | zero =>
    cases side
    · intro n; have := (D j).lo_le_hi n; simp only [add, ofRat]; grind
    · intro n; have := (D j).lo_le_hi n; simp only [add, ofRat]; grind
  | succ m ih =>
    have hs := h (j + m)
    cases side
    · have h3 : add (D (j + m)) (ofRat (u j - u (j + m))) ≤
          add (add (D (j + m + 1)) (ofRat (u (j + m) - u (j + m + 1)))) (ofRat (u j - u (j + m))) :=
        add_le_add hs (le_refl _)
      have h4 := le_trans ih h3
      intro n; have := h4 n; simp only [add, ofRat] at this ⊢; grind
    · have h3 : add (add (D (j + m + 1)) (ofRat (u (j + m) - u (j + m + 1)))) (ofRat (u j - u (j + m))) ≤
          add (D (j + m)) (ofRat (u j - u (j + m))) :=
        add_le_add hs (le_refl _)
      have h4 := le_trans h3 ih
      intro n; have := h4 n; simp only [add, ofRat] at this ⊢; grind

/-! ## The gap and its fall -/

/-- The gap at a fraction N > 0 with factorial value F > 0: log F − (N + ½)·log N + N. -/
def gapAt (N F : Rat) (hN : 0 < N) (hF : 0 < F) : Bracket :=
  add (sub (log F hF) (scale (N + 1 / 2) (log N hN))) (ofRat N)

theorem gapAt_congr {N N' F F' : Rat} {hN : 0 < N} {hF : 0 < F} {hN' : 0 < N'} {hF' : 0 < F'}
    (e1 : N = N') (e2 : F = F') : gapAt N F hN hF = gapAt N' F' hN' hF' := by
  subst e1; subst e2; rfl

/-- **The fall of the gap**: one step on, log turns times into plus, so
    gap(N) = gap(N + 1) + ((N + ½)·log((N + 1)/N) − 1), for every N > 0 and F > 0. -/
theorem gapAt_fall (N F : Rat) (hN : 0 < N) (hF : 0 < F) (hL : 0 < (N + 1) * N⁻¹) :
    gapAt N F hN hF ≈ add (gapAt (N + 1) (F * (N + 1)) (by grind) (Rat.mul_pos hF (by grind)))
      (sub (scale (N + 1 / 2) (log ((N + 1) * N⁻¹) hL)) (ofRat 1)) := by
  have hN1 : (0 : Rat) < N + 1 := by grind
  have e1 := yield_log_of_product_equal_sum_of_logs hF hN1
  have e2 : log (N + 1) hN1 ≈ add (log N hN) (log ((N + 1) * N⁻¹) hL) := by
    have hm : N * N⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have e := yield_log_of_product_equal_sum_of_logs hN hL
    rw [log_congr (y' := N + 1) (hy' := hN1) (by grind)] at e
    exact e
  have c0 : (0 : Rat) ≤ N + 1 + 1 / 2 := by grind
  -- replace the two logs of the later step by their sums
  have r : gapAt (N + 1) (F * (N + 1)) (by grind) (Rat.mul_pos hF (by grind)) ≈
      add (sub (add (log F hF) (add (log N hN) (log ((N + 1) * N⁻¹) hL)))
        (scale (N + 1 + 1 / 2) (add (log N hN) (log ((N + 1) * N⁻¹) hL)))) (ofRat (N + 1)) := by
    unfold gapAt
    refine add_congr (sub_congr (equal_trans e1 (add_congr (equal_refl _) e2))
      (scale_congr_of_nonneg c0 e2)) (equal_refl _)
  refine equal_trans ?_ (add_congr (equal_symm r) (equal_refl _))
  unfold gapAt
  bracket_ring_scaled

/-! ## Gaps at whole numbers -/

theorem nat_pos (j : Nat) : (0 : Rat) < ((j + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos j)

/-- **The Stirling gap** d(n) = log n! − (n + ½)·log n + n at n = j + 1. -/
def gap (j : Nat) : Bracket :=
  gapAt ((j + 1 : Nat) : Rat) (fact (j + 1) : Rat) (nat_pos j) (fact_cast_pos _)

/-- Robbins' fall of the gap at n = j + 1: (n + ½)·log(1 + 1/n) − 1. -/
def fall (j : Nat) : Bracket :=
  sub (scale (((j + 1 : Nat) : Rat) + 1 / 2)
    (log ((((j + 1 : Nat) : Rat) + 1) * ((j + 1 : Nat) : Rat)⁻¹) (step_pos (j + 1) (by omega)))) (ofRat 1)

theorem gap_fall (j : Nat) : gap j ≈ add (gap (j + 1)) (fall j) := by
  have e := gapAt_fall ((j + 1 : Nat) : Rat) (fact (j + 1) : Rat) (nat_pos j) (fact_cast_pos _)
    (step_pos (j + 1) (by omega))
  have g : gapAt (((j + 1 : Nat) : Rat) + 1) ((fact (j + 1) : Rat) * (((j + 1 : Nat) : Rat) + 1)) (by grind)
      (Rat.mul_pos (fact_cast_pos _) (by grind)) = gap (j + 1) := by
    unfold gap
    apply gapAt_congr
    · rw [cast_succ' (j + 1)]
    · show _ = (((j + 1 + 1) * fact (j + 1) : Nat) : Rat)
      rw [Rat.natCast_mul, cast_succ' (j + 1)]; grind
  rw [g] at e
  exact e

/-- The ceiling staircase u j = 1/(12n) and the floor staircase v j = 1/(12n + 1), n = j + 1. -/
def ceilStair (j : Nat) : Rat := (12 * ((j + 1 : Nat) : Rat))⁻¹
def floorStair (j : Nat) : Rat := (12 * ((j + 1 : Nat) : Rat) + 1)⁻¹

theorem ceilStair_nonneg (j : Nat) : 0 ≤ ceilStair j :=
  Rat.le_of_lt (yield_inverse_keeps_sign_above_zero .strict (by have := nat_pos j; grind))

theorem floorStair_nonneg (j : Nat) : 0 ≤ floorStair j :=
  Rat.le_of_lt (yield_inverse_keeps_sign_above_zero .strict (by have := nat_pos j; grind))

theorem cast_succ_le (j m : Nat) : ((j + 1 : Nat) : Rat) ≤ ((j + m + 1 : Nat) : Rat) := by
  exact_mod_cast (by omega : j + 1 ≤ j + m + 1)

theorem ceilStair_anti (j m : Nat) : ceilStair (j + m) ≤ ceilStair j :=
  inv_le_inv_of_le (by have := nat_pos j; grind) (by have := cast_succ_le j m; grind)

theorem floorStair_anti (j m : Nat) : floorStair (j + m) ≤ floorStair j :=
  inv_le_inv_of_le (by have := nat_pos j; grind) (by have := cast_succ_le j m; grind)

/-- 1/(12n + 1) − 1/(12n + 13) ≤ 1/(3(2n + 1)²) for n ≥ 1 (36(2n + 1)² ≤ (12n + 1)(12n + 13) is 23 ≤ 24n). -/
theorem floor_drop_le (j : Nat) :
    floorStair j - floorStair (j + 1) ≤
      (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹ * (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹ * 3⁻¹ := by
  unfold floorStair
  rw [cast_succ' (j + 1)]
  generalize hx : ((j + 1 : Nat) : Rat) = x
  have hx1 : (1 : Rat) ≤ x := by rw [← hx]; exact_mod_cast (by omega : 1 ≤ j + 1)
  have ha : 0 < 12 * x + 1 := by grind
  have hb : 0 < 12 * (x + 1) + 1 := by grind
  have hs : 0 < 2 * x + 1 := by grind
  have key : 36 * ((2 * x + 1) * (2 * x + 1)) ≤ (12 * x + 1) * (12 * (x + 1) + 1) := by
    have : 23 ≤ 24 * x := by grind
    have e : (12 * x + 1) * (12 * (x + 1) + 1) = 36 * ((2 * x + 1) * (2 * x + 1)) + (24 * x - 23) := by grind
    rw [e]; grind
  have hp : 0 < 36 * ((2 * x + 1) * (2 * x + 1)) := Rat.mul_pos (by decide) (Rat.mul_pos hs hs)
  have I := inv_le_inv_of_le hp key
  rw [Rat.inv_mul_rev, Rat.inv_mul_rev, Rat.inv_mul_rev] at I
  have ma : (12 * x + 1) * (12 * x + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have mb : (12 * (x + 1) + 1) * (12 * (x + 1) + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have m36 : (36 : Rat)⁻¹ = 1 / 36 := by grind
  have m3 : (3 : Rat)⁻¹ = 1 / 3 := by grind
  generalize (12 * x + 1)⁻¹ = A at *
  generalize (12 * (x + 1) + 1)⁻¹ = B at *
  generalize (2 * x + 1)⁻¹ = S at *
  have eAB : A - B = 12 * (B * A) := by grind
  grind

/-- The fall pinned between the two staircases' drops. -/
theorem fall_between (j : Nat) :
    ofRat (floorStair j - floorStair (j + 1)) ≤ fall j ∧ fall j ≤ ofRat (ceilStair j - ceilStair (j + 1)) := by
  obtain ⟨B1, B2⟩ := stirling_step (j + 1) (by omega)
  have hc : (0 : Rat) ≤ ((j + 1 : Nat) : Rat) + 1 / 2 := by have := nat_pos j; grind
  have hs : (2 * ((j + 1 : Nat) : Rat) + 1) * (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (by have := nat_pos j; grind)
  have hhalf : (((j + 1 : Nat) : Rat) + 1 / 2) * (2 * (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹) = 1 := by grind
  have hfd := floor_drop_le j
  constructor
  · intro n
    have b := B1 n
    simp only [fall, sub, add, neg, ofRat, Moves.Limits.GammaStep.scale_lo hc, Moves.Limits.GammaStep.scale_hi hc] at b ⊢
    have m := Rat.mul_le_mul_of_nonneg_left b hc
    generalize (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹ = S at *
    generalize ((j + 1 : Nat) : Rat) + 1 / 2 = c at *
    generalize (log _ _).hi n = H at *
    have e : c * (2 * S * (1 + S * S * 3⁻¹)) = (c * (2 * S)) * (1 + S * S * 3⁻¹) := by grind
    rw [e, hhalf] at m
    grind
  · intro n
    have b := B2 n
    simp only [fall, sub, add, neg, ofRat] at b ⊢
    rw [Moves.Limits.GammaStep.scale_lo hc]
    have m := Rat.mul_le_mul_of_nonneg_left b hc
    unfold ceilStair
    rw [cast_succ' (j + 1)]
    generalize (2 * ((j + 1 : Nat) : Rat) + 1)⁻¹ = S at *
    generalize ((j + 1 : Nat) : Rat) + 1 / 2 = c at *
    generalize (log _ _).lo n = H at *
    generalize (12 * ((j + 1 : Nat) : Rat))⁻¹ - (12 * (((j + 1 : Nat) : Rat) + 1))⁻¹ = W at *
    have e : c * (2 * S * (1 + W)) = (c * (2 * S)) * (1 + W) := by grind
    rw [e, hhalf] at m
    grind

/-- One step: the gap falls by at most the ceiling staircase's drop. -/
theorem gap_step_above (j : Nat) : LineSide.above.boundsStep (gap j) (gap (j + 1)) (ceilStair j - ceilStair (j + 1)) :=
  le_of_equal_le (equal_symm (gap_fall j)) (equal_refl _) (add_le_add (le_refl _) (fall_between j).2)

/-- One step: the gap falls by at least the floor staircase's drop. -/
theorem gap_step_below (j : Nat) : LineSide.below.boundsStep (gap j) (gap (j + 1)) (floorStair j - floorStair (j + 1)) :=
  le_of_equal_le (equal_refl _) (equal_symm (gap_fall j)) (add_le_add (le_refl _) (fall_between j).1)

/-- Over any run of steps: d(n) ≤ d(n + m) + (1/(12n) − 1/(12(n + m))). -/
theorem gap_run_above (j m : Nat) : gap j ≤ add (gap (j + m)) (ofRat (ceilStair j - ceilStair (j + m))) :=
  yield_bound_across_many_steps_by_telescoping_step_bounds .above gap ceilStair gap_step_above j m

/-- Over any run of steps: d(n + m) + (1/(12n + 1) − 1/(12(n + m) + 1)) ≤ d(n). -/
theorem gap_run_below (j m : Nat) : add (gap (j + m)) (ofRat (floorStair j - floorStair (j + m))) ≤ gap j :=
  yield_bound_across_many_steps_by_telescoping_step_bounds .below gap floorStair gap_step_below j m

/-! ## The number the gaps settle on -/

theorem ceilStair_small (ε : Rat) (hε : 0 < ε) : ∃ j, ceilStair j ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_ge ε⁻¹
  refine ⟨k, ?_⟩
  have hi : 0 < ε⁻¹ := Rat.inv_pos.mpr hε
  have hle : ε⁻¹ ≤ 12 * ((k + 1 : Nat) : Rat) := by
    have : (k : Rat) ≤ ((k + 1 : Nat) : Rat) := by exact_mod_cast (by omega : k ≤ k + 1)
    have := nat_pos k
    grind
  have := inv_le_inv_of_le hi hle
  rw [Rat.inv_inv] at this
  exact this

/-- The gaps as a settling run of numbers: past gap j, every later gap stays within 1/(12n) of it. -/
def gaps : OutwardAreas where
  area := gap
  tail := ceilStair
  tail_nonneg := ceilStair_nonneg
  tail_small := ceilStair_small
  settle j m h := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    constructor
    · have a := gap_run_above j k
      have := ceilStair_nonneg (j + k)
      intro n; have b := a n; simp only [add, ofRat] at b ⊢; grind
    · have a := gap_run_below j k
      have w : 0 ≤ floorStair j - floorStair (j + k) := by have := floorStair_anti j k; grind
      have := ceilStair_nonneg j
      have c := le_trans (le_add_of_zero_le (ofRat_le_ofRat w)) a
      intro n; have b := c n; simp only [add, ofRat] at b ⊢; grind

/-- **Stirling's constant** C, the number log n! − (n + ½)·log n + n settles on. -/
def stirlingConstant : Bracket := gaps.toInfinity

/-- **Stirling's formula with Robbins' remainder**: for every whole number n ≥ 1 (n = j + 1),
    C + 1/(12n + 1) ≤ log n! − (n + ½)·log n + n ≤ C + 1/(12n).

    The gap falls at every step by Robbins' step (page 9.2.5.4.41); added up, the falls telescope, so the gaps
    settle on C and stay between C plus the floor staircase and C plus the ceiling staircase. One argument for
    every n, no cases. (Robbins, 1955: log n! = (n + ½)·log n − n + log √(2π) + r_n, 1/(12n + 1) < r_n < 1/(12n);
    that C = log √(2π) is the next rung.) -/
theorem stirling_with_remainder (j : Nat) :
    add stirlingConstant (ofRat (floorStair j)) ≤ gap j ∧ gap j ≤ add stirlingConstant (ofRat (ceilStair j)) := by
  constructor
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨k, hk⟩ := ceilStair_small (ε / 2) (by grind)
    have hk' := ceilStair_anti k j
    have hv := floorStair_nonneg (j + k)
    have hvu : floorStair (j + k) ≤ ceilStair (j + k) :=
      inv_le_inv_of_le (by have := nat_pos (j + k); grind) (by grind)
    have hjk : ceilStair (j + k) ≤ ε / 2 := by rw [Nat.add_comm]; grind
    have a := (yield_area_to_end_within_tail_bound_of_area_to_infinity gaps (j + k)).2
    have b := gap_run_below j k
    have s1 : add stirlingConstant (ofRat (floorStair j)) ≤
        add (add (gap (j + k)) (ofRat (ceilStair (j + k)))) (ofRat (floorStair j)) :=
      add_le_add a (le_refl _)
    have s2 : add (add (gap (j + k)) (ofRat (floorStair j - floorStair (j + k))))
          (ofRat (ceilStair (j + k) + floorStair (j + k))) ≤
        add (gap j) (ofRat (ceilStair (j + k) + floorStair (j + k))) :=
      add_le_add b (le_refl _)
    have s3 : add (add (gap (j + k)) (ofRat (ceilStair (j + k)))) (ofRat (floorStair j)) ≤
        add (add (gap (j + k)) (ofRat (floorStair j - floorStair (j + k))))
          (ofRat (ceilStair (j + k) + floorStair (j + k))) := by
      intro n; have := (gap (j + k)).lo_le_hi n; simp only [add, ofRat]; grind
    have s4 : add (gap j) (ofRat (ceilStair (j + k) + floorStair (j + k))) ≤ add (gap j) (ofRat ε) := by
      intro n; have := (gap j).lo_le_hi n; simp only [add, ofRat]; grind
    exact le_trans s1 (le_trans s3 (le_trans s2 s4))
  · exact (yield_area_to_end_within_tail_bound_of_area_to_infinity gaps j).1

end Moves.Limits.StirlingRemainder
