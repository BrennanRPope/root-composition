import FusedAlgebra.Foundations.Lean_9_2_5_4_49__SwapRisingFalling
import FusedAlgebra.Foundations.Lean_9_2_5_4_48__BetaOfNumber


/-!
# B(a, b)·Γ(a + b) = Γ(a)·Γ(b) (page 9.2.5.4.50)

Stage 6c, part 2, of rung 6 (Beta moments) on the bound ladder toward Lee–Yang (docs/LEE-YANG-BOUNDS.md).

Lay the surface t^(a+b−1)·w^(a−1)·e^(−t(1+w)) over a rectangle [x, X] × [y, Y] (`betaGammaSurface`: rising
t^(a+b)·w^a, falling e^(−t)·e^(−tw)/(tw)). Rows and columns hold the same area (page 9.2.5.4.49).

* **Each row is a Γ piece.** The line at t is Γ(b)'s height at t times Γ(a)'s piece from ty to tY
  (`row_area_equal`, by stretching the ruler by t). **Each column is a Γ piece too**: the line at w is Beta's height
  at w times Γ(a+b)'s piece from (1+w)x to (1+w)X (`col_area_equal`, stretching by 1 + w).
* **Pieces sit between pieces and wholes.** A piece is at most the whole number (`piece_le_toInfinity`) and at least
  any piece inside it (`piece_le_wider`), so rows and columns are pinned between products of pieces and wholes
  (`rows_le`, `rows_ge`, `cols_le`, `cols_ge`). No tail has to be bounded uniformly: the inner piece in each row or
  column is compared with one fixed piece.
* **Out to the quarter-plane.** Choosing the rectangle so the fixed piece is a whole step of one number, every step of
  Beta times every step of Γ(a+b) stays at most Γ(a)Γ(b), and every step of Γ(b) times every step of Γ(a) at most
  Γ(a+b)B(a, b); products of areas to infinity keep such bounds (`mul_toInfinity_le`).

Known math (Euler's Beta–Gamma relation, by Fubini and two substitutions), reframed on brackets of fractions in core
Lean; the route that never bounds a tail uniformly is the arrangement here.
-/

namespace Moves.Limits.BetaTimesGamma

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.AreaBySubstitution Moves.Limits.NegativePowers Moves.Limits.SwapOrder Moves.Limits.ExpOfLog
open Moves.Limits.GammaStepOfNumber Moves.Limits.LogAll Moves.Limits.GammaWithRate Moves.Limits.BetaOfNumber
open Moves.Limits.SwapRisingFalling CircleOp.E Moves

/-! ## Pieces inside a number built from shells -/

section Shells
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (B : ShellBounds α)

/-- A piece inside a wider piece holds no more area: [x, X] inside [i, o]. -/
theorem piece_le_wider {i x X o : α} (hi : 0 < i) (h1 : i ≤ x) (h2 : x ≤ X) (h3 : X ≤ o) :
    B.piece x X (OrderedFieldFacts.lt_of_lt_of_le hi h1) h2 ≤ B.piece i o hi (OrderedFieldFacts.le_trans h1 (OrderedFieldFacts.le_trans h2 h3)) := by
  have J1 := B.piece_join hi h1 (OrderedFieldFacts.le_trans h2 h3)
  have J2 := B.piece_join (OrderedFieldFacts.lt_of_lt_of_le hi h1) h2 h3
  have p1 : B.piece x X (OrderedFieldFacts.lt_of_lt_of_le hi h1) h2 ≤ B.piece x o (OrderedFieldFacts.lt_of_lt_of_le hi h1) (OrderedFieldFacts.le_trans h2 h3) :=
    le_of_equal_add (B.piece_nonneg _ _ _ _) J2
  have p2 : B.piece x o (OrderedFieldFacts.lt_of_lt_of_le hi h1) (OrderedFieldFacts.le_trans h2 h3) ≤ B.piece i o hi (OrderedFieldFacts.le_trans h1 (OrderedFieldFacts.le_trans h2 h3)) :=
    le_of_equal_add (B.piece_nonneg _ _ _ _) (equal_trans J1 (add_comm _ _))
  exact le_trans p1 p2

theorem tail_anti {j m : Nat} (h : j ≤ m) : B.outward.tail m ≤ B.outward.tail j := by
  show (B.nearC + B.farC) * overNext m ≤ (B.nearC + B.farC) * overNext j
  exact OrderedFieldFacts.mul_le_mul_of_nonneg_left (overNext_anti h) (by have := B.nearC_nonneg; have := B.farC_nonneg; constructive_linarith)

/-- **A piece is at most the whole area**, once the shells reach past both its ends. -/
theorem piece_le_toInfinity {x X : α} (hx : 0 < x) (hxX : x ≤ X) (J : Nat)
    (hJ : ∀ m, J ≤ m → B.inner m ≤ x ∧ X ≤ B.outer m) : B.piece x X hx hxX ≤ B.outward.toInfinity := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨J1, hJ1⟩ := B.outward.tail_small ε hε
  have hm := hJ (max J J1) (Nat.le_max_left _ _)
  have w := (yield_area_to_end_within_tail_bound_of_area_to_infinity B.outward (max J J1)).1
  have p := piece_le_wider B (B.inner_pos (max J J1)) hm.1 hxX hm.2
  have t := tail_anti B (Nat.le_max_right J J1)
  exact le_trans p (le_trans w (add_le_add (le_refl _) (ofRat_le_ofRat (OrderedFieldFacts.le_trans t hJ1))))

theorem toInfinity_nonneg : ofRat (0 : α) ≤ B.outward.toInfinity := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨j, hj⟩ := B.outward.tail_small ε hε
  have w := (yield_area_to_end_within_tail_bound_of_area_to_infinity B.outward j).1
  exact le_trans (B.piece_nonneg _ _ _ _) (le_trans w (add_le_add (le_refl _) (ofRat_le_ofRat hj)))

/-- A fraction above every step: the whole area's first upper cut plus the first tail. -/
def shellTop : α := B.outward.toInfinity.hi 0 + B.outward.tail 0

theorem step_le_top (j : Nat) : B.step j ≤ ofRat (shellTop B) := by
  have w := (yield_area_to_end_within_tail_bound_of_area_to_infinity B.outward j).1
  have t := tail_anti B (Nat.zero_le j)
  refine le_trans w (fun n => ?_)
  have a := lo_le_hi_any B.outward.toInfinity n 0
  show B.outward.toInfinity.lo n + B.outward.tail j ≤ shellTop B
  unfold shellTop
  constructive_linarith

theorem top_nonneg : 0 ≤ shellTop B := le_of_ofRat_between (B.piece_nonneg _ _ _ _) (step_le_top B 0)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- (s₁ + d₁)(s₂ + d₂) = s₁s₂ + (d₁s₂ + (s₁d₂ + d₁d₂)). -/
theorem mul_add_ofRat_add_ofRat (s1 s2 : Bracket α) (d1 d2 : α) :
    mul (add s1 (ofRat d1)) (add s2 (ofRat d2)) ≈
      add (mul s1 s2) (add (mul (ofRat d1) s2) (add (mul s1 (ofRat d2)) (ofRat (d1 * d2)))) := by
  bracket_ring

end Generic

/-- **A product of two areas to infinity is at most C** when every product of their steps is. -/
theorem mul_toInfinity_le (B1 B2 : ShellBounds α) (C : Bracket α)
    (h : ∀ j k, mul (B1.step j) (B2.step k) ≤ C) : mul B1.outward.toInfinity B2.outward.toInfinity ≤ C := by
  apply le_of_le_add_small
  intro ε hε
  have m1 := top_nonneg B1
  have m2 := top_nonneg B2
  have H0 : 0 ≤ shellTop B1 + shellTop B2 := by constructive_linarith
  obtain ⟨dp, dle⟩ := share_against H0 hε
  have δp : 0 < min 1 (ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹) :=
    HalfSquare.lt_min OrderedFieldFacts.zero_lt_one dp
  obtain ⟨j, hj⟩ := B1.outward.tail_small _ δp
  obtain ⟨k, hk⟩ := B2.outward.tail_small _ δp
  have hj1 : B1.outward.tail j ≤ 1 := OrderedFieldFacts.le_trans hj (OrderedFieldFacts.min_le_left _ _)
  have hj2 : B1.outward.tail j ≤ ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹ :=
    OrderedFieldFacts.le_trans hj (OrderedFieldFacts.min_le_right _ _)
  have hk1 : B2.outward.tail k ≤ 1 := OrderedFieldFacts.le_trans hk (OrderedFieldFacts.min_le_left _ _)
  have hk2 : B2.outward.tail k ≤ ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹ :=
    OrderedFieldFacts.le_trans hk (OrderedFieldFacts.min_le_right _ _)
  have t1 := B1.outward.tail_nonneg j
  have t2 := B2.outward.tail_nonneg k
  have w1 := (yield_area_to_end_within_tail_bound_of_area_to_infinity B1.outward j).2
  have w2 := (yield_area_to_end_within_tail_bound_of_area_to_infinity B2.outward k).2
  have P := bracket_mul_le_mul_of_nonneg (toInfinity_nonneg B1) (toInfinity_nonneg B2) w1 w2
  have E := mul_add_ofRat_add_ofRat (B1.step j) (B2.step k) (B1.outward.tail j) (B2.outward.tail k)
  have s1 := step_le_top B1 j
  have s2 := step_le_top B2 k
  have b1 : mul (ofRat (B1.outward.tail j)) (B2.step k) ≤ ofRat (B1.outward.tail j * shellTop B2) :=
    le_trans (mul_le_mul_left_of_nonneg (zero_le_ofRat t1) s2) (mul_ofRat _ _).1
  have b2 : mul (B1.step j) (ofRat (B2.outward.tail k)) ≤ ofRat (shellTop B1 * B2.outward.tail k) :=
    le_trans (bracket_mul_le_mul_of_nonneg (B1.piece_nonneg _ _ _ _) (zero_le_ofRat t2) s1 (le_refl _)) (mul_ofRat _ _).1
  refine le_trans P (le_trans E.1 (le_trans (add_le_add (h j k) (add_le_add b1 (add_le_add b2 (le_refl _)))) ?_))
  have q1 : B1.outward.tail j * shellTop B2 ≤ (ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹) * shellTop B2 :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_right hj2 m2
  have q2 : shellTop B1 * B2.outward.tail k ≤ shellTop B1 * (ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left hk2 m1
  have q3 : B1.outward.tail j * B2.outward.tail k ≤ B1.outward.tail j * 1 :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left hk1 t1
  have e : (shellTop B1 + shellTop B2 + 1) * (ε * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹) = ε / 2 := by
    have i : (2 * (shellTop B1 + shellTop B2 + 1)) * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹ = 1 :=
      OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
    have k : ε / 2 * ((2 * (shellTop B1 + shellTop B2 + 1)) * (2 * (shellTop B1 + shellTop B2 + 1))⁻¹) = ε / 2 * 1 := by
      rw [i]
    constructive_linarith
  have hd := OrderedFieldFacts.mul_nonneg H0 (OrderedFieldFacts.le_of_lt dp)
  intro n
  have c := C.lo_le_hi n
  simp only [add, ofRat]
  constructive_linarith

end Shells

/-! ## The shells reach past any two ends -/

section Reach
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

/-- The halving ends fall below any x > 0 and the unit ends rise past any X, from some step on. -/
theorem ends_reach {x : α} (hx : 0 < x) (X : α) : ∃ J, ∀ m, J ≤ m → innerEnd m ≤ x ∧ X ≤ outerEnd m := by
  have hM : 0 < max X 1 := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one (OrderedFieldFacts.le_max_right X 1)
  obtain ⟨J1, h1⟩ := overNext_small 1 (by (first | decide | constructive_ring | constructive_linarith)) x hx
  obtain ⟨J2, h2⟩ := overNext_small 1 (by (first | decide | constructive_ring | constructive_linarith)) (max X 1)⁻¹ (OrderedFieldFacts.inv_pos_of_pos hM)
  refine ⟨max J1 J2, fun m hm => ⟨?_, ?_⟩⟩
  · have a := h1 m (Nat.le_trans (Nat.le_max_left J1 J2) hm)
    have b : innerEnd (𝕜 := α) m ≤ overNext m :=
      OrderedFieldFacts.inv_le_inv_of_le (by have : (0:α) ≤ (m : α) := OrderedFieldFacts.natCast_nonneg; constructive_linarith)
        (succ_le_two_pow m)
    constructive_linarith
  · have a := h2 m (Nat.le_trans (Nat.le_max_right J1 J2) hm)
    have b := OrderedFieldFacts.inv_le_inv_of_le (overNext_pos m) (show overNext m ≤ (max X 1)⁻¹ by constructive_linarith)
    rw [OrderedFieldFacts.inv_inv] at b
    have e : (overNext (𝕜 := α) m)⁻¹ = outerEnd m := by simp only [overNext, outerEnd]; rw [OrderedFieldFacts.inv_inv]
    have mx := OrderedFieldFacts.le_max_left X 1
    constructive_linarith

/-- The doubling ends rise at least as fast as the unit ends. -/
theorem outerEnd_le_doublingEnd (j : Nat) : outerEnd (𝕜 := α) j ≤ doublingEnd j := succ_le_two_pow j

end Reach

/-! ## The surface t^(a+b)·w^a·e^(−t(1+w))/(tw) on a rectangle -/

section Surface
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (A B : Bracket α) (hA : ofRat (0 : α) ≤ A) (hB : ofRat (0 : α) ≤ B)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- The falling part e^(−t)·e^(−tw)/(tw). -/
def swapFalling (t w : α) : Bracket α := mul (ofRat (t * w)⁻¹) (mul (exp (-t)) (exp (-(t * w))))

end Generic


section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem exp_neg_nonneg {t : α} (ht : 0 ≤ t) : ofRat (0 : α) ≤ exp (-t) := (exp_neg_between_zero_and_two_over t ht).1

end Generic


theorem swapFalling_nonneg {t w : α} (ht : 0 < t) (hw : 0 < w) : ofRat (0 : α) ≤ swapFalling t w :=
  zero_le_mul (zero_le_ofRat (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos ht hw))))
    (zero_le_mul (exp_neg_nonneg (OrderedFieldFacts.le_of_lt ht)) (exp_neg_nonneg (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos ht hw))))

theorem swapFalling_falls {t w t' w' : α} (ht : 0 < t) (hw : 0 < w) (h1 : t ≤ t') (h2 : w ≤ w') :
    swapFalling t' w' ≤ swapFalling t w := by
  have tw : 0 < t * w := OrderedFieldFacts.mul_pos ht hw
  have le : t * w ≤ t' * w' := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left h2 (OrderedFieldFacts.le_of_lt ht))
    (OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le hw h2)))
  exact bracket_mul_le_mul_of_nonneg
    (zero_le_ofRat (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le tw le))))
    (zero_le_mul (exp_neg_nonneg (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le ht h1))) (exp_neg_nonneg (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le tw le))))
    (ofRat_le_ofRat (OrderedFieldFacts.inv_le_inv_of_le tw le))
    (bracket_mul_le_mul_of_nonneg (exp_neg_nonneg (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le ht h1)))
      (exp_neg_nonneg (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le tw le)))
      (exp_neg_antitone (OrderedFieldFacts.le_of_lt ht) h1) (exp_neg_antitone (OrderedFieldFacts.le_of_lt tw) le))

variable {x X y Y : α} (hx : 0 < x) (hy : 0 < y) (hxX : x ≤ X) (hyY : y ≤ Y)

/-- **The surface for Beta times Γ** on [x, X] × [y, Y]: rising t^(a+b)·w^a, falling e^(−t)·e^(−tw)/(tw). -/
def betaGammaSurface : RisingFallingSurface x X y Y where
  le_x := hxX
  le_y := hyY
  rising t w ht hw := mul (powOfNumber t (pos_of_ge hx ht.1) (add A B)) (powOfNumber w (pos_of_ge hy hw.1) A)
  falling t w _ _ := swapFalling t w
  rising_nonneg _ _ _ _ := zero_le_mul (expOfNumber_nonneg _) (expOfNumber_nonneg _)
  falling_nonneg _ _ ht hw := swapFalling_nonneg (pos_of_ge hx ht.1) (pos_of_ge hy hw.1)
  rises _ _ _ _ _ _ _ _ h1 h2 := bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _) (expOfNumber_nonneg _)
    (pow_rises (add A B) (add_nonneg hA hB) _ _ h1) (pow_rises A hA _ _ h2)
  falls _ _ _ _ ht hw _ _ h1 h2 := swapFalling_falls (pos_of_ge hx ht.1) (pos_of_ge hy hw.1) h1 h2

end Surface

/-! ## Each row is Γ(b)'s height times a piece of Γ(a); each column Beta's height times a piece of Γ(a+b) -/

section Lines
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (A B : Bracket α) (hA : ofRat (0 : α) ≤ A) (hB : ofRat (0 : α) ≤ B)

/-- t^(a+b)·w^a·e^(−t)e^(−tw)/(tw) = (t^b·e^(−t)/t)·t·((tw)^a·e^(−tw)/(tw)). -/
theorem row_height_identity {t w : α} (ht : 0 < t) (hw : 0 < w) (htw : 0 < t * w) :
    mul (mul (powOfNumber t ht (add A B)) (powOfNumber w hw A)) (swapFalling t w) ≈
      mul (mul (mul (powOfNumber t ht B) (fallingPart t)) (ofRat t))
        (mul (powOfNumber (t * w) htw A) (fallingPart (t * w))) := by
  have e1 := powOfNumber_add_equal_mul t ht A B
  have e2 := powOfNumber_mul_base A ht hw htw
  have i1 : t * t⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  refine equal_trans (mul_congr (mul_congr e1 (equal_refl _)) (equal_refl _)) ?_
  refine equal_trans ?_ (equal_symm (mul_congr (equal_refl _) (mul_congr e2 (equal_refl _))))
  unfold swapFalling fallingPart
  apply equal_of_points; intro n
  refine ⟨_, _, by holds_chain, by holds_chain, ?_⟩
  generalize t⁻¹ = u at i1 ⊢
  refine Eq.trans (Lean.Grind.Semiring.mul_one _).symm ?_
  rw [← i1]; constructive_ring

/-- (c⁻¹)^s · c^s = 1. -/
theorem inv_pow_mul_pow (S : Bracket α) {c : α} (hc : 0 < c) (hc' : 0 < c⁻¹) :
    mul (powOfNumber c⁻¹ hc' S) (powOfNumber c hc S) ≈ ofRat (1 : α) := by
  have e : powOfNumber c⁻¹ hc' S ≈ powOfNumber c hc (neg S) := by
    unfold powOfNumber
    refine expOfNumber_congr (equal_trans (mul_congr (equal_refl S) (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg c hc))) ?_)
    bracket_ring
  exact equal_trans (mul_congr e (equal_refl _)) (pow_neg_mul_pow S hc)

/-- t^(a+b)·w^a·e^(−t)e^(−tw)/(tw) = (w^a·(1+w)^(−(a+b))/w)·(1+w)·(((1+w)t)^(a+b)·e^(−(1+w)t)/((1+w)t)). -/
theorem col_height_identity {t w : α} (ht : 0 < t) (hw : 0 < w) (hc : 0 < 1 + w) (hct : 0 < (1 + w) * t) :
    mul (mul (powOfNumber t ht (add A B)) (powOfNumber w hw A)) (swapFalling t w) ≈
      mul (mul (mul (powOfNumber w hw A) (betaFalling (add A B) hw)) (ofRat (1 + w)))
        (mul (powOfNumber ((1 + w) * t) hct (add A B)) (fallingPart ((1 + w) * t))) := by
  have e1 := powOfNumber_mul_base (add A B) hc ht hct
  have ee : exp (-((1 + w) * t)) ≈ mul (exp (-t)) (exp (-(t * w))) := by
    have e : -((1 + w) * t) = -t + -(t * w) := by constructive_linarith
    rw [e]; exact BracketConstructiveReals.BracketConstructiveReal.exact (exp_add_equal_mul _ _)
  have q : w⁻¹ * (1 + w) * ((1 + w) * t)⁻¹ = (t * w)⁻¹ := by
    have i1 : (1 + w) * (1 + w)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
    rw [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev]
    have k : w⁻¹ * t⁻¹ * ((1 + w) * (1 + w)⁻¹) = w⁻¹ * t⁻¹ * 1 := by rw [i1]
    constructive_linarith
  have one := inv_pow_mul_pow (add A B) hc (one_add_inv_pos hw)
  refine equal_symm (equal_trans (mul_congr (equal_refl _) (mul_congr e1 (mul_congr (equal_refl _) ee))) ?_)
  unfold betaFalling
  have r1 : mul (mul (mul (powOfNumber w hw A) (mul (ofRat w⁻¹) (powOfNumber (1 + w)⁻¹ (one_add_inv_pos hw) (add A B))))
      (ofRat (1 + w))) (mul (mul (powOfNumber (1 + w) hc (add A B)) (powOfNumber t ht (add A B)))
        (mul (ofRat ((1 + w) * t)⁻¹) (mul (exp (-t)) (exp (-(t * w)))))) ≈
      mul (mul (powOfNumber (1 + w)⁻¹ (one_add_inv_pos hw) (add A B)) (powOfNumber (1 + w) hc (add A B)))
        (mul (mul (powOfNumber t ht (add A B)) (powOfNumber w hw A))
          (mul (ofRat (w⁻¹ * (1 + w) * ((1 + w) * t)⁻¹)) (mul (exp (-t)) (exp (-(t * w)))))) := by
    bracket_ring
  refine equal_trans r1 (equal_trans (mul_congr one (equal_refl _)) ?_)
  rw [q]
  unfold swapFalling
  bracket_ring

variable {x X y Y : α} (hx : 0 < x) (hy : 0 < y) (hxX : x ≤ X) (hyY : y ≤ Y)

theorem gamma_height_nonneg {t : α} (ht : 0 < t) : ofRat (0 : α) ≤ mul (powOfNumber t ht B) (fallingPart t) :=
  zero_le_mul (expOfNumber_nonneg _) (fallingPart_nonneg ht)

/-- **A row's area**: the line at t holds Γ(b)'s height at t times Γ(a)'s piece from ty to tY. -/
theorem row_area_equal (t : α) (ht : x ≤ t ∧ t ≤ X) :
    ((betaGammaSurface A B hA hB hx hy hxX hyY).lineAtX t ht).toBoxHeights.area ≈
      mul (mul (powOfNumber t (pos_of_ge hx ht.1) B) (fallingPart t))
        (gammaPiece A hA (OrderedFieldFacts.mul_pos (pos_of_ge hx ht.1) hy)
          (OrderedFieldFacts.mul_le_mul_of_nonneg_left hyY (OrderedFieldFacts.le_of_lt (pos_of_ge hx ht.1)))) := by
  have t0 := pos_of_ge hx ht.1
  have ty := OrderedFieldFacts.mul_pos t0 hy
  have tyY := OrderedFieldFacts.mul_le_mul_of_nonneg_left hyY (OrderedFieldFacts.le_of_lt t0)
  have hK : ofRat (0 : α) ≤ mul (mul (powOfNumber t t0 B) (fallingPart t)) (ofRat t) :=
    zero_le_mul (gamma_height_nonneg B t0) (zero_le_ofRat (OrderedFieldFacts.le_of_lt t0))
  have H := BoxHeights.area_equal_of_same_heights ((betaGammaSurface A B hA hB hx hy hxX hyY).lineAtX t ht).toBoxHeights
    (scaledHeights _ hK (linearPullback t0 hyY (gammaShape A hA ty tyY)))
    (fun w hw => row_height_identity A B t0 (pos_of_ge hy hw.1) _)
  have Sc := yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hK
    (linearPullback t0 hyY (gammaShape A hA ty tyY))
  have L := yield_equal_area_by_substitution_of_rising_falling_linear_map t0 hyY (gammaShape A hA ty tyY)
  refine equal_trans H (equal_trans Sc ?_)
  refine equal_trans (mul_assoc _ _ _) (mul_congr (equal_refl _) ?_)
  exact equal_trans (mul_ofRat_equal_scale t _) (equal_symm L)

/-- **A column's area**: the line at w holds Beta's height at w times Γ(a+b)'s piece from (1+w)x to (1+w)X. -/
theorem col_area_equal (w : α) (hw : y ≤ w ∧ w ≤ Y) :
    ((betaGammaSurface A B hA hB hx hy hxX hyY).lineAtY w hw).toBoxHeights.area ≈
      mul (mul (powOfNumber w (pos_of_ge hy hw.1) A) (betaFalling (add A B) (pos_of_ge hy hw.1)))
        (gammaPiece (add A B) (add_nonneg hA hB) (OrderedFieldFacts.mul_pos (show (0:α) < 1 + w by have := pos_of_ge hy hw.1; constructive_linarith) hx)
          (OrderedFieldFacts.mul_le_mul_of_nonneg_left hxX (show (0:α) ≤ 1 + w by have := pos_of_ge hy hw.1; constructive_linarith))) := by
  have w0 := pos_of_ge hy hw.1
  have c0 : (0:α) < 1 + w := by constructive_linarith
  have cx := OrderedFieldFacts.mul_pos c0 hx
  have cxX := OrderedFieldFacts.mul_le_mul_of_nonneg_left hxX (OrderedFieldFacts.le_of_lt c0)
  have hAB := add_nonneg hA hB
  have hK : ofRat (0 : α) ≤ mul (mul (powOfNumber w w0 A) (betaFalling (add A B) w0)) (ofRat (1 + w)) :=
    zero_le_mul (zero_le_mul (expOfNumber_nonneg _) (betaFalling_nonneg _ w0)) (zero_le_ofRat (OrderedFieldFacts.le_of_lt c0))
  have H := BoxHeights.area_equal_of_same_heights ((betaGammaSurface A B hA hB hx hy hxX hyY).lineAtY w hw).toBoxHeights
    (scaledHeights _ hK (linearPullback c0 hxX (gammaShape (add A B) hAB cx cxX)))
    (fun t ht => col_height_identity A B (pos_of_ge hx ht.1) w0 c0 _)
  have Sc := yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hK
    (linearPullback c0 hxX (gammaShape (add A B) hAB cx cxX))
  have L := yield_equal_area_by_substitution_of_rising_falling_linear_map c0 hxX (gammaShape (add A B) hAB cx cxX)
  refine equal_trans H (equal_trans Sc ?_)
  refine equal_trans (mul_assoc _ _ _) (mul_congr (equal_refl _) ?_)
  exact equal_trans (mul_ofRat_equal_scale (1 + w) _) (equal_symm L)

end Lines

/-! ## Rows and columns between pieces and whole numbers -/

section Bounds
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem sum_above (A B : Bracket α) {σa σb : α} (ha : ofRat σa ≤ A) (hb : ofRat σb ≤ B) :
    ofRat (σa + σb) ≤ add A B := fun n => by
  have p := ha n; have q := hb n; simp only [add, ofRat] at p q ⊢; constructive_linarith

theorem sum_pos {σa σb : α} (ha0 : 0 < σa) (hb0 : 0 < σb) : 0 < σa + σb := by constructive_linarith

end Generic

variable (A B : Bracket α) {σa σb : α} (ha0 : 0 < σa) (ha : ofRat σa ≤ A) (hb0 : 0 < σb) (hb : ofRat σb ≤ B)

include ha0 ha in
/-- Γ's piece on [u, v] is at most Γ. -/
theorem gamma_piece_le_gamma {hS : ofRat (0 : α) ≤ A} {u v : α} (hu : 0 < u) (huv : u ≤ v) :
    gammaPiece A hS hu huv ≤ gammaOfNumber A ha0 ha := by
  obtain ⟨J, hJ⟩ := ends_reach hu v
  exact piece_le_toInfinity (gammaShells A (zero_le_of_above ha0 ha) ha0 ha (le_wholeAbove A)) hu huv J hJ

include ha0 ha hb0 hb in
/-- Beta's piece on [u, v] is at most Beta. -/
theorem beta_piece_le_beta {hS : ofRat (0 : α) ≤ A} {hC : ofRat (0 : α) ≤ add A B} {u v : α} (hu : 0 < u) (huv : u ≤ v) :
    betaPiece A (add A B) hS hC hu huv ≤ betaOfNumber A B ha0 ha hb0 hb := by
  obtain ⟨J, hJ⟩ := ends_reach hu v
  exact piece_le_toInfinity (betaShells A B ha0 ha hb0 hb (le_wholeAbove A)) hu huv J
    (fun m hm => ⟨(hJ m hm).1, OrderedFieldFacts.le_trans (hJ m hm).2 (outerEnd_le_doublingEnd m)⟩)

include ha0 ha in
/-- Γ's pieces grow with their interval. -/
theorem gamma_piece_le_wider {hS : ofRat (0 : α) ≤ A} {i u v o : α} (hi : 0 < i) (h1 : i ≤ u) (h2 : u ≤ v) (h3 : v ≤ o)
    (hu : 0 < u) : gammaPiece A hS hu h2 ≤ gammaPiece A hS hi (OrderedFieldFacts.le_trans h1 (OrderedFieldFacts.le_trans h2 h3)) :=
  piece_le_wider (gammaShells A hS ha0 ha (le_wholeAbove A)) hi h1 h2 h3

variable {x X y Y : α} (hx : 0 < x) (hy : 0 < y) (hxX : x ≤ X) (hyY : y ≤ Y)

include hb0 hb in
/-- **Rows at most Γ(a)·(Γ(b)'s piece)**: each row is at most Γ(b)'s height times Γ(a). -/
theorem rows_le :
    (betaGammaSurface A B (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb) hx hy hxX hyY).rowAreas.area ≤
      mul (gammaOfNumber A ha0 ha) (gammaPiece B (zero_le_of_above hb0 hb) hx hxX) := by
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have hG : ofRat (0 : α) ≤ gammaOfNumber A ha0 ha := toInfinity_nonneg _
  have M := yield_area_monotone_in_curve_of_box_heights
    (betaGammaSurface A B hA hB hx hy hxX hyY).rowAreas (scaledHeights _ hG (gammaShape B hB hx hxX)) (fun t ht => by
      have E := row_area_equal A B hA hB hx hy hxX hyY t ht
      refine le_of_equal_le (equal_symm E) (equal_refl _) (le_trans (mul_le_mul_left_of_nonneg
        (gamma_height_nonneg B (pos_of_ge hx ht.1)) (gamma_piece_le_gamma A ha0 ha _ _)) (mul_comm _ _).1))
  exact le_trans M (yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hG _).1

include hb0 hb in
/-- **Rows at least (Γ(a)'s piece from Xy to xY)·(Γ(b)'s piece)**, when Xy ≤ xY. -/
theorem rows_ge (hXy : 0 < X * y) (hle : X * y ≤ x * Y) :
    mul (gammaPiece A (zero_le_of_above ha0 ha) hXy hle) (gammaPiece B (zero_le_of_above hb0 hb) hx hxX) ≤
      (betaGammaSurface A B (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb) hx hy hxX hyY).rowAreas.area := by
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have hP : ofRat (0 : α) ≤ gammaPiece A hA hXy hle := rising_falling_area_nonneg _
  have M := yield_area_monotone_in_curve_of_box_heights
    (scaledHeights _ hP (gammaShape B hB hx hxX)) (betaGammaSurface A B hA hB hx hy hxX hyY).rowAreas (fun t ht => by
      have t0 := pos_of_ge hx ht.1
      have E := row_area_equal A B hA hB hx hy hxX hyY t ht
      have W := gamma_piece_le_wider A ha0 ha (hS := hA) (OrderedFieldFacts.mul_pos t0 hy)
        (OrderedFieldFacts.mul_le_mul_of_nonneg_right ht.2 (OrderedFieldFacts.le_of_lt hy)) hle
        (OrderedFieldFacts.mul_le_mul_of_nonneg_right ht.1 (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le hy hyY))) hXy
      exact le_of_equal_le (equal_refl _) (equal_symm E) (le_trans (mul_comm _ _).1
        (mul_le_mul_left_of_nonneg (gamma_height_nonneg B t0) W)))
  exact le_trans (yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hP _).2 M

include hb0 hb in
/-- **Columns at most Γ(a+b)·(Beta's piece)**: each column is at most Beta's height times Γ(a+b). -/
theorem cols_le :
    (betaGammaSurface A B (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb) hx hy hxX hyY).colAreas.area ≤
      mul (gammaOfNumber (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb))
        (betaPiece A (add A B) (zero_le_of_above ha0 ha) (add_nonneg (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb))
          hy hyY) := by
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have hG : ofRat (0 : α) ≤ gammaOfNumber (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb) := toInfinity_nonneg _
  have M := yield_area_monotone_in_curve_of_box_heights
    (betaGammaSurface A B hA hB hx hy hxX hyY).colAreas
    (scaledHeights _ hG (betaShape A (add A B) hA (add_nonneg hA hB) hy hyY)) (fun w hw => by
      have w0 := pos_of_ge hy hw.1
      have E := col_area_equal A B hA hB hx hy hxX hyY w hw
      refine le_of_equal_le (equal_symm E) (equal_refl _) (le_trans (mul_le_mul_left_of_nonneg
        (zero_le_mul (expOfNumber_nonneg _) (betaFalling_nonneg _ w0))
        (gamma_piece_le_gamma (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb) _ _)) (mul_comm _ _).1))
  exact le_trans M (yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hG _).1

include hb0 hb in
/-- **Columns at least (Γ(a+b)'s piece from x(1+Y) to X)·(Beta's piece)**, when x(1+Y) ≤ X. -/
theorem cols_ge (hxY : 0 < x * (1 + Y)) (hle : x * (1 + Y) ≤ X) :
    mul (gammaPiece (add A B) (add_nonneg (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb)) hxY hle)
      (betaPiece A (add A B) (zero_le_of_above ha0 ha) (add_nonneg (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb))
          hy hyY) ≤
      (betaGammaSurface A B (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb) hx hy hxX hyY).colAreas.area := by
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have hAB := add_nonneg hA hB
  have hP : ofRat (0 : α) ≤ gammaPiece (add A B) hAB hxY hle := rising_falling_area_nonneg _
  have M := yield_area_monotone_in_curve_of_box_heights
    (scaledHeights _ hP (betaShape A (add A B) hA hAB hy hyY)) (betaGammaSurface A B hA hB hx hy hxX hyY).colAreas
    (fun w hw => by
      have w0 := pos_of_ge hy hw.1
      have c0 : (0:α) < 1 + w := by constructive_linarith
      have E := col_area_equal A B hA hB hx hy hxX hyY w hw
      have W := gamma_piece_le_wider (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb) (hS := hAB) (OrderedFieldFacts.mul_pos c0 hx)
        (show (1 + w) * x ≤ x * (1 + Y) by
          have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show 1 + w ≤ 1 + Y by constructive_linarith) (OrderedFieldFacts.le_of_lt hx); constructive_linarith) hle
        (show X ≤ (1 + w) * X by
          have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show 1 ≤ 1 + w by constructive_linarith) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le hx hxX)); constructive_linarith) hxY
      exact le_of_equal_le (equal_refl _) (equal_symm E) (le_trans (mul_comm _ _).1
        (mul_le_mul_left_of_nonneg (zero_le_mul (expOfNumber_nonneg _) (betaFalling_nonneg _ w0)) W)))
  exact le_trans (yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling _ hP _).2 M

end Bounds

/-! ## Out to the whole quarter-plane -/

section Assemble
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (A B : Bracket α) {σa σb : α} (ha0 : 0 < σa) (ha : ofRat σa ≤ A) (hb0 : 0 < σb) (hb : ofRat σb ≤ B)

include hb0 hb in
/-- Every Beta step times every Γ(a+b) step is at most Γ(a)·Γ(b): the columns of a rectangle that reaches the
    Γ(a+b) step in each column, then the rows. -/
theorem beta_step_mul_gamma_step_le (j k : Nat) :
    mul ((betaShells A B ha0 ha hb0 hb (le_wholeAbove A)).step j)
      ((gammaShells (add A B) (zero_le_of_above (sum_pos ha0 hb0) (sum_above A B ha hb)) (sum_pos ha0 hb0)
        (sum_above A B ha hb) (le_wholeAbove (add A B))).step k) ≤
      mul (gammaOfNumber A ha0 ha) (gammaOfNumber B hb0 hb) := by
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (doublingEnd j : α) := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = innerEnd k * (1 + Y)⁻¹ := ⟨_, rfl⟩
  have Y0 : 0 < Y := hYd ▸ doublingEnd_pos j
  have c0 : (0:α) < 1 + Y := by constructive_linarith
  have ic := OrderedFieldFacts.inv_pos_of_pos c0
  have i1 : (1 + Y) * (1 + Y)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  have hx : 0 < x := hxd ▸ OrderedFieldFacts.mul_pos (innerEnd_pos k) ic
  have ex : x * (1 + Y) = innerEnd k := by
    rw [hxd, show innerEnd k * (1 + Y)⁻¹ * (1 + Y) = innerEnd k * ((1 + Y) * (1 + Y)⁻¹) by constructive_ring, i1,
      OrderedFieldFacts.mul_one]
  have xle : x ≤ innerEnd k := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show 1 ≤ 1 + Y by constructive_linarith) (OrderedFieldFacts.le_of_lt hx); constructive_linarith
  have hxX : x ≤ outerEnd k := OrderedFieldFacts.le_trans xle (innerEnd_le_outerEnd k)
  have hy := innerEnd_pos (𝕜 := α) j
  have hyY : innerEnd j ≤ Y := hYd ▸ innerEnd_le_doublingEnd j
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have hxY : 0 < x * (1 + Y) := OrderedFieldFacts.mul_pos hx c0
  have hle : x * (1 + Y) ≤ outerEnd k := by rw [ex]; exact innerEnd_le_outerEnd k
  have CG := cols_ge A B ha0 ha hb0 hb hx hy hxX hyY hxY hle
  have S := RisingFallingSurface.row_areas_equiv_column_areas (betaGammaSurface A B hA hB hx hy hxX hyY)
  have RL := rows_le A B ha0 ha hb0 hb hx hy hxX hyY
  have hG : ofRat (0 : α) ≤ gammaOfNumber A ha0 ha := toInfinity_nonneg _
  have G := mul_le_mul_left_of_nonneg hG (gamma_piece_le_gamma B hb0 hb (hS := hB) hx hxX)
  have E := gammaPiece_ends (S := add A B) (hS := add_nonneg hA hB) ex rfl hxY hle (innerEnd_pos k)
    (innerEnd_le_outerEnd k)
  subst hYd
  refine le_trans (mul_comm _ _).1 (le_trans ?_ (le_trans CG (le_trans S.2 (le_trans RL G))))
  exact (mul_congr (equal_symm E) (equal_refl _)).1

include hb0 hb in
/-- Every Γ(b) step times every Γ(a) step is at most Γ(a+b)·B(a, b): the rows of a rectangle whose rows reach
    the Γ(a) step, then the columns. -/
theorem gamma_step_mul_gamma_step_le (j k : Nat) :
    mul ((gammaShells B (zero_le_of_above hb0 hb) hb0 hb (le_wholeAbove B)).step j)
      ((gammaShells A (zero_le_of_above ha0 ha) ha0 ha (le_wholeAbove A)).step k) ≤
      mul (gammaOfNumber (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb)) (betaOfNumber A B ha0 ha hb0 hb) := by
  have hx := innerEnd_pos (𝕜 := α) j
  have hxX := innerEnd_le_outerEnd (𝕜 := α) j
  have X0 : (0 : α) < outerEnd (𝕜 := α) j := OrderedFieldFacts.lt_of_lt_of_le hx hxX
  obtain ⟨y, hyd⟩ : ∃ y, y = innerEnd (𝕜 := α) k * (outerEnd (𝕜 := α) j)⁻¹ := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = outerEnd (𝕜 := α) k * (innerEnd (𝕜 := α) j)⁻¹ := ⟨_, rfl⟩
  have iX := OrderedFieldFacts.inv_pos_of_pos X0
  have ix := OrderedFieldFacts.inv_pos_of_pos hx
  have i1 : outerEnd (𝕜 := α) j * (outerEnd (𝕜 := α) j)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  have i2 : innerEnd (𝕜 := α) j * (innerEnd (𝕜 := α) j)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  have hy : 0 < y := hyd ▸ OrderedFieldFacts.mul_pos (innerEnd_pos k) iX
  have hyY : y ≤ Y := by
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.inv_le_inv_of_le hx hxX) (OrderedFieldFacts.le_of_lt (innerEnd_pos k))
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right (innerEnd_le_outerEnd k) (OrderedFieldFacts.le_of_lt ix)
    rw [hyd, hYd]; exact OrderedFieldFacts.le_trans a b
  have e1 : outerEnd (𝕜 := α) j * y = innerEnd (𝕜 := α) k := by
    rw [hyd, show outerEnd (𝕜 := α) j * (innerEnd (𝕜 := α) k * (outerEnd (𝕜 := α) j)⁻¹) = innerEnd (𝕜 := α) k * (outerEnd (𝕜 := α) j * (outerEnd (𝕜 := α) j)⁻¹) by
      constructive_ring, i1, OrderedFieldFacts.mul_one]
  have e2 : innerEnd (𝕜 := α) j * Y = outerEnd (𝕜 := α) k := by
    rw [hYd, show innerEnd (𝕜 := α) j * (outerEnd (𝕜 := α) k * (innerEnd (𝕜 := α) j)⁻¹) = outerEnd (𝕜 := α) k * (innerEnd (𝕜 := α) j * (innerEnd (𝕜 := α) j)⁻¹) by
      constructive_ring, i2, OrderedFieldFacts.mul_one]
  have hXy : 0 < outerEnd (𝕜 := α) j * y := OrderedFieldFacts.mul_pos X0 hy
  have hle : outerEnd (𝕜 := α) j * y ≤ innerEnd (𝕜 := α) j * Y := by rw [e1, e2]; exact innerEnd_le_outerEnd k
  have hA := zero_le_of_above ha0 ha
  have hB := zero_le_of_above hb0 hb
  have RG := rows_ge A B ha0 ha hb0 hb hx hy hxX hyY hXy hle
  have S := RisingFallingSurface.row_areas_equiv_column_areas (betaGammaSurface A B hA hB hx hy hxX hyY)
  have CL := cols_le A B ha0 ha hb0 hb hx hy hxX hyY
  have hG : ofRat (0 : α) ≤ gammaOfNumber (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb) := toInfinity_nonneg _
  have Bt := mul_le_mul_left_of_nonneg hG (beta_piece_le_beta A B ha0 ha hb0 hb
    (hS := hA) (hC := add_nonneg hA hB) hy hyY)
  have E := gammaPiece_ends (S := A) (hS := hA) e1 e2 hXy hle (innerEnd_pos k) (innerEnd_le_outerEnd k)
  refine le_trans (mul_comm _ _).1 (le_trans ?_ (le_trans RG (le_trans S.1 (le_trans CL Bt))))
  exact (mul_congr (equal_symm E) (equal_refl _)).1

include hb0 hb in
/-- **The Beta–Gamma relation for numbers a, b > 0**: Γ(a)·Γ(b) = Γ(a + b)·B(a, b).

    Layman's: lay the surface t^(a+b−1)·w^(a−1)·e^(−t(1+w)) over a rectangle. Each row is Γ(b)'s height times a
    piece of Γ(a), each column Beta's height times a piece of Γ(a+b), and rows and columns hold the same area
    (page 9.2.5.4.49). Pick the rectangle so the pieces in one direction are whole steps of one number; the other
    direction is then at most the whole of the other. Steps of Beta times steps of Γ(a+b) stay at most Γ(a)Γ(b), and
    steps of Γ(b) times steps of Γ(a) stay at most Γ(a+b)B(a, b), so the two products are equal.

    Formal: for brackets A ≥ σa > 0 and B ≥ σb > 0, `gammaOfNumber A · gammaOfNumber B ≈ gammaOfNumber (A + B) ·
    betaOfNumber A B`, with B(a, b) = ∫₀^∞ w^(a−1)(1+w)^(−(a+b)) dw. Familiar name: the Beta function identity
    B(a, b) = Γ(a)Γ(b)/Γ(a+b) (Euler). Mathlib: `Complex.Gamma_mul_Gamma_eq_betaIntegral` (Beta on [0, 1]). -/
theorem gamma_mul_gamma_equal_gamma_of_sum_mul_beta :
    mul (gammaOfNumber A ha0 ha) (gammaOfNumber B hb0 hb) ≈
      mul (gammaOfNumber (add A B) (sum_pos ha0 hb0) (sum_above A B ha hb)) (betaOfNumber A B ha0 ha hb0 hb) := by
  have P1 := mul_toInfinity_le (betaShells A B ha0 ha hb0 hb (le_wholeAbove A))
    (gammaShells (add A B) (zero_le_of_above (sum_pos ha0 hb0) (sum_above A B ha hb)) (sum_pos ha0 hb0)
      (sum_above A B ha hb) (le_wholeAbove (add A B))) _ (beta_step_mul_gamma_step_le A B ha0 ha hb0 hb)
  have P2 := mul_toInfinity_le (gammaShells B (zero_le_of_above hb0 hb) hb0 hb (le_wholeAbove B))
    (gammaShells A (zero_le_of_above ha0 ha) ha0 ha (le_wholeAbove A)) _ (gamma_step_mul_gamma_step_le A B ha0 ha hb0 hb)
  exact ⟨le_trans (mul_comm _ _).1 P2, le_trans (mul_comm _ _).1 P1⟩

end Assemble

end Moves.Limits.BetaTimesGamma
