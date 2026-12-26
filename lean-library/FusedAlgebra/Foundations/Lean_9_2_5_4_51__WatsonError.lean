import FusedAlgebra.Foundations.Lean_9_2_5_4_50__BetaTimesGamma

/-!
# Watson's lemma with its error (page 9.2.5.4.51)

Rung 7 of the bound ladder toward Lee–Yang (docs/LEE-YANG-BOUNDS.md).

A curve on t > 0 that stays within K·t^(λ+N−1)·e^(−xt) of the main height Σ_{n<N} aₙ·t^(λ+n−1)·e^(−xt) has an area
out to infinity, and that area is within K·x^(−(λ+N))·Γ(λ+N) of Σ_{n<N} aₙ·x^(−(λ+n))·Γ(λ+n)
(`LaplaceExpansionSetting.yield_area_to_infinity_within_error_of_main_sum`). Four pieces, built from the moves the library has:

* **The comparison test** (candidate move `yield_area_to_infinity_within_dominating_area_to_infinity`): pieces of any
  sign, each between minus and plus the pieces of a curve held by shell bounds, settle out to infinity, and the area
  they settle on sits between minus and plus the dominating curve's.
* **Stretched shells** (`Stretch.stretch`, `Stretch.stretch_toInfinity`): a curve M·f(cx) inherits f's shells with
  its ends divided by c, and its area to infinity is M times f's. With page 9.2.5.4.47 this makes t^(s−1)·e^(−xt)
  a stretch of Γ's shells, with area x^(−s)·Γ(s) (`rateShells_toInfinity`).
* **Signed sums of box heights** (`addHeights`, `negHeights`, `scaleHeights`, `smulHeights`): areas add, negate and
  scale with the heights, so the main sum's area is the sum of the term areas.
* **Closeness through sums and signed multiples** (`Within`, `within_add`, `within_mul`): the curve's area out to step
  j is within a fixed constant over j + 1 of the main sum out to infinity plus the remainder out to infinity, which
  pins both the area to infinity and the bound.

No real numbers: every height, area and bound is a bracket of fractions. One global proof for every λ ≥ σ > 0, every
x > 0, every N and every fraction coefficient; no case split.

Known math (Watson's lemma, here in the form with an explicit error bound valid for every x > 0, as in Olver's
treatment), reframed on brackets of fractions in core Lean.
-/

namespace Moves.Limits.WatsonError

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.BoxAreas Moves.Limits.GammaOfNumber Moves.Limits.GammaTForm Moves.Limits.GammaWithRate
open Moves.Limits.NegativePowers Moves.Limits.AreaBySubstitution Moves.Limits.SwapOrder Moves.Limits.Integral
open CircleOp.E Moves Moves.Limits.PowerOfNumber Moves.Limits.GammaStepOfNumber Moves.Limits.ExpOfLog

section WatsonGeneric
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽] [OrderedFieldFacts.WholeNumbersUnbounded 𝔽]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

/-- **Pieces held by shell bounds**: areas of any sign over every piece [x, y] with x > 0, joining like areas, each
    between minus and plus the dominating curve's piece. -/
structure DominatedPieces (D : ShellBounds 𝔽) where
  piece : (x y : 𝔽) → 0 < x → x ≤ y → Bracket 𝔽
  piece_join : ∀ {x y z : 𝔽} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z),
    piece x z hx (OrderedFieldFacts.le_trans hxy hyz) ≈ add (piece x y hx hxy) (piece y z (OrderedFieldFacts.lt_of_lt_of_le hx hxy) hyz)
  above_neg : ∀ x y hx hxy, neg (D.piece x y hx hxy) ≤ piece x y hx hxy
  below : ∀ x y hx hxy, piece x y hx hxy ≤ D.piece x y hx hxy

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- −x ≤ −y when y ≤ x. -/
theorem neg_le_neg {x y : Bracket α} (h : y ≤ x) : neg x ≤ neg y := fun n => by
  have := h n; simp only [neg]; constructive_linarith

end Generic

namespace DominatedPieces

variable {D : ShellBounds 𝔽} (G : DominatedPieces D)

def step (j : Nat) : Bracket 𝔽 := G.piece (D.inner j) (D.outer j) (D.inner_pos j) (D.inner_le_outer j)

theorem step_split (j d : Nat) :
    G.step (j + d) ≈ add (G.piece (D.inner (j + d)) (D.inner j) (D.inner_pos (j + d)) (D.inner_anti j d))
      (add (G.step j) (G.piece (D.outer j) (D.outer (j + d)) (D.outer_pos j) (D.outer_mono j d))) :=
  equal_trans (G.piece_join (D.inner_pos (j + d)) (D.inner_anti j d)
      (OrderedFieldFacts.le_trans (D.inner_le_outer j) (D.outer_mono j d)))
    (add_congr (equal_refl _) (G.piece_join (D.inner_pos j) (D.inner_le_outer j) (D.outer_mono j d)))

theorem step_settle (j m : Nat) (h : j ≤ m) :
    G.step j ≤ add (G.step m) (ofRat ((D.nearC + D.farC) * overNext j)) ∧
      G.step m ≤ add (G.step j) (ofRat ((D.nearC + D.farC) * overNext j)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have sp := G.step_split j d
  have I1 := D.near_band j d
  have O1 := D.far_band j d
  have I0 := le_trans (neg_le_neg I1) (G.above_neg _ _ (D.inner_pos (j + d)) (D.inner_anti j d))
  have O0 := le_trans (neg_le_neg O1) (G.above_neg _ _ (D.outer_pos j) (D.outer_mono j d))
  have I2 := le_trans (G.below _ _ (D.inner_pos (j + d)) (D.inner_anti j d)) I1
  have O2 := le_trans (G.below _ _ (D.outer_pos j) (D.outer_mono j d)) O1
  have c1 := D.nearC_nonneg
  have c2 := D.farC_nonneg
  have p1 : (0 : 𝔽) ≤ _ := yield_product_keeps_sign_above_zero .weak c1 (OrderedFieldFacts.le_of_lt (overNext_pos (j + d)))
  have p2 : (0 : 𝔽) ≤ _ := yield_product_keeps_sign_above_zero .weak c2 (OrderedFieldFacts.le_of_lt (overNext_pos (j + d)))
  constructor
  · refine le_trans ?_ (add_le_add sp.2 (le_refl _))
    intro n
    have a := I0 n; have b := O0 n; have c := (G.step j).lo_le_hi n
    simp only [add, ofRat, neg] at a b c ⊢
    constructive_linarith
  · refine le_trans sp.1 ?_
    intro n
    have a := I2 n; have b := O2 n; have c := (G.step j).lo_le_hi n
    simp only [add, ofRat] at a b c ⊢
    constructive_linarith

/-- **The dominated area out to both ends**: steps j with the dominating curve's own tail. -/
def outward : OutwardAreas 𝔽 where
  area := G.step
  tail j := (D.nearC + D.farC) * overNext j
  tail_nonneg := D.outward.tail_nonneg
  tail_small := D.outward.tail_small
  settle := G.step_settle

theorem step_le_dominating (j : Nat) : G.step j ≤ D.step j := G.below _ _ _ _

theorem neg_dominating_le_step (j : Nat) : neg (D.step j) ≤ G.step j := G.above_neg _ _ _ _

end DominatedPieces

/-- **yield area to infinity within dominating area to infinity** (candidate move).

    Layman's: if a curve, which may dip below zero, never strays further from zero than a second curve whose area out
    to infinity is known, then the first curve's area out to infinity exists too, and it is no further from zero than
    the second curve's.
    Formal: for pieces G(x, y) that join like areas with −D(x, y) ≤ G(x, y) ≤ D(x, y), D held by shell bounds,
    the areas of G out to each end settle on a number T with −∫D ≤ T ≤ ∫D.
    Standard terms: comparison test for improper integrals (analysis); |∫f| ≤ ∫g when |f| ≤ g; Mathlib
    `MeasureTheory.norm_integral_le_of_norm_le`.
    A flow move: each side is the pieces' own bound at every end (`step_le_dominating`, `neg_dominating_le_step`),
    carried out to infinity by the one shared step `le_of_le_at_ends_within_tails` (page 9.2.5.4.17).
    Example: the remainder in Watson's lemma, held by K·t^(λ+N−1)·e^(−xt), which is how page 9.2.5.4.51 bounds it. -/
theorem yield_area_to_infinity_within_dominating_area_to_infinity {D : ShellBounds 𝔽} (G : DominatedPieces D) :
    G.outward.toInfinity ≤ D.outward.toInfinity ∧ neg D.outward.toInfinity ≤ G.outward.toInfinity := by
  -- a flow: each side is the order at every end (the pieces' own bound) carried out to infinity
  have hsmall : ∀ ε : 𝔽, 0 < ε → ∃ j, D.outward.tail j + D.outward.tail j ≤ ε := fun ε hε => by
    obtain ⟨j, hj⟩ := D.outward.tail_small (ε / 2) (by constructive_linarith)
    refine ⟨j, ?_⟩
    generalize D.outward.tail j = T at hj ⊢
    have e : ε / 2 + ε / 2 = ε := by constructive_linarith
    constructive_linarith
  constructor
  · exact le_of_le_at_ends_within_tails G.step D.step D.outward.tail D.outward.tail
      (fun j => (yield_area_to_end_within_tail_bound_of_area_to_infinity G.outward j).2) G.step_le_dominating
      (fun j => (yield_area_to_end_within_tail_bound_of_area_to_infinity D.outward j).1) hsmall
  · exact le_of_le_at_ends_within_tails (fun j => neg (D.step j)) G.step D.outward.tail D.outward.tail
      (fun j n => by
        have := (yield_area_to_end_within_tail_bound_of_area_to_infinity D.outward j).1 n
        change (D.step j).lo n ≤ D.outward.toInfinity.hi n + D.outward.tail j at this
        show -(D.outward.toInfinity.hi n) ≤ -((D.step j).lo n) + D.outward.tail j
        constructive_linarith)
      G.neg_dominating_le_step (fun j => (yield_area_to_end_within_tail_bound_of_area_to_infinity G.outward j).1) hsmall

/-! ## Shells stretched by a ruler and scaled by a constant -/

/-- M · q ≤ (M's first upper cut) · q, for M ≥ 0 and a fraction q ≥ 0. -/
theorem mul_ofRat_le_first_cut {M : Bracket 𝔽} (hM : ofRat (0 : 𝔽) ≤ M) {q : 𝔽} (hq : 0 ≤ q) :
    mul M (ofRat q) ≤ ofRat (M.hi 0 * q) :=
  le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg hM (fun _ => by simp only [ofRat]; constructive_linarith) (fun n => lo_le_hi_any M n 0) (le_refl _))

namespace Stretch

/-- A piece depends only on its two ends. -/
theorem piece_ends (B : ShellBounds 𝔽) {x x' y y' : 𝔽} (ex : x = x') (ey : y = y') (hx : 0 < x) (hxy : x ≤ y)
    (hx' : 0 < x') (hxy' : x' ≤ y') : B.piece x y hx hxy ≈ B.piece x' y' hx' hxy' := by
  subst ex; subst ey; exact equal_refl _

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem stretch_le {c : α} (hc : 0 < c) (x y : α) (h : x ≤ y) : x * c⁻¹ ≤ y * c⁻¹ :=
  OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hc))

theorem stretch_back {c : α} (hc : 0 < c) (x : α) : c * (x * c⁻¹) = x := by
  have : c * c⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hc)
  rw [show c * (x * c⁻¹) = x * (c * c⁻¹) by constructive_ring, this, OrderedFieldFacts.mul_one]

end Generic

variable (B : ShellBounds 𝔽) {c : 𝔽} (hc : 0 < c) (M : Bracket 𝔽) (hM : ofRat (0 : 𝔽) ≤ M)
  (P : (x y : 𝔽) → 0 < x → x ≤ y → Bracket 𝔽)
  (hP : ∀ x y hx hxy, P x y hx hxy ≈ mul M (B.piece (c * x) (c * y) (OrderedFieldFacts.mul_pos hc hx)
    (OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy (OrderedFieldFacts.le_of_lt hc))))

include hc in
theorem stretch_inner_pos (j : Nat) : 0 < B.inner j * c⁻¹ := OrderedFieldFacts.mul_pos (B.inner_pos j) (OrderedFieldFacts.inv_pos_of_pos hc)


include hc hP in
/-- A stretched piece between stretched ends is M times the original piece. -/
theorem stretch_piece {x y : 𝔽} (hx : 0 < x) (hxy : x ≤ y) :
    P (x * c⁻¹) (y * c⁻¹) (OrderedFieldFacts.mul_pos hx (OrderedFieldFacts.inv_pos_of_pos hc)) (stretch_le hc x y hxy) ≈ mul M (B.piece x y hx hxy) :=
  equal_trans (hP _ _ _ _) (mul_congr (equal_refl _)
    (piece_ends B (stretch_back hc x) (stretch_back hc y) _ _ hx hxy))

include hM hP in
/-- **Shells stretched by a ruler c and scaled by M ≥ 0**: pieces P(x, y) = M · B(cx, cy), with ends B's ends over
    c and constants M's first upper cut times B's. -/
def stretch : ShellBounds 𝔽 where
  piece := P
  piece_nonneg x y hx hxy := le_of_equal_le (equal_refl _) (equal_symm (hP x y hx hxy))
    (zero_le_mul hM (B.piece_nonneg _ _ _ _))
  piece_join hx hxy hyz := equal_trans (hP _ _ _ _) (equal_trans (mul_congr (equal_refl _) (B.piece_join _ _ _))
    (equal_trans (mul_add _ _ _) (add_congr (equal_symm (hP _ _ _ _)) (equal_symm (hP _ _ _ _)))))
  piece_zero x hx := le_of_equal_le (equal_symm (hP _ _ _ _)) (equal_refl _)
    (le_trans (mul_le_mul_left_of_nonneg hM (B.piece_zero _ _))
      (le_trans (mul_ofRat_le_first_cut hM OrderedFieldFacts.le_refl) (fun _ => by simp only [ofRat]; constructive_linarith)))
  inner j := B.inner j * c⁻¹
  outer j := B.outer j * c⁻¹
  inner_pos := stretch_inner_pos B hc
  inner_succ_le j := stretch_le hc _ _ (B.inner_succ_le j)
  inner_le_outer j := stretch_le hc _ _ (B.inner_le_outer j)
  outer_le_succ j := stretch_le hc _ _ (B.outer_le_succ j)
  nearC := M.hi 0 * B.nearC
  farC := M.hi 0 * B.farC
  nearC_nonneg := OrderedFieldFacts.mul_nonneg (hM 0) B.nearC_nonneg
  farC_nonneg := OrderedFieldFacts.mul_nonneg (hM 0) B.farC_nonneg
  near_shell k := by
    have E := stretch_piece B hc M P hP (B.inner_pos (k + 1)) (B.inner_succ_le k)
    have d0 : (0 : 𝔽) ≤ overNext k - overNext (k + 1) := by
      have := overNext_anti (𝕜 := 𝔽) (Nat.le_succ k); constructive_linarith
    refine le_of_equal_le (equal_symm E) (equal_refl _)
      (le_trans (mul_le_mul_left_of_nonneg hM (B.near_shell k)) (le_trans
        (mul_ofRat_le_first_cut hM (OrderedFieldFacts.mul_nonneg B.nearC_nonneg d0)) (fun _ => by simp only [ofRat]; constructive_linarith)))
  far_shell k := by
    have E := stretch_piece B hc M P hP (B.outer_pos k) (B.outer_le_succ k)
    have d0 : (0 : 𝔽) ≤ overNext k - overNext (k + 1) := by
      have := overNext_anti (𝕜 := 𝔽) (Nat.le_succ k); constructive_linarith
    refine le_of_equal_le (equal_symm E) (equal_refl _)
      (le_trans (mul_le_mul_left_of_nonneg hM (B.far_shell k)) (le_trans
        (mul_ofRat_le_first_cut hM (OrderedFieldFacts.mul_nonneg B.farC_nonneg d0)) (fun _ => by simp only [ofRat]; constructive_linarith)))

include hM hP in
/-- **The stretched area out to infinity** is M times the original: ∫₀^∞ M·f(ct) dt over shells = M · ∫ f, with
    the 1/c of the substitution carried in M. -/
theorem stretch_toInfinity :
    (stretch B hc M hM P hP).outward.toInfinity ≈ mul M B.outward.toInfinity := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have w := yield_area_to_end_within_tail_bound_of_area_to_infinity B.outward j
  have t0 := B.outward.tail_nonneg j
  have E : (stretch B hc M hM P hP).outward.area j ≈ mul M (B.outward.area j) :=
    stretch_piece B hc M P hP (B.inner_pos j) (B.inner_le_outer j)
  have tl : (stretch B hc M hM P hP).outward.tail j = M.hi 0 * B.outward.tail j := by
    show (M.hi 0 * B.nearC + M.hi 0 * B.farC) * overNext j = M.hi 0 * ((B.nearC + B.farC) * overNext j)
    constructive_linarith
  rw [tl]
  exact ⟨le_of_equal_le (equal_symm E) (equal_refl _) (mul_le_add_of_le_add hM t0 w.1),
    le_trans (mul_le_add_of_le_add hM t0 w.2) (add_le_add E.2 (le_refl _))⟩

end Stretch

/-! ## Sums, negatives and nonnegative multiples of box heights -/

section Linear

variable {a b : 𝔽}

theorem gridSum_add (f g : 𝔽 → 𝔽 → 𝔽) (n : Nat) :
    gridSum a b (fun x y => f x y + g x y) n = gridSum a b f n + gridSum a b g n := by
  unfold gridSum; rw [← rsum_add]; apply rsum_congr; intro k _; dsimp only; constructive_ring

/-- **The sum of two box heights**: floors and ceilings add, each precision of the sum walking both precisions. -/
def addHeights (B1 B2 : BoxHeights a b) : BoxHeights a b where
  le := B1.le
  height t ht := add (B1.height t ht) (B2.height t ht)
  floor m x y := B1.floor (diagonalPair m).1 x y + B2.floor (diagonalPair m).2 x y
  ceiling m x y := B1.ceiling (diagonalPair m).1 x y + B2.ceiling (diagonalPair m).2 x y
  floor_ok m x y h1 h2 h3 t ht ht1 ht2 :=
    le_trans (add_ofRat _ _).2 (add_le_add (B1.floor_ok _ x y h1 h2 h3 t ht ht1 ht2) (B2.floor_ok _ x y h1 h2 h3 t ht ht1 ht2))
  ceiling_ok m x y h1 h2 h3 t ht ht1 ht2 :=
    le_trans (add_le_add (B1.ceiling_ok _ x y h1 h2 h3 t ht ht1 ht2) (B2.ceiling_ok _ x y h1 h2 h3 t ht ht1 ht2)) (add_ofRat _ _).1
  closes ε hε := by
    obtain ⟨N1, h1⟩ := B1.closes (ε / 2) (by constructive_linarith)
    obtain ⟨N2, h2⟩ := B2.closes (ε / 2) (by constructive_linarith)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    obtain ⟨m1, k1⟩ := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    obtain ⟨m2, k2⟩ := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    obtain ⟨m, hm⟩ := diagonalPair_onto m1 m2
    refine ⟨m, ?_⟩
    rw [gridSum_add, gridSum_add, hm]
    constructive_linarith

/-- **The negative of box heights**: floors become minus the ceilings and ceilings minus the floors. -/
def negHeights (B : BoxHeights a b) : BoxHeights a b where
  le := B.le
  height t ht := neg (B.height t ht)
  floor m x y := -1 * B.ceiling m x y
  ceiling m x y := -1 * B.floor m x y
  floor_ok m x y h1 h2 h3 t ht ht1 ht2 := by
    have := neg_le_neg (B.ceiling_ok m x y h1 h2 h3 t ht ht1 ht2)
    intro n; have := this n; simp only [neg, ofRat] at this ⊢; constructive_linarith
  ceiling_ok m x y h1 h2 h3 t ht ht1 ht2 := by
    have := neg_le_neg (B.floor_ok m x y h1 h2 h3 t ht ht1 ht2)
    intro n; have := this n; simp only [neg, ofRat] at this ⊢; constructive_linarith
  closes ε hε := by
    obtain ⟨N, h⟩ := B.closes ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, k⟩ := h n hn
    refine ⟨m, ?_⟩
    rw [gridSum_mul_left, gridSum_mul_left]
    constructive_linarith

/-- **c ≥ 0 times box heights**: floors and ceilings scale by c. -/
def scaleHeights (c : 𝔽) (hc : 0 ≤ c) (B : BoxHeights a b) : BoxHeights a b where
  le := B.le
  height t ht := mul (ofRat c) (B.height t ht)
  floor m x y := c * B.floor m x y
  ceiling m x y := c * B.ceiling m x y
  floor_ok m x y h1 h2 h3 t ht ht1 ht2 :=
    le_of_equal_le (mul_ofRat_equal _ _) (equal_refl _)
      (mul_le_mul_left_of_nonneg (fun _ => by simp only [ofRat]; constructive_linarith) (B.floor_ok m x y h1 h2 h3 t ht ht1 ht2))
  ceiling_ok m x y h1 h2 h3 t ht ht1 ht2 :=
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
      (mul_le_mul_left_of_nonneg (fun _ => by simp only [ofRat]; constructive_linarith) (B.ceiling_ok m x y h1 h2 h3 t ht ht1 ht2))
  closes ε hε := by
    obtain ⟨p, hp⟩ := share_against hc hε
    obtain ⟨N, h⟩ := B.closes _ p
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, k⟩ := h n hn
    refine ⟨m, ?_⟩
    rw [gridSum_mul_left, gridSum_mul_left]
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left k hc
    constructive_linarith

/-- **The box-height setting of yield equal area of sum and sum of areas.** -/
theorem area_addHeights (B1 B2 : BoxHeights a b) : (addHeights B1 B2).area ≈ add B1.area B2.area := by
  apply BoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have f1 := grid_floor_le_area_of B1 _ (fun x y h1 h2 h3 => B1.floor_ok (diagonalPair m).1 x y h1 h2 h3) n
  have f2 := grid_floor_le_area_of B2 _ (fun x y h1 h2 h3 => B2.floor_ok (diagonalPair m).2 x y h1 h2 h3) n
  have c1 := area_le_grid_ceiling_of B1 _ (fun x y h1 h2 h3 => B1.ceiling_ok (diagonalPair m).1 x y h1 h2 h3) n
  have c2 := area_le_grid_ceiling_of B2 _ (fun x y h1 h2 h3 => B2.ceiling_ok (diagonalPair m).2 x y h1 h2 h3) n
  show ofRat (gridSum a b (fun x y => _ + _) n) ≤ _ ∧ _ ≤ ofRat (gridSum a b (fun x y => _ + _) n)
  rw [gridSum_add, gridSum_add]
  exact ⟨le_trans (add_ofRat _ _).2 (add_le_add f1 f2), le_trans (add_le_add c1 c2) (add_ofRat _ _).1⟩

/-- **The area of the negative is the negative of the area.** -/
theorem area_negHeights (B : BoxHeights a b) : (negHeights B).area ≈ neg B.area := by
  apply BoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have f1 := grid_floor_le_area_of B _ (fun x y h1 h2 h3 => B.floor_ok m x y h1 h2 h3) n
  have c1 := area_le_grid_ceiling_of B _ (fun x y h1 h2 h3 => B.ceiling_ok m x y h1 h2 h3) n
  show ofRat (gridSum a b (fun x y => -1 * _) n) ≤ _ ∧ _ ≤ ofRat (gridSum a b (fun x y => -1 * _) n)
  rw [gridSum_mul_left, gridSum_mul_left]
  have g1 := neg_le_neg c1; have g2 := neg_le_neg f1
  constructor
  · intro k; have := g1 k; simp only [neg, ofRat] at this ⊢; constructive_linarith
  · intro k; have := g2 k; simp only [neg, ofRat] at this ⊢; constructive_linarith

/-- **The box-height setting of yield equal area of scaled curve and scaled area**, for a fraction c ≥ 0. -/
theorem area_scaleHeights (c : 𝔽) (hc : 0 ≤ c) (B : BoxHeights a b) :
    (scaleHeights c hc B).area ≈ mul (ofRat c) B.area := by
  apply BoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have f1 := grid_floor_le_area_of B _ (fun x y h1 h2 h3 => B.floor_ok m x y h1 h2 h3) n
  have c1 := area_le_grid_ceiling_of B _ (fun x y h1 h2 h3 => B.ceiling_ok m x y h1 h2 h3) n
  have h0 : ofRat (0 : 𝔽) ≤ ofRat c := fun _ => by simp only [ofRat]; constructive_linarith
  show ofRat (gridSum a b (fun x y => c * _) n) ≤ _ ∧ _ ≤ ofRat (gridSum a b (fun x y => c * _) n)
  rw [gridSum_mul_left, gridSum_mul_left]
  exact ⟨le_of_equal_le (mul_ofRat_equal _ _) (equal_refl _) (mul_le_mul_left_of_nonneg h0 f1),
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _) (mul_le_mul_left_of_nonneg h0 c1)⟩

end Linear

/-! ## Within: two numbers within a fraction of each other, and how sums, negatives and multiples carry it -/

section Within

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

attribute [local instance] maxOfLe

/-- X and Y within t of each other, both ways. -/
def Within (X Y : Bracket α) (t : α) : Prop := X ≤ add Y (ofRat t) ∧ Y ≤ add X (ofRat t)

theorem within_congr {X X' Y Y' : Bracket α} {t : α} (hX : X ≈ X') (hY : Y ≈ Y') (h : Within X Y t) :
    Within X' Y' t :=
  ⟨le_of_equal_le hX (add_congr hY (equal_refl _)) h.1, le_of_equal_le hY (add_congr hX (equal_refl _)) h.2⟩

theorem within_mono {X Y : Bracket α} {t t' : α} (h : Within X Y t) (ht : t ≤ t') : Within X Y t' :=
  ⟨le_trans h.1 (add_le_add (le_refl _) (fun _ => by simp only [ofRat]; constructive_linarith)),
   le_trans h.2 (add_le_add (le_refl _) (fun _ => by simp only [ofRat]; constructive_linarith))⟩

theorem within_add {X1 Y1 X2 Y2 : Bracket α} {t1 t2 : α} (h1 : Within X1 Y1 t1) (h2 : Within X2 Y2 t2) :
    Within (add X1 X2) (add Y1 Y2) (t1 + t2) := by
  constructor
  · intro n; have a := h1.1 n; have b := h2.1 n; simp only [add, ofRat] at a b ⊢; constructive_linarith
  · intro n; have a := h1.2 n; have b := h2.2 n; simp only [add, ofRat] at a b ⊢; constructive_linarith

theorem within_neg {X Y : Bracket α} {t : α} (h : Within X Y t) : Within (neg X) (neg Y) t := by
  constructor
  · intro n; have a := h.2 n; simp only [add, neg, ofRat] at a ⊢; constructive_linarith
  · intro n; have a := h.1 n; simp only [add, neg, ofRat] at a ⊢; constructive_linarith

/-- a·X is −((−a)·X). -/
theorem mul_ofRat_equal_neg_mul_neg (a : α) (X : Bracket α) : mul (ofRat a) X ≈ neg (mul (ofRat (-a)) X) := by
  bracket_ring

/-- The absolute value of a fraction: a or −a, whichever is at least 0. -/
def absValue (a : α) : α := max a (-a)

theorem absValue_nonneg (a : α) : 0 ≤ absValue a := by
  unfold absValue
  by_cases h : 0 ≤ a
  · exact OrderedFieldFacts.le_trans h (OrderedFieldFacts.le_max_left a (-a))
  · have : 0 ≤ -a := by have := OrderedFieldFacts.lt_of_not_le h; constructive_linarith
    exact OrderedFieldFacts.le_trans this (OrderedFieldFacts.le_max_right a (-a))

end Generic

theorem within_scale {X Y : Bracket 𝔽} {t c : 𝔽} (hc : 0 ≤ c) (ht : 0 ≤ t) (h : Within X Y t) :
    Within (mul (ofRat c) X) (mul (ofRat c) Y) (c * t) :=
  ⟨mul_le_add_of_le_add (fun _ => by simp only [ofRat]; constructive_linarith) ht h.1,
   mul_le_add_of_le_add (fun _ => by simp only [ofRat]; constructive_linarith) ht h.2⟩

/-- **A signed multiple keeps within**: a·X and a·Y within absValue(a)·t. -/
theorem within_mul {X Y : Bracket 𝔽} {t : 𝔽} (a : 𝔽) (ht : 0 ≤ t) (h : Within X Y t) :
    Within (mul (ofRat a) X) (mul (ofRat a) Y) (absValue a * t) := by
  by_cases ha : 0 ≤ a
  · rw [show absValue a = a from OrderedFieldFacts.max_eq_left (by constructive_linarith)]; exact within_scale ha ht h
  · rw [show absValue a = -a from HalfSquare.max_eq_right (by have := OrderedFieldFacts.lt_of_not_le ha; constructive_linarith)]
    exact within_congr (equal_symm (mul_ofRat_equal_neg_mul_neg a X)) (equal_symm (mul_ofRat_equal_neg_mul_neg a Y))
      (within_neg (within_scale (by constructive_linarith) ht h))

end Within

/-! ## Rate shells: t^(s−1)·e^(−xt) as stretched Γ shells -/

section Rate

variable (S : Bracket 𝔽) (hS : ofRat (0 : 𝔽) ≤ S) {σ : 𝔽} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) {x : 𝔽} (hx : 0 < x)

/-- Pieces of t^(s−1)·e^(−xt) over touching intervals add up. -/
theorem gammaRatePiece_join {p q r : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    gammaRatePiece S hS hx hp (OrderedFieldFacts.le_trans hpq hqr) ≈
      add (gammaRatePiece S hS hx hp hpq) (gammaRatePiece S hS hx (OrderedFieldFacts.lt_of_lt_of_le hp hpq) hqr) :=
  yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _ (fun _ _ _ => equal_refl _)
    (fun _ _ _ => equal_refl _)

/-- k·x^(−s) is at least 0 for k ≥ 0. -/
theorem rate_scale_nonneg {k : 𝔽} (hk : 0 ≤ k) : ofRat (0 : 𝔽) ≤ mul (ofRat k) (powOfNumber x hx (neg S)) :=
  zero_le_mul (fun _ => by simp only [ofRat]; constructive_linarith) (expOfNumber_nonneg _)

include hx in
/-- k times a piece of t^(s−1)e^(−xt) is k·x^(−s) times the Γ piece over the stretched ends. -/
theorem rate_piece_equal_scaled_gamma_piece (k : 𝔽) {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (h1 : 0 < x * p)
    (h2 : x * p ≤ x * q) :
    mul (ofRat k) (gammaRatePiece S hS hx hp hpq) ≈
      mul (mul (ofRat k) (powOfNumber x hx (neg S))) (gammaPiece S hS h1 h2) := by
  have G := gamma_piece_equal_scaled_rate_piece S hS hx hp hpq h1 h2
  have N := pow_neg_mul_pow S hx
  refine equal_symm (equal_trans (mul_congr (equal_refl _) G) ?_)
  have r : mul (mul (ofRat k) (powOfNumber x hx (neg S))) (mul (powOfNumber x hx S) (gammaRatePiece S hS hx hp hpq)) ≈
      mul (ofRat k) (mul (mul (powOfNumber x hx (neg S)) (powOfNumber x hx S)) (gammaRatePiece S hS hx hp hpq)) := by
    bracket_ring
  exact equal_trans r (mul_congr (equal_refl _) (equal_trans (mul_congr N (equal_refl _)) (one_mul_equal _)))

/-- **Rate shells**: k·t^(s−1)·e^(−xt) as Γ's shells stretched by the ruler x and scaled by k·x^(−s). -/
def rateShells (k : 𝔽) (hk : 0 ≤ k) : ShellBounds 𝔽 :=
  Stretch.stretch (gammaShells S hS hσ0 hσ (le_wholeAbove S)) hx (mul (ofRat k) (powOfNumber x hx (neg S)))
    (rate_scale_nonneg S hx hk) (fun _ _ hp hpq => mul (ofRat k) (gammaRatePiece S hS hx hp hpq))
    (fun _ _ hp hpq => rate_piece_equal_scaled_gamma_piece S hS hx k hp hpq _ _)

/-- **The rate shells out to infinity**: ∫₀^∞ k·t^(s−1)e^(−xt) dt = k·x^(−s)·Γ(s). -/
theorem rateShells_toInfinity (k : 𝔽) (hk : 0 ≤ k) :
    (rateShells S hS hσ0 hσ hx k hk).outward.toInfinity ≈
      mul (mul (ofRat k) (powOfNumber x hx (neg S))) (gammaOfNumber S hσ0 hσ) :=
  Stretch.stretch_toInfinity _ hx _ _ _ _

end Rate

/-! ## A curve on the half-line -/

variable (𝔽) in
/-- **A curve on the half-line t > 0**, given by its heights and by box heights on every piece [p, q], p > 0. -/
structure HalfLineCurve where
  height : (t : 𝔽) → 0 < t → Bracket 𝔽
  box : ∀ {p q : 𝔽}, 0 < p → p ≤ q → BoxHeights p q
  box_height : ∀ {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (t : 𝔽) (ht : p ≤ t ∧ t ≤ q) (ht0 : 0 < t),
    (box hp hpq).height t ht ≈ height t ht0

namespace HalfLineCurve

variable (F : HalfLineCurve 𝔽)

/-- The area under the curve on [p, q]. -/
def piece (p q : 𝔽) (hp : 0 < p) (hpq : p ≤ q) : Bracket 𝔽 := (F.box hp hpq).area

/-- Pieces over touching intervals add up. -/
theorem piece_join {p q r : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    F.piece p r hp (OrderedFieldFacts.le_trans hpq hqr) ≈ add (F.piece p q hp hpq) (F.piece q r (OrderedFieldFacts.lt_of_lt_of_le hp hpq) hqr) :=
  yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _
    (fun t ht ht1 => equal_trans (F.box_height _ _ t ht1 (OrderedFieldFacts.lt_of_lt_of_le hp ht1.1))
      (equal_symm (F.box_height _ _ t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1))))
    (fun t ht ht2 => equal_trans (F.box_height _ _ t ht2 (OrderedFieldFacts.lt_of_lt_of_le (OrderedFieldFacts.lt_of_lt_of_le hp hpq) ht2.1))
      (equal_symm (F.box_height _ _ t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1))))

end HalfLineCurve

/-! ## Signed multiples of box heights -/

section Signed

variable {p q : 𝔽}

/-- **a times box heights, a of any sign**: scale by a when a ≥ 0, else the negative of scaling by −a. -/
def smulHeights (a : 𝔽) (B : BoxHeights p q) : BoxHeights p q :=
  if h : 0 ≤ a then scaleHeights a h B else negHeights (scaleHeights (-a) (by constructive_linarith) B)

theorem smulHeights_height (a : 𝔽) (B : BoxHeights p q) (t : 𝔽) (ht : p ≤ t ∧ t ≤ q) :
    (smulHeights a B).height t ht ≈ mul (ofRat a) (B.height t ht) := by
  unfold smulHeights
  split
  · exact equal_refl _
  · exact equal_symm (mul_ofRat_equal_neg_mul_neg a _)

theorem smulHeights_area (a : 𝔽) (B : BoxHeights p q) : (smulHeights a B).area ≈ mul (ofRat a) B.area := by
  unfold smulHeights
  split
  · exact area_scaleHeights _ _ B
  · exact equal_trans (area_negHeights _) (equal_trans (neg_congr (area_scaleHeights _ _ B))
      (equal_symm (mul_ofRat_equal_neg_mul_neg a _)))

end Signed

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- (A + B) + (C + D) = (A + C) + (B + D). -/
theorem add_add_swap_middle (A B C D : Bracket α) : add (add A B) (add C D) ≈ add (add A C) (add B D) := by
  bracket_ring

end Generic

/-- Sums of equal terms are equal. -/
theorem bsum_congr {g g' : Nat → Bracket 𝔽} (h : ∀ n, g n ≈ g' n) : ∀ k, bsum g k ≈ bsum g' k
  | 0 => equal_refl _
  | k + 1 => add_congr (bsum_congr h k) (h k)

/-! ## The setting of the Laplace-transform expansion (Watson's lemma) -/

/-- **The setting of the Laplace-transform expansion** (Watson's lemma; the old name was `WatsonSetting`): a starting power λ ≥ σ > 0, a rate x > 0, fraction coefficients a₀, a₁, ...,
    a number of terms N and an error constant K ≥ 0, in any ordered field (used here with fractions, `𝔽`). -/
structure LaplaceExpansionSetting (α : Type) [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] where
  L : Bracket α
  σ : α
  σ_pos : 0 < σ
  σ_le : ofRat σ ≤ L
  x : α
  x_pos : 0 < x
  a : Nat → α
  N : Nat
  K : α
  K_nonneg : 0 ≤ K

namespace LaplaceExpansionSetting

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast

variable (W : LaplaceExpansionSetting α)

/-- The n-th power λ + n. -/
def expo (n : Nat) : Bracket α := add W.L (ofRat (n : α))

theorem expo_ge (n : Nat) : ofRat W.σ ≤ W.expo n := fun m => by
  have h := W.σ_le m
  have : (0 : α) ≤ (n : α) := OrderedFieldFacts.natCast_nonneg
  simp only [expo, add, ofRat] at h ⊢; constructive_linarith

end Generic

variable (W : LaplaceExpansionSetting 𝔽)

theorem expo_nonneg (n : Nat) : ofRat (0 : 𝔽) ≤ W.expo n := zero_le_of_above W.σ_pos (W.expo_ge n)

/-- The height t^(λ+n−1)·e^(−xt). -/
def rateHeight (n : Nat) (t : 𝔽) (ht : 0 < t) : Bracket 𝔽 := mul (powOfNumber t ht (W.expo n)) (rateFalling W.x t)

/-- Box heights of t^(λ+n−1)·e^(−xt) on [p, q]. -/
def rateBox (n : Nat) {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) : BoxHeights p q :=
  (gammaRateShape (W.expo n) (W.expo_nonneg n) W.x_pos hp hpq).toBoxHeights

/-- The area of t^(λ+n−1)·e^(−xt) on [p, q]. -/
def ratePiece (n : Nat) {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) : Bracket 𝔽 :=
  gammaRatePiece (W.expo n) (W.expo_nonneg n) W.x_pos hp hpq

/-- The main height Σ_{n<k} aₙ·t^(λ+n−1)·e^(−xt). -/
def mainAt (t : 𝔽) (ht : 0 < t) (k : Nat) : Bracket 𝔽 := bsum (fun n => mul (ofRat (W.a n)) (W.rateHeight n t ht)) k

/-- The main area Σ_{n<k} aₙ·∫_p^q t^(λ+n−1)·e^(−xt) dt. -/
def mainPiece {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (k : Nat) : Bracket 𝔽 :=
  bsum (fun n => mul (ofRat (W.a n)) (W.ratePiece n hp hpq)) k

/-- The error height K·t^(λ+N−1)·e^(−xt). -/
def errorAt (t : 𝔽) (ht : 0 < t) : Bracket 𝔽 := mul (ofRat W.K) (W.rateHeight W.N t ht)

/-- Box heights of the main sum, built term by term. -/
def mainHeights {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) : Nat → BoxHeights p q
  | 0 => scaleHeights 0 OrderedFieldFacts.le_refl (W.rateBox 0 hp hpq)
  | k + 1 => addHeights (mainHeights hp hpq k) (smulHeights (W.a k) (W.rateBox k hp hpq))

theorem mainHeights_height {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (t : 𝔽) (ht : p ≤ t ∧ t ≤ q) (ht0 : 0 < t) :
    ∀ k, (W.mainHeights hp hpq k).height t ht ≈ W.mainAt t ht0 k
  | 0 => zero_mul_equal _
  | k + 1 => add_congr (mainHeights_height hp hpq t ht ht0 k) (smulHeights_height _ _ t ht)

theorem mainHeights_area {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) :
    ∀ k, (W.mainHeights hp hpq k).area ≈ W.mainPiece hp hpq k
  | 0 => equal_trans (area_scaleHeights _ _ _) (zero_mul_equal _)
  | k + 1 => equal_trans (area_addHeights _ _) (add_congr (mainHeights_area hp hpq k) (smulHeights_area _ _))

theorem mainPiece_join {p q r : 𝔽} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    ∀ k, W.mainPiece hp (OrderedFieldFacts.le_trans hpq hqr) k ≈
      add (W.mainPiece hp hpq k) (W.mainPiece (OrderedFieldFacts.lt_of_lt_of_le hp hpq) hqr k)
  | 0 => by show ofRat (0 : 𝔽) ≈ add (ofRat (0 : 𝔽)) (ofRat (0 : 𝔽)); bracket_ring
  | k + 1 => by
    have I := mainPiece_join hp hpq hqr k
    have J := mul_congr (equal_refl (ofRat (W.a k))) (gammaRatePiece_join (W.expo k) (W.expo_nonneg k) W.x_pos hp hpq hqr)
    have D := mul_add (ofRat (W.a k)) (W.ratePiece k hp hpq) (W.ratePiece k (OrderedFieldFacts.lt_of_lt_of_le hp hpq) hqr)
    refine equal_trans (add_congr I (equal_trans J D)) ?_
    exact add_add_swap_middle _ _ _ _

/-- Shells of t^(λ+n−1)·e^(−xt) (scaled by 1). -/
def termShells (n : Nat) : ShellBounds 𝔽 :=
  rateShells (W.expo n) (W.expo_nonneg n) W.σ_pos (W.expo_ge n) W.x_pos 1 (by constructive_linarith)

/-- Shells of the error curve K·t^(λ+N−1)·e^(−xt). -/
def errorShells : ShellBounds 𝔽 :=
  rateShells (W.expo W.N) (W.expo_nonneg W.N) W.σ_pos (W.expo_ge W.N) W.x_pos W.K W.K_nonneg

end LaplaceExpansionSetting

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- (A + B) − (C + D) = (A − C) + (B − D). -/
theorem sub_add_add (A B C D : Bracket α) : sub (add A B) (add C D) ≈ add (sub A C) (sub B D) := by
  bracket_ring

/-- A ≤ (A + B) + C when −C ≤ B. -/
theorem le_add_add_of_neg_le {A B C : Bracket α} (h : neg C ≤ B) : A ≤ add (add A B) C := fun n => by
  have a := h n; have b := lo_le_hi_any A n n
  simp only [add, neg] at a ⊢; constructive_linarith

end Generic

/-! ## Watson's lemma -/

namespace LaplaceExpansionSetting

variable (W : LaplaceExpansionSetting 𝔽)

/-- **Watson's hypothesis**: at every t > 0 the curve and the main height Σ aₙ·t^(λ+n−1)·e^(−xt) are within the
    error height K·t^(λ+N−1)·e^(−xt) of each other. -/
def Hugs (F : HalfLineCurve 𝔽) : Prop :=
  ∀ t (ht : 0 < t), F.height t ht ≤ add (W.mainAt t ht W.N) (W.errorAt t ht) ∧
    W.mainAt t ht W.N ≤ add (F.height t ht) (W.errorAt t ht)

variable {W} {F : HalfLineCurve 𝔽} (hF : W.Hugs F)

include hF in
/-- The area under the curve is at most the main area plus the error area. -/
theorem piece_le_main_add_error {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) :
    F.piece p q hp hpq ≤ add (W.mainPiece hp hpq W.N) (mul (ofRat W.K) (W.ratePiece W.N hp hpq)) :=
  le_of_equal_le (equal_refl _)
    (equal_trans (area_addHeights _ _) (add_congr (W.mainHeights_area hp hpq W.N) (area_scaleHeights _ _ _)))
    (yield_area_monotone_in_curve_of_box_heights (F.box hp hpq)
      (addHeights (W.mainHeights hp hpq W.N) (scaleHeights W.K W.K_nonneg (W.rateBox W.N hp hpq)))
      (fun t ht => le_of_equal_le (equal_symm (F.box_height hp hpq t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1)))
        (equal_symm (add_congr (W.mainHeights_height hp hpq t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1) W.N) (equal_refl _)))
        (hF t (OrderedFieldFacts.lt_of_lt_of_le hp ht.1)).1))

include hF in
/-- The main area is at most the area under the curve plus the error area. -/
theorem main_le_piece_add_error {p q : 𝔽} (hp : 0 < p) (hpq : p ≤ q) :
    W.mainPiece hp hpq W.N ≤ add (F.piece p q hp hpq) (mul (ofRat W.K) (W.ratePiece W.N hp hpq)) :=
  le_of_equal_le (W.mainHeights_area hp hpq W.N) (area_scaleHeights _ _ _ |> fun e =>
      equal_trans (area_addHeights _ _) (add_congr (equal_refl _) e))
    (yield_area_monotone_in_curve_of_box_heights (W.mainHeights hp hpq W.N)
      (addHeights (F.box hp hpq) (scaleHeights W.K W.K_nonneg (W.rateBox W.N hp hpq)))
      (fun t ht => le_of_equal_le (equal_symm (W.mainHeights_height hp hpq t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1) W.N))
        (equal_symm (add_congr (F.box_height hp hpq t ht (OrderedFieldFacts.lt_of_lt_of_le hp ht.1)) (equal_refl _)))
        (hF t (OrderedFieldFacts.lt_of_lt_of_le hp ht.1)).2))

/-- **The remainder**: the area under the curve less the main area, on every piece, held by the error shells. -/
def remainder : DominatedPieces W.errorShells where
  piece p q hp hpq := sub (F.piece p q hp hpq) (W.mainPiece hp hpq W.N)
  piece_join hp hpq hqr := equal_trans (add_congr (F.piece_join hp hpq hqr) (neg_congr (W.mainPiece_join hp hpq hqr W.N)))
    (sub_add_add _ _ _ _)
  above_neg p q hp hpq := fun n => by
    have a := main_le_piece_add_error hF hp hpq n
    show -(mul (ofRat W.K) (W.ratePiece W.N hp hpq)).hi n ≤ _
    simp only [sub, add, neg] at a ⊢; constructive_linarith
  below p q hp hpq := fun n => by
    have a := piece_le_main_add_error hF hp hpq n
    show _ ≤ (mul (ofRat W.K) (W.ratePiece W.N hp hpq)).hi n
    simp only [sub, add, neg] at a ⊢; constructive_linarith

end LaplaceExpansionSetting

namespace LaplaceExpansionSetting

variable (W : LaplaceExpansionSetting 𝔽)

/-- The constant in the main sum's tail: Σ_{n<k} absValue(aₙ)·(nearC + farC) of the n-th shells. -/
def mainConst : Nat → 𝔽
  | 0 => 0
  | k + 1 => mainConst k + absValue (W.a k) * ((W.termShells k).nearC + (W.termShells k).farC)

/-- `mainConst` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem mainConst_eq_aggregate (n : Nat) : mainConst W n = (CircleOp.chain 0 ((List.range n).map fun k =>
    absValue (W.a k) * ((W.termShells k).nearC + (W.termShells k).farC))).aggregate :=
  Moves.running_sum_eq_aggregate (mainConst W) _ rfl (fun _ => rfl) n

theorem mainConst_nonneg : ∀ k, 0 ≤ W.mainConst k := fun k => by
  rw [eq_rsum W.mainConst _ rfl (fun _ => rfl) k]
  refine rsum_property (fun a : 𝔽 => 0 ≤ a) OrderedFieldFacts.le_refl (fun _ _ => OrderedFieldFacts.add_nonneg) _ k fun k _ => ?_
  have := (W.termShells k).nearC_nonneg; have := (W.termShells k).farC_nonneg
  exact OrderedFieldFacts.mul_nonneg (absValue_nonneg (W.a k)) (by constructive_linarith)

/-- The main sum of areas out to infinity, Σ_{n<k} aₙ · ∫₀^∞ t^(λ+n−1)e^(−xt) dt, over the shells. -/
def mainToInfinity (k : Nat) : Bracket 𝔽 :=
  bsum (fun n => mul (ofRat (W.a n)) (W.termShells n).outward.toInfinity) k

/-- **The main area out to step j is within mainConst/(j+1) of its value out to infinity.** -/
theorem main_within (j : Nat) : ∀ k,
    Within (W.mainPiece (W.errorShells.inner_pos j) (W.errorShells.inner_le_outer j) k) (W.mainToInfinity k)
      (W.mainConst k * overNext j)
  | 0 => by
    show Within (ofRat (0 : 𝔽)) (ofRat (0 : 𝔽)) (0 * overNext j)
    exact ⟨fun _ => by simp only [add, ofRat]; constructive_linarith, fun _ => by simp only [add, ofRat]; constructive_linarith⟩
  | k + 1 => by
    have I := main_within j k
    have w := yield_area_to_end_within_tail_bound_of_area_to_infinity (W.termShells k).outward j
    have w1 : Within (W.ratePiece k (W.errorShells.inner_pos j) (W.errorShells.inner_le_outer j))
        (W.termShells k).outward.toInfinity (((W.termShells k).nearC + (W.termShells k).farC) * overNext j) :=
      within_congr (one_mul_equal _) (equal_refl _) w
    have t0 : 0 ≤ ((W.termShells k).nearC + (W.termShells k).farC) * overNext j := (W.termShells k).outward.tail_nonneg j
    refine within_mono (within_add I (within_mul (W.a k) t0 w1)) ?_
    simp only [mainConst]; constructive_linarith

/-- The constant of the whole tail: the main sum's and the error shells'. -/
def tailConst : 𝔽 := W.mainConst W.N + (W.errorShells.nearC + W.errorShells.farC)

theorem tailConst_nonneg : 0 ≤ W.tailConst := by
  have := W.mainConst_nonneg W.N; have := W.errorShells.nearC_nonneg; have := W.errorShells.farC_nonneg
  simp only [tailConst]; constructive_linarith

variable {W} {F : HalfLineCurve 𝔽} (hF : W.Hugs F)

/-- The area under the curve out to step j: from the error shells' inner end to their outer end. -/
def curveStep (j : Nat) : Bracket 𝔽 :=
  F.piece (W.errorShells.inner j) (W.errorShells.outer j) (W.errorShells.inner_pos j) (W.errorShells.inner_le_outer j)

/-- The value the curve's areas settle on: the main sum out to infinity plus the remainder out to infinity. -/
def settleValue : Bracket 𝔽 := add (W.mainToInfinity W.N) (remainder hF).outward.toInfinity

/-- **Every step of the curve is within tailConst/(j+1) of the value it settles on.** -/
theorem curve_within (j : Nat) :
    Within (curveStep (W := W) (F := F) j) (settleValue hF) (W.tailConst * overNext j) := by
  have m := W.main_within j W.N
  have g := yield_area_to_end_within_tail_bound_of_area_to_infinity (remainder hF).outward j
  have e : add (W.mainPiece (W.errorShells.inner_pos j) (W.errorShells.inner_le_outer j) W.N)
      ((remainder hF).outward.area j) ≈ curveStep (W := W) (F := F) j :=
    add_sub_equal _ _
  refine within_mono (within_congr e (equal_refl _) (within_add m g)) ?_
  show W.mainConst W.N * overNext j + (W.errorShells.nearC + W.errorShells.farC) * overNext j ≤ _
  simp only [tailConst]; constructive_linarith

/-- **The curve's areas out to both ends**, settling with tail 2·tailConst/(j+1). -/
def curveOutward : OutwardAreas 𝔽 where
  area := curveStep (W := W) (F := F)
  tail j := 2 * (W.tailConst * overNext j)
  tail_nonneg j := by
    have := OrderedFieldFacts.mul_nonneg W.tailConst_nonneg (OrderedFieldFacts.le_of_lt (overNext_pos j)); constructive_linarith
  tail_small ε hε := by
    obtain ⟨J, hJ⟩ := overNext_small (2 * W.tailConst) (by have := W.tailConst_nonneg; constructive_linarith) ε hε
    exact ⟨J, by have := hJ J (Nat.le_refl _); constructive_linarith⟩
  settle := settle_of_shared_bound _ (settleValue hF) (fun j => W.tailConst * overNext j)
    (fun j m h => OrderedFieldFacts.mul_le_mul_of_nonneg_left (overNext_anti h) W.tailConst_nonneg) (curve_within hF)

/-- **The area under the curve out to infinity** is the main sum plus the remainder. -/
theorem curve_toInfinity : (curveOutward hF).toInfinity ≈ settleValue hF :=
  yield_area_to_infinity_equal_by_shrinking_bound _ _ (fun j => W.tailConst * overNext j)
    (fun ε hε => by
      obtain ⟨J, hJ⟩ := overNext_small (3 * W.tailConst) (by have := W.tailConst_nonneg; constructive_linarith) ε hε
      exact ⟨J, by have := hJ J (Nat.le_refl _); show 2 * (W.tailConst * overNext J) + W.tailConst * overNext J ≤ ε; constructive_linarith⟩)
    (curve_within hF)

end LaplaceExpansionSetting

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- X and Y within the number E ≥ 0 of each other, both ways. -/
def WithinNumber (X Y E : Bracket α) : Prop := X ≤ add Y E ∧ Y ≤ add X E

end Generic

namespace LaplaceExpansionSetting

variable (W : LaplaceExpansionSetting 𝔽)

/-- The main sum Σ_{n<N} aₙ · x^(−(λ+n)) · Γ(λ+n). -/
def mainValue : Bracket 𝔽 :=
  bsum (fun n => mul (ofRat (W.a n)) (mul (powOfNumber W.x W.x_pos (neg (W.expo n)))
    (gammaOfNumber (W.expo n) W.σ_pos (W.expo_ge n)))) W.N

/-- The error K · x^(−(λ+N)) · Γ(λ+N). -/
def errorValue : Bracket 𝔽 :=
  mul (ofRat W.K) (mul (powOfNumber W.x W.x_pos (neg (W.expo W.N))) (gammaOfNumber (W.expo W.N) W.σ_pos (W.expo_ge W.N)))

theorem mainToInfinity_equal : W.mainToInfinity W.N ≈ W.mainValue :=
  bsum_congr (fun _ => mul_congr (equal_refl _)
    (equal_trans (rateShells_toInfinity _ _ _ _ _ _ _) (mul_congr (one_mul_equal _) (equal_refl _)))) W.N

theorem errorShells_toInfinity_equal : W.errorShells.outward.toInfinity ≈ W.errorValue :=
  equal_trans (rateShells_toInfinity _ _ _ _ _ _ _) (mul_assoc _ _ _)

/-- **Watson's lemma with its error.** For a curve on t > 0 that stays within K·t^(λ+N−1)·e^(−xt) of
    Σ_{n<N} aₙ·t^(λ+n−1)·e^(−xt), its area out to infinity is a number, within K·x^(−(λ+N))·Γ(λ+N) of
    Σ_{n<N} aₙ·x^(−(λ+n))·Γ(λ+n). -/
theorem yield_area_to_infinity_within_error_of_main_sum {F : HalfLineCurve 𝔽} (hF : W.Hugs F) :
    WithinNumber (curveOutward hF).toInfinity W.mainValue W.errorValue := by
  have T := curve_toInfinity hF
  have R := yield_area_to_infinity_within_dominating_area_to_infinity (remainder hF)
  have M := W.mainToInfinity_equal
  have E := W.errorShells_toInfinity_equal
  constructor
  · exact le_of_equal_le (equal_symm T) (add_congr M E) (add_le_add (le_refl _) R.1)
  · exact le_of_equal_le M (add_congr (equal_symm T) E) (le_add_add_of_neg_le R.2)

end LaplaceExpansionSetting

end WatsonGeneric

end Moves.Limits.WatsonError
