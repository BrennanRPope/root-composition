/-
  FusedAlgebra.Foundations.Lean_0_1_8_1__SignSymmetricComposition: the operation extended to negative numbers by size
  (tree 0.1.8.1)
  ===================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).
  Page: topics/0__trunk/0_1_8__undo/0_1_8_1__sign-symmetric-composition/README.md.

  Picture: two rulers for the same step. The operation measures a change against where it started, so doubling is +1
  and halving is −1/2. Measure it against the smaller of the two ends instead, and doubling is +1 and halving is −1.
  This file is the operation read on the second ruler. It is a view, not an axiom or a core result.

  Every number has a gain x⁺ and a loss x⁻, one of them 0, with x = x⁺ − x⁻ (`posPart`, `negPart`). The change of ruler
  is one formula each way, with no split by sign:

      today's number  u = x / (1 + k·x⁻)        (`toDial`)
      and back        x = u / (1 − k·u⁻)        (`ofDial`)

  The composition is the operation in between: x ⋆ y = ofDial (toDial x ∘ₖ toDial y) (`signSymmetricComp`).

  What is proved, over any ordered field, on every dial k, for numbers inside the walls (1 + k·x⁺ and 1 + k·x⁻ both
  above 0, which on dials k ≥ 0 is every number):
  1. **It is the operation relabelled.** The two formulas undo each other (`ofDial_toDial`, `toDial_ofDial`) and carry
     ⋆ to ∘ₖ (`toDial_signSymmetricComp`), so grouping comes over (`signSymmetricComp_assoc`). The relabelling reaches
     exactly the values whose slope is above 0, the side of the wall that 0 is on (`slope_toDial_pos`).
  2. **A negative is an undo.** toDial (−x) is the undo of toDial x (`toDial_neg_comp_toDial`), so x ⋆ (−x) = 0, and
     turning both signs turns the answer's sign (`signSymmetricComp_neg_neg`).
  3. **Same signs.** Two gains compose on dial k and two losses on dial −k (`signSymmetricComp_of_nonneg`,
     `signSymmetricComp_of_nonpos`).
  4. **One formula for all signs.** Gains compose with gains, losses with losses, and the answer is the difference
     over the slope of the smaller: x ⋆ y = (P − N)/(1 + k·min P N) (`signSymmetricComp_eq_net`).
  5. **It is the only one.** On dials k ≥ 0, any grouping, either-order operation that agrees with ∘ₖ on numbers ≥ 0
     and turns sign with its inputs is this one (`SignSymmetricExtension.unique`).

  The proof is one argument for all signs: a positive factor scales the loss (`negPart_mul_of_pos`), and everything else
  is algebra on the two formulas.

  Known mathematics: on dial −1 this is the combining function of certainty factors (van Melle's, in EMYCIN and MYCIN from about 1977), and
  extending an operation from sizes to signed numbers this way is known for t-conorms (Grabisch, De Baets and Fodor
  2004). New here is only the arrangement: one formula on every dial, with a constructive proof.
-/
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

set_option linter.unusedSectionVars false

namespace SignSymmetric

open Lean.Grind CircleOp

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] minOfLe OrderedFieldFacts.decEqOfDecLE

/-! ## 1. The gain and the loss of a number -/

/-- **The loss of x**, x⁻: the size of x when x is below 0, and 0 otherwise.
    Plain words: how far below zero x is.
    Formal: x⁻ = max(−x, 0). Standard terms: negative part (analysis, Mathlib `negPart`); shortfall (finance); the
    rectifier of −x (computer science). -/
def negPart (x : K) : K := if 0 ≤ x then 0 else -x

/-- **The gain of x**, x⁺: the loss of −x.
    Plain words: how far above zero x is.
    Formal: x⁺ = max(x, 0) = (−x)⁻. Standard terms: positive part (analysis, Mathlib `posPart`); rectifier, ReLU
    (computer science). -/
def posPart (x : K) : K := negPart (-x)

theorem negPart_of_nonneg {x : K} (h : 0 ≤ x) : negPart x = 0 := by
  unfold negPart; split
  · rfl
  · exact absurd h (by assumption)

theorem negPart_of_nonpos {x : K} (h : x ≤ 0) : negPart x = -x := by
  unfold negPart; split
  · rw [Std.IsPartialOrder.le_antisymm _ _ h (by assumption)]; constructive_ring
  · rfl

theorem negPart_nonneg (x : K) : 0 ≤ negPart x := by
  unfold negPart; split
  · exact OrderedFieldFacts.le_refl
  · have := OrderedFieldFacts.lt_of_not_le (by assumption : ¬ 0 ≤ x); constructive_linarith

theorem posPart_nonneg (x : K) : 0 ≤ posPart x := negPart_nonneg (-x)

theorem posPart_neg (x : K) : posPart (-x) = negPart x := by
  unfold posPart; rw [show - -x = x by constructive_ring]

theorem posPart_of_nonneg {x : K} (h : 0 ≤ x) : posPart x = x := by
  unfold posPart; rw [negPart_of_nonpos (by constructive_linarith)]; constructive_ring

/-- A number is its gain minus its loss: x⁺ = x + x⁻. -/
theorem posPart_eq (x : K) : posPart x = x + negPart x := by
  unfold posPart
  rcases OrderedFieldFacts.le_total (a := 0) (b := x) with h | h
  · rw [negPart_of_nonneg h, negPart_of_nonpos (by constructive_linarith)]; constructive_ring
  · rw [negPart_of_nonpos h, negPart_of_nonneg (by constructive_linarith)]; constructive_ring

/-- **A positive factor scales the loss**: (x·c)⁻ = x⁻·c for c > 0. Stretching the line about 0 keeps each side on its
    side. This is the one fact about signs that the relabelling needs. -/
theorem negPart_mul_of_pos (x : K) {c : K} (hc : 0 < c) : negPart (x * c) = negPart x * c := by
  have hc' := OrderedFieldFacts.le_of_lt hc
  rcases OrderedFieldFacts.le_total (a := 0) (b := x) with h | h
  · rw [negPart_of_nonneg h, negPart_of_nonneg (OrderedFieldFacts.mul_nonneg h hc')]; constructive_ring
  · have : 0 ≤ -x * c := OrderedFieldFacts.mul_nonneg (by constructive_linarith) hc'
    rw [negPart_of_nonpos h, negPart_of_nonpos (by constructive_linarith)]; constructive_ring

theorem posPart_mul_of_pos (x : K) {c : K} (hc : 0 < c) : posPart (x * c) = posPart x * c := by
  unfold posPart; rw [show -(x * c) = -x * c by constructive_ring, negPart_mul_of_pos _ hc]

/-! ## 2. The change of ruler, one formula each way -/

/-- **Inside the walls**: the slopes of the gain and of the loss are both above 0.
    Plain words: neither side of x has been squashed flat. On dials k ≥ 0 every number qualifies
    (`insideWalls_of_dial_nonneg`); on dial −1 it says −1 < x < 1.
    Formal: 0 < 1 + k·x⁺ and 0 < 1 + k·x⁻, that is, 0 < 1 + k·|x|. -/
def InsideWalls (k x : K) : Prop := 0 < 1 + k * posPart x ∧ 0 < 1 + k * negPart x

theorem insideWalls_of_dial_nonneg {k : K} (hk : 0 ≤ k) (x : K) : InsideWalls k x := by
  have h1 := OrderedFieldFacts.mul_nonneg hk (posPart_nonneg x)
  have h2 := OrderedFieldFacts.mul_nonneg hk (negPart_nonneg x)
  have h01 : (0 : K) < 1 := OrderedFieldFacts.zero_lt_one
  exact ⟨by constructive_linarith, by constructive_linarith⟩

theorem InsideWalls.neg {k x : K} (h : InsideWalls k x) : InsideWalls k (-x) :=
  ⟨by rw [posPart_neg]; exact h.2, h.1⟩

/-- **From the sign-symmetric number to the dial**: u = x/(1 + k·x⁻).
    Plain words: a gain keeps its number; a loss is measured again against where it started (−1, a halving, becomes −1/2).
    Formal: the change of coordinate that carries ⋆ to ∘ₖ (`toDial_signSymmetricComp`).
    Standard terms: on dial 1, for a loss, from the discount rate to the interest rate it undoes (actuarial science). -/
def toDial (k x : K) : K := x / (1 + k * negPart x)

/-- **From the dial back to the sign-symmetric number**: x = u/(1 − k·u⁻), the same formula on dial −k. -/
def ofDial (k u : K) : K := u / (1 - k * negPart u)

private theorem ne_of_pos {a : K} (h : 0 < a) : a ≠ 0 := OrderedFieldFacts.ne_of_gt h

private theorem negPart_div_of_pos (x : K) {c : K} (hc : 0 < c) : negPart (x / c) = negPart x / c := by
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, negPart_mul_of_pos _ (OrderedFieldFacts.inv_pos_of_pos hc)]

private theorem posPart_div_of_pos (x : K) {c : K} (hc : 0 < c) : posPart (x / c) = posPart x / c := by
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, posPart_mul_of_pos _ (OrderedFieldFacts.inv_pos_of_pos hc)]

/-- The scale of `ofDial` is above 0 wherever the slope is. -/
theorem ofDial_scale_pos {k u : K} (hu : 0 < 1 + k * u) : 0 < 1 - k * negPart u := by
  have h01 : (0 : K) < 1 := OrderedFieldFacts.zero_lt_one
  unfold negPart; split
  · rw [show 1 - k * 0 = (1 : K) by constructive_ring]; exact h01
  · rw [show 1 - k * -u = 1 + k * u by constructive_ring]; exact hu

/-- **The slope of a relabelled number is the gain's slope over the loss's**: 1 + k·u = (1 + k·x⁺)/(1 + k·x⁻). -/
theorem slope_toDial {k x : K} (hx : InsideWalls k x) :
    1 + k * toDial k x = (1 + k * posPart x) / (1 + k * negPart x) := by
  have h := ne_of_pos hx.2
  unfold toDial; rw [posPart_eq]; constructive_field

/-- **The relabelling stays on 0's side of the wall**: every slope it reaches is above 0. -/
theorem slope_toDial_pos {k x : K} (hx : InsideWalls k x) : 0 < 1 + k * toDial k x := by
  rw [slope_toDial hx, OrderedFieldFacts.div_def]
  exact OrderedFieldFacts.mul_pos hx.1 (OrderedFieldFacts.inv_pos_of_pos hx.2)

/-- **There and back**: ofDial (toDial x) = x. -/
theorem ofDial_toDial {k x : K} (hx : InsideWalls k x) : ofDial k (toDial k x) = x := by
  have h := ne_of_pos hx.2
  have e : 1 - k * (negPart x / (1 + k * negPart x)) = (1 + k * negPart x)⁻¹ := by constructive_field
  unfold ofDial toDial
  rw [negPart_div_of_pos _ hx.2, e, OrderedFieldFacts.div_def, OrderedFieldFacts.inv_inv, OrderedFieldFacts.div_mul_cancel h]

/-- **Back and there**: toDial (ofDial u) = u for every u with slope above 0, so the relabelling reaches all of them. -/
theorem toDial_ofDial {k u : K} (hu : 0 < 1 + k * u) : toDial k (ofDial k u) = u := by
  have hp := ofDial_scale_pos hu
  have h := ne_of_pos hp
  have e : 1 + k * (negPart u / (1 - k * negPart u)) = (1 - k * negPart u)⁻¹ := by constructive_field
  unfold ofDial toDial
  rw [negPart_div_of_pos _ hp, e, OrderedFieldFacts.div_def, OrderedFieldFacts.inv_inv, OrderedFieldFacts.div_mul_cancel h]

theorem insideWalls_ofDial {k u : K} (hu : 0 < 1 + k * u) : InsideWalls k (ofDial k u) := by
  have hp := ofDial_scale_pos hu
  have h := ne_of_pos hp
  have hi := OrderedFieldFacts.inv_pos_of_pos hp
  have e1 : 1 + k * (posPart u / (1 - k * negPart u)) = (1 + k * u) * (1 - k * negPart u)⁻¹ := by
    rw [posPart_eq]; constructive_field
  have e2 : 1 + k * (negPart u / (1 - k * negPart u)) = (1 - k * negPart u)⁻¹ := by constructive_field
  unfold InsideWalls ofDial
  rw [posPart_div_of_pos _ hp, negPart_div_of_pos _ hp, e1, e2]
  exact ⟨OrderedFieldFacts.mul_pos hu hi, hi⟩

/-- Two numbers inside the walls with the same relabelling are the same. -/
theorem eq_of_toDial_eq {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) (h : toDial k x = toDial k y) :
    x = y := by rw [← ofDial_toDial hx, h, ofDial_toDial hy]

/-! ## 3. The composition -/

/-- **The sign-symmetric composition on dial k**, x ⋆ y: relabel, compose on dial k, relabel back.
    Plain words: a step up by x undoes a step down by the same x, and a gain and a loss are measured alike.
    Formal: ofDial (toDial x ∘ₖ toDial y), the operation carried through a change of coordinate; in one formula,
    (P − N)/(1 + k·min P N) with P = x⁺ ∘ₖ y⁺ and N = x⁻ ∘ₖ y⁻ (`signSymmetricComp_eq_net`).
    Settings: k = 0 is ordinary signed adding; k = −1 on −1 < x, y < 1 is the combining function of certainty factors.
    Standard terms: transport of structure (algebra); the symmetric extension of a t-conorm, a representable uninorm
    after rescaling (fuzzy logic); certainty-factor combination, EMYCIN (expert systems); composing relative changes
    measured against the smaller value (index numbers). -/
def signSymmetricComp (k x y : K) : K := ofDial k (circK k (toDial k x) (toDial k y))

private theorem slope_comp_pos {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) :
    0 < 1 + k * circK k (toDial k x) (toDial k y) := by
  rw [slope_of_circK_equal_product_of_slopes]; exact OrderedFieldFacts.mul_pos (slope_toDial_pos hx) (slope_toDial_pos hy)

/-- **The relabelling carries ⋆ to the operation**: toDial (x ⋆ y) = toDial x ∘ₖ toDial y. -/
theorem toDial_signSymmetricComp {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) :
    toDial k (signSymmetricComp k x y) = circK k (toDial k x) (toDial k y) := toDial_ofDial (slope_comp_pos hx hy)

/-- Composing never leaves the walls. -/
theorem InsideWalls.comp {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) :
    InsideWalls k (signSymmetricComp k x y) := insideWalls_ofDial (slope_comp_pos hx hy)

theorem signSymmetricComp_comm (k x y : K) : signSymmetricComp k x y = signSymmetricComp k y x := by
  unfold signSymmetricComp; rw [circK_comm]

/-- **Grouping**: (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z), carried over from the operation. -/
theorem signSymmetricComp_assoc {k x y z : K} (hx : InsideWalls k x) (hy : InsideWalls k y) (hz : InsideWalls k z) :
    signSymmetricComp k (signSymmetricComp k x y) z = signSymmetricComp k x (signSymmetricComp k y z) :=
  eq_of_toDial_eq ((hx.comp hy).comp hz) (hx.comp (hy.comp hz)) (by
    rw [toDial_signSymmetricComp (hx.comp hy) hz, toDial_signSymmetricComp hx hy,
      toDial_signSymmetricComp hx (hy.comp hz), toDial_signSymmetricComp hy hz, circK_assoc])

/-! ## 4. A negative is an undo -/

/-- **The relabelled −x undoes the relabelled x**: toDial (−x) ∘ₖ toDial x = 0. -/
theorem toDial_neg_comp_toDial {k x : K} (hx : InsideWalls k x) : circK k (toDial k (-x)) (toDial k x) = 0 := by
  have h1 := ne_of_pos hx.1
  have h2 := ne_of_pos hx.2
  have e : posPart x = x + negPart x := posPart_eq x
  unfold toDial circK
  rw [show negPart (-x) = posPart x from rfl]
  constructive_field

/-- **A relabelled number carries its undo**: the relabelled negative. This fills the field `inverse` of
    `InvertibleOnDial` (page 0.1.8) with toDial (−x), so "negative" and "undo" are one thing here. -/
def undoOfToDial {k x : K} (hx : InsideWalls k x) : InvertibleOnDial k (toDial k x) :=
  .ofUndoesBehind (toDial k (-x)) (by rw [circK_comm]; exact toDial_neg_comp_toDial hx)

/-- x and −x cancel: x ⋆ (−x) = 0, for every x inside the walls. -/
theorem signSymmetricComp_neg_self {k x : K} (hx : InsideWalls k x) : signSymmetricComp k x (-x) = 0 := by
  unfold signSymmetricComp ofDial
  rw [circK_comm, toDial_neg_comp_toDial hx, OrderedFieldFacts.div_def, OrderedFieldFacts.zero_mul]

/-- **Turning both signs turns the answer's sign**: (−x) ⋆ (−y) = −(x ⋆ y). The undo of a composite is the composite of
    the undos, read through the relabelling. -/
theorem signSymmetricComp_neg_neg {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) :
    signSymmetricComp k (-x) (-y) = -signSymmetricComp k x y := by
  refine eq_of_toDial_eq (hx.neg.comp hy.neg) (hx.comp hy).neg ?_
  rw [toDial_signSymmetricComp hx.neg hy.neg]
  refine (undoOfToDial (hx.comp hy)).eq_inverse_of_comp_eq_zero ?_
  rw [toDial_signSymmetricComp hx hy]
  exact ((undoOfToDial hx).comp (undoOfToDial hy)).comp_inverse

/-! ## 5. The formula -/

theorem toDial_of_nonneg {k x : K} (h : 0 ≤ x) : toDial k x = x := by
  unfold toDial; rw [negPart_of_nonneg h, show 1 + k * 0 = (1 : K) by constructive_ring, OrderedFieldFacts.div_def,
    OrderedFieldFacts.inv_one, OrderedFieldFacts.mul_one]

/-- For numbers at least 0 the relabelling does nothing backwards either. -/
theorem ofDial_of_nonneg {k u : K} (h : 0 ≤ u) : ofDial k u = u := by
  unfold ofDial; rw [negPart_of_nonneg h, show 1 - k * 0 = (1 : K) by constructive_ring, OrderedFieldFacts.div_def,
    OrderedFieldFacts.inv_one, OrderedFieldFacts.mul_one]

private theorem circK_nonneg {k x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (wx : 0 < 1 + k * x) : 0 ≤ circK k x y := by
  rw [show circK k x y = (1 + k * x) * y + x from Moves.compose_apply k x y]
  exact OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt wx) hy) hx

/-- **Two gains compose as today**, on dial k. -/
theorem signSymmetricComp_of_nonneg {k x y : K} (wx : InsideWalls k x) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    signSymmetricComp k x y = circK k x y := by
  have w := wx.1; rw [posPart_of_nonneg hx] at w
  unfold signSymmetricComp; rw [toDial_of_nonneg hx, toDial_of_nonneg hy, ofDial_of_nonneg (circK_nonneg hx hy w)]

/-- **Two losses compose on the opposite dial**: x ⋆ y = x ∘₋ₖ y for x, y ≤ 0 (the mirror of `signSymmetricComp_of_nonneg`). -/
theorem signSymmetricComp_of_nonpos {k x y : K} (wx : InsideWalls k x) (wy : InsideWalls k y) (hx : x ≤ 0) (hy : y ≤ 0) :
    signSymmetricComp k x y = circK (-k) x y := by
  have h := signSymmetricComp_neg_neg wx.neg wy.neg
  rw [signSymmetricComp_of_nonneg wx.neg (by constructive_linarith) (by constructive_linarith),
    show - -x = x by constructive_ring, show - -y = y by constructive_ring] at h
  rw [h, circK_flip]; constructive_ring

/-- **One formula for all signs**: gains compose with gains, losses with losses, and the answer is their difference over
    the slope of the smaller. x ⋆ y = (P − N)/(1 + k·min P N), P = x⁺ ∘ₖ y⁺, N = x⁻ ∘ₖ y⁻.
    Plain words: keep a book of gains and a book of losses; at the end, read the gap against the smaller book.
    Shape: two rectangles, the gains' (1 + kx⁺) by (1 + ky⁺) and the losses' (1 + kx⁻) by (1 + ky⁻); the answer is the
    difference of their areas, measured in copies of the smaller one (and in units of k). -/
theorem signSymmetricComp_eq_net {k x y : K} (hx : InsideWalls k x) (hy : InsideWalls k y) :
    signSymmetricComp k x y =
      (circK k (posPart x) (posPart y) - circK k (negPart x) (negPart y)) /
        (1 + k * min (circK k (posPart x) (posPart y)) (circK k (negPart x) (negPart y))) := by
  have ax := ne_of_pos hx.2
  have ay := ne_of_pos hy.2
  have hN : 0 < 1 + k * circK k (negPart x) (negPart y) := by
    rw [slope_of_circK_equal_product_of_slopes]; exact OrderedFieldFacts.mul_pos hx.2 hy.2
  have hP : 0 < 1 + k * circK k (posPart x) (posPart y) := by
    rw [slope_of_circK_equal_product_of_slopes]; exact OrderedFieldFacts.mul_pos hx.1 hy.1
  -- the composite on the dial: the gap over the losses' slope
  have e : circK k (toDial k x) (toDial k y) =
      (circK k (posPart x) (posPart y) - circK k (negPart x) (negPart y)) /
        (1 + k * circK k (negPart x) (negPart y)) := by
    -- each number is its gain with its loss taken out, so the composite is the gains with the losses taken out
    have part (z : K) (hz : 1 + k * negPart z ≠ 0) : circK k (toDial k z) (negPart z) = posPart z := by
      rw [circK_comm, show circK k (negPart z) (toDial k z) = (1 + k * negPart z) * toDial k z + negPart z from
        Moves.compose_apply k _ _, posPart_eq z]
      unfold toDial; rw [OrderedFieldFacts.mul_comm, OrderedFieldFacts.div_mul_cancel hz]
    rw [← differenceOnDial_ofSlopeNeZero_eq_div k _ _ (ne_of_pos hN)]
    refine eq_differenceOnDial_of_comp_eq _ ?_
    rw [circK_circK_circK_comm, part x ax, part y ay]
  unfold signSymmetricComp
  rw [e]
  generalize circK k (posPart x) (posPart y) = P at *
  generalize circK k (negPart x) (negPart y) = N at *
  have hn := ne_of_pos hN
  -- N minus the loss of the gap is the smaller of the two
  have hmin : N - negPart (P - N) = min P N := by
    show N - negPart (P - N) = if P ≤ N then P else N
    split
    · rw [negPart_of_nonpos (by constructive_linarith)]; constructive_ring
    · rw [negPart_of_nonneg (by
        have := OrderedFieldFacts.lt_of_not_le (by assumption : ¬ P ≤ N); constructive_linarith)]; constructive_ring
  have hs : 0 < 1 + k * min P N := by
    show 0 < 1 + k * (if P ≤ N then P else N)
    split
    · exact hP
    · exact hN
  have hs' := ne_of_pos hs
  have e2 : 1 - k * (negPart (P - N) / (1 + k * N)) = (1 + k * min P N) / (1 + k * N) := by
    rw [← hmin]; constructive_field
  unfold ofDial
  rw [negPart_div_of_pos _ hN, e2]
  generalize min P N = M at *
  constructive_field

/-! ## 6. It is the only one -/

/-- **A sign-symmetric extension of the operation on dial k**: any rule on signed numbers that groups, takes its inputs in
    either order, turns sign with its inputs, and is the operation on numbers at least 0.
    Plain words: the shopping list for "negatives behave like positives, mirrored".
    Formal: a commutative, associative, odd operation that restricts to ∘ₖ on the nonnegative numbers.
    Standard terms: an ordered-group extension of a cone; the symmetric extension of a t-conorm (fuzzy logic). -/
structure SignSymmetricExtension (k : K) (f : K → K → K) : Prop where
  /-- **assoc**: it groups. Plain words: the way steps are bracketed doesn't matter. Formal: f (f x y) z = f x (f y z). -/
  assoc : ∀ x y z, f (f x y) z = f x (f y z)
  /-- **comm**: either order. Plain words: the order of two steps doesn't matter. Formal: f x y = f y x. -/
  comm : ∀ x y, f x y = f y x
  /-- **neg_neg**: turning both signs turns the answer's sign. Plain words: losses mirror gains. Formal: f (−x) (−y) = −f x y. -/
  neg_neg : ∀ x y, f (-x) (-y) = -f x y
  /-- **extends_nonneg**: on numbers at least 0 it is the operation. Plain words: nothing changes for gains.
      Formal: f x y = x ∘ₖ y for x, y ≥ 0. -/
  extends_nonneg : ∀ {x y}, 0 ≤ x → 0 ≤ y → f x y = circK k x y

/-- The sign-symmetric composition is one, on every dial k ≥ 0. -/
theorem signSymmetricExtension {k : K} (hk : 0 ≤ k) : SignSymmetricExtension k (signSymmetricComp k) where
  assoc x y z := signSymmetricComp_assoc (insideWalls_of_dial_nonneg hk x) (insideWalls_of_dial_nonneg hk y)
    (insideWalls_of_dial_nonneg hk z)
  comm := signSymmetricComp_comm k
  neg_neg x y := signSymmetricComp_neg_neg (insideWalls_of_dial_nonneg hk x) (insideWalls_of_dial_nonneg hk y)
  extends_nonneg hx hy := signSymmetricComp_of_nonneg (insideWalls_of_dial_nonneg hk _) hx hy

namespace SignSymmetricExtension
variable {k : K} {f g : K → K → K}

/-- **A negative has to be an undo**: either order and the mirror make f x (−x) its own opposite, so it is 0. -/
theorem comp_neg_self (hf : SignSymmetricExtension k f) (x : K) : f x (-x) = 0 := by
  have h := hf.neg_neg x (-x)
  rw [show - -x = x by constructive_ring, hf.comm] at h
  exact Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) (by constructive_linarith)

/-- 0 changes nothing, on either side of 0. -/
theorem comp_zero (hf : SignSymmetricExtension k f) (x : K) : f x 0 = x := by
  rcases OrderedFieldFacts.le_total (a := 0) (b := x) with h | h
  · rw [hf.extends_nonneg h OrderedFieldFacts.le_refl, circK_zero]
  · have e := hf.neg_neg x 0
    rw [show -(0 : K) = 0 by constructive_ring, hf.extends_nonneg (by constructive_linarith) OrderedFieldFacts.le_refl,
      circK_zero] at e
    rw [show f x 0 = - -f x 0 by constructive_ring, ← e]; constructive_ring

/-- Every number is its gain composed with minus its loss: f x⁺ (−x⁻) = x. -/
theorem comp_parts (hf : SignSymmetricExtension k f) (x : K) : f (posPart x) (-negPart x) = x := by
  rcases OrderedFieldFacts.le_total (a := 0) (b := x) with h | h
  · rw [posPart_of_nonneg h, negPart_of_nonneg h, show -(0 : K) = 0 by constructive_ring, hf.comp_zero]
  · rw [posPart_eq, negPart_of_nonpos h, show x + -x = 0 by constructive_ring, show - -x = x by constructive_ring,
      hf.comm, hf.comp_zero]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
private theorem swap (hf : SignSymmetricExtension k f) (a b c d : K) : f (f a b) (f c d) = f (f a c) (f b d) := by
  rw [hf.assoc, hf.assoc, ← hf.assoc b c d, hf.comm b c, hf.assoc c b d]

/-- Adding the same loss back: f (f p (−n)) (f n m) = f p m. -/
private theorem comp_cancel (hf : SignSymmetricExtension k f) (p n m : K) : f (f p (-n)) (f n m) = f p m := by
  rw [hf.swap, ← hf.assoc, hf.assoc p n, hf.comp_neg_self, hf.comp_zero]

/-- A net of sizes is settled by an equation between sizes: f p (−n) = f q (−m) exactly when f p m = f q n. -/
theorem net_eq_iff (hf : SignSymmetricExtension k f) (p n q m : K) : f p (-n) = f q (-m) ↔ f p m = f q n := by
  constructor
  · intro h
    rw [← hf.comp_cancel p n m, h, hf.comm n m, hf.comp_cancel]
  · intro h
    have e := hf.comp_cancel p (-m) (-n)
    have e' := hf.comp_cancel q (-n) (-m)
    rw [show - -m = m by constructive_ring] at e
    rw [show - -n = n by constructive_ring, hf.comm (-n) (-m)] at e'
    rw [← e, h, e']

/-- **The sign-symmetric extension is the only one**: two rules that group, take either order, mirror, and agree with ∘ₖ on
    numbers at least 0 agree everywhere.
    Plain words: once gains are settled and losses must mirror them, nothing is left to choose.
    How: split both numbers into gains and losses. The answer z is settled by one equation between sizes,
    z⁺ ∘ₖ N = P ∘ₖ z⁻, and on sizes both rules are the operation. One argument, no split by sign. -/
theorem unique (hk : 0 ≤ k) (hf : SignSymmetricExtension k f) (hg : SignSymmetricExtension k g) (x y : K) :
    f x y = g x y := by
  have size : ∀ {a b : K}, 0 ≤ a → 0 ≤ b → 0 ≤ circK k a b := fun {a b} ha hb =>
    circK_nonneg ha hb (by
      have := OrderedFieldFacts.mul_nonneg hk ha; have h01 : (0 : K) < 1 := OrderedFieldFacts.zero_lt_one
      constructive_linarith)
  -- any such rule composes x and y as (gains) then (minus losses)
  have net : ∀ {h : K → K → K}, SignSymmetricExtension k h →
      h x y = h (circK k (posPart x) (posPart y)) (-circK k (negPart x) (negPart y)) := fun {h} hh => by
    rw [← hh.extends_nonneg (posPart_nonneg x) (posPart_nonneg y),
      ← hh.extends_nonneg (negPart_nonneg x) (negPart_nonneg y), ← hh.neg_neg, hh.swap, hh.comp_parts, hh.comp_parts]
  have hP := size (posPart_nonneg x) (posPart_nonneg y)
  have hN := size (negPart_nonneg x) (negPart_nonneg y)
  have hgz := (hg.net_eq_iff _ _ _ _).mp ((net hg).symm.trans (hg.comp_parts (g x y)).symm)
  rw [hg.extends_nonneg hP (negPart_nonneg _), hg.extends_nonneg (posPart_nonneg _) hN] at hgz
  rw [net hf, ← hf.comp_parts (g x y), hf.net_eq_iff, hf.extends_nonneg hP (negPart_nonneg _),
    hf.extends_nonneg (posPart_nonneg _) hN]
  exact hgz

end SignSymmetricExtension

/-! ## 7. On fractions -/

/-- 3 ⋆ (−2) = 1/3: undoing 2 from 3. The answer leaves the whole numbers, where 3 ∘₁ (−2) = −5 stays in them. -/
example : signSymmetricComp (1 : Moves.Fraction) 3 (-2) = 1 / 3 := by decide
/-- (−2) ⋆ (−3) = −11, the mirror of 2 ∘₁ 3 = 11. -/
example : signSymmetricComp (1 : Moves.Fraction) (-2) (-3) = -11 := by decide
/-- Halving is −1, and it stands for −1/2 on dial 1. -/
example : toDial (1 : Moves.Fraction) (-1) = -(1 / 2) := by decide
/-- On dial −1, evidence of 1/2 for and 1/4 against leave 1/3 for: the certainty-factor rule (x + y)/(1 − min |x| |y|). -/
example : signSymmetricComp (-1 : Moves.Fraction) (1 / 2) (-(1 / 4)) = 1 / 3 := by decide

end SignSymmetric
