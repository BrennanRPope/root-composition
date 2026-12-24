/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates: the remaining borrowed operations, built as moves (tree 9.2.5.1)
  ===================================================================================================================

  Page 9.2.5.1 listed thirteen borrowed operations as candidates (Dec 10, 2026); GROUP BY and the cross product were built first
  (`Lean_9_2_5_1__GroupByCross`). These are the other eleven, likeliest first, each named by a verb, then the three first marked "no gain", kept
  because each is reversible and shows where it comes from:

  | borrowed from | move | kind |
  |---|---|---|
  | fold / reduce | **fold**: a fold of joined lists is the composition of the two folds | camera (keeps the value) |
  | fold–map fusion | **fuse**: the lift of a fold is the fold of the lifts | camera (keeps the value) |
  | zipWith | **zip**: folding two lists zipped point by point is composing their folds | camera (keeps the value) |
  | CHECK constraint | **guard**: a property closed under composition holds for every fold | query |
  | clamp / saturate | **guard** on dial −1: chances stay in [0, 1] | query |
  | scan, window SUM | **scan** (in the veneer): the running aggregates; one guard covers every prefix | query |
  | fix | **yield composition with absorbing element equal absorbing element**, wall setting (was yield wall fixed, before that pin): every line on dial k leaves the wall −1/k where it is | query |
  | homogeneous coordinates | **defer**: keep x as a pair (p, w) and divide once, at the end; no wall case | camera (keeps the point) |
  | interval rows | **yield_composition_monotone_in_both_inputs** (was bracket): on a dial k ≥ 0 with values ≥ 0, a range composes to a range | query |
  | slerp (fractional climb) | **halve**: a half step, h ∘ h = a, climbs twice as fast | camera (keeps the climb) |
  | NULL | **decline**: `solve` returns nothing at the wall instead of a junk value | query |
  | lazy streams | **unroll**: fold an endless list only as far as asked; guards hold at every depth | query |
  | swizzle | **swizzle**: swap the parts of a two-part number; its own undo, keeps the size | camera (keeps the size) |

  The kinds are 9.2.5's: a camera move changes how a shape is seen and says what it keeps; a query move reads or
  bounds data. Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NonnegPart

namespace Moves.Borrowed

open CircleOp SlopeIntercept Lean.Grind Moves

set_option linter.unusedSectionVars false

section Semiring
variable {R : Type} [CommSemiring R]

/-! ## fold, fuse, zip -/

-- `zero_compose` and `fold_append` (cut a chain anywhere) are on page 9.2.5.9's file, below the core moves that use them.

/-- The lines of a list, composed in order. -/
def foldLines (k : R) (l : List R) : Aff R :=
  (Chain.mk (· ⊚ ·) Aff.id (l.map (view_as_affine_map k))).aggregate

/-- **fuse**: the affine map of a chain's aggregate is its links' affine maps, composed. The map setting of yield aggregate relation by
    stepwise relation (page 9.2.5.9), for `view_as_affine_map`.
    Not an RCL move: the move fuse was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.prod_map`. -/
theorem fuse (k : R) (l : List R) : view_as_affine_map k (chain k l).aggregate = foldLines k l :=
  map_aggregate (view_as_affine_map k) (view_as_affine_map_zero k) (view_as_affine_map_compose k) l

/-- **zip**: fold two lists of the same length zipped point by point, or fold each and compose: the same. The
    blocks-of-two setting of yield aggregate equal by regrouped composition (`LevelSets.aggregate_map_compose`), for two
    lists. -/
theorem zip_fold (k : R) (l l' : List R) (h : l.length = l'.length) :
    (chain k (List.zipWith (circK k) l l')).aggregate = circK k (chain k l).aggregate (chain k l').aggregate := by
  have c := (LevelSets.aggregate_map_compose k (l.zip l') Prod.fst Prod.snd).symm
  rwa [List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm), List.map_zip_eq_zipWith] at c

/-! ## guard (scan is in the veneer below) -/

/-- A property that composition never breaks, and that 0 (the empty fold) has. -/
def Guarded (k : R) (P : R → Prop) : Prop := P 0 ∧ ∀ a b, P a → P b → P (circK k a b)

/-- **guard**: check the property once, on the links, and it holds for the whole fold. The kept-property setting of
    yield aggregate relation by stepwise relation (page 9.2.5.9).
    Not an RCL move: the move guard was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `Submonoid.list_prod_mem`. -/
theorem guard_fold {k : R} {P : R → Prop} (h : Guarded k P) (l : List R) (hl : ∀ a ∈ l, P a) : P (chain k l).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofProperty P h.1 h.2) (fun a => a) (fun _ => ()) l hl
  rwa [List.map_id'] at c

/-- **yield slope property preserved by composition**: the one statement behind the slope guards.
    Plain words: if something is true of slopes and multiplying keeps it true, composing keeps it true too, because
    composing multiplies slopes.
    Formal: S 1, and S x and S y giving S (x·y), give: "S holds of the slope 1 + k·a" is kept by ∘ₖ, on every dial k.
    Settings: a slope off zero (`guard_off_wall`), above zero (`guard_pos_slope`), not negative (`aggregate_slope_nonneg`).
    Standard terms: the preimage of a submonoid under a monoid homomorphism is a submonoid (algebra; Mathlib
    `Submonoid.comap`).
    Was: guard_slope (renamed on review, Dec 23, 2026). -/
theorem yield_slope_property_preserved_by_composition (k : R) (S : R → Prop) (one : S 1) (mul : ∀ x y, S x → S y → S (x * y)) :
    Guarded k (fun a => S (1 + k * a)) :=
  ⟨show S (1 + k * 0) by rwa [Semiring.mul_zero, Semiring.add_zero],
    fun a b ha hb => show S (1 + k * circK k a b) by rw [circK_lift]; exact mul _ _ ha hb⟩

/-! ## halve -/

/-- **halve**: a half step h, with h ∘ h = a, climbs twice as fast as a: 2n half steps are n whole steps. The
    rational form of a fractional climb (slerp), with no roots or logarithms.
    Not an RCL move: the move halve was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `pow_mul`. -/
theorem halve {k h a : R} (hh : circK k h h = a) : ∀ n, wpow k h (2 * n) = wpow k a n
  | 0 => rfl
  | n + 1 => by
    have : 2 * (n + 1) = 2 * n + 1 + 1 := by constructive_linarith
    rw [this, wpow, wpow, circK_assoc, halve hh n, hh, wpow]

end Semiring

/-! ## defer (homogeneous coordinates) -/

section Ring
variable {R : Type} [CommRing R]

/-- A line acting on a point kept as a pair (p, w), read as p / w; no division happens. -/
def applyH (f : Aff R) (x : R × R) : R × R := (f.slope * x.1 + f.b * x.2, x.2)

/-- The input that gives c, kept as a pair: (c − b, m), read as (c − b) / m. -/
def solveH (f : Aff R) (c : R) : R × R := (c - f.b, f.slope)

/-- **defer**: the line sends the deferred answer to (m·c, m), which reads as c. No slope-≠-0 case: at the wall
    (m = 0) the answer is the pair (0, 0), the point with no reading, instead of a case split or a junk value.
    Plain words: Solve a line without dividing: keep the answer as a pair and read it off only at the end, so a flat line needs no special case.
    Formal: solveH f c = (c − f.b, f.slope), a pair (numerator, denominator); applyH f (solveH f c) = (f.slope·c, f.slope), which reads as c whenever f.slope ≠ 0.
    Was: defer (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem view_as_homogeneous_coordinates_solve (f : Aff R) (c : R) : applyH f (solveH f c) = (f.slope * c, f.slope) := by
  unfold applyH solveH; simp only [Prod.mk.injEq]; constructor <;> first | trivial | constructive_ring

/-- And deferred points go through composition with no division: do g, then f. -/
theorem view_as_homogeneous_coordinates_compose (f g : Aff R) (x : R × R) : applyH (f ⊚ g) x = applyH f (applyH g x) := by
  unfold applyH Aff.comp; simp only [Prod.mk.injEq]; constructor <;> first | trivial | constructive_ring

end Ring

section Field
variable {K : Type} [Field K]

/-- Off the wall, dividing at the end gives `solve`'s answer. -/
theorem view_as_homogeneous_coordinates_reads (f : Aff K) (c : K) : (solveH f c).1 / (solveH f c).2 = (c - f.b) / f.slope := rfl

/-- Wall setting of *yield composition with absorbing element equal absorbing element* (was **yield wall fixed**, before
    that pin): on a field with k ≠ 0 the absorbing element is the wall −1/k, so every line on dial k leaves it where
    it is (the borrowed "fix", a fixed point).
    Plain words: Every line on a nonzero dial leaves the wall point where it is.
    Formal: for k ≠ 0, (view_as_affine_map k a).apply (−1/k) = −1/k; the merged move's second part with w = −1/k, read
    through apply. Mathlib: `Function.IsFixedPt` (generic). -/
theorem yield_composition_with_absorbing_element_equal_absorbing_element_at_wall (k a : K) (hk : k ≠ 0) :
    (view_as_affine_map k a).apply (-1 / k) = -1 / k := lawMap_fixes_wall k a hk

-- `pin`: same statement as `Moves.Borrowed.yield_composition_with_absorbing_element_equal_absorbing_element_at_wall`, kept there (one proof per fact, Dec 17, 2026).

end Field

/-! ## guards over a field; clamp; bracket -/

section FieldGuard
variable {K : Type} [Field K]

/-- Off the wall (slope ≠ 0) is guarded: composition never lands on the wall. If the product of two nonzero
    slopes were zero, multiplying by the first slope's inverse would make the second zero. -/
theorem guard_off_wall (k : K) : Guarded k (fun a => 1 + k * a ≠ 0) :=
  yield_slope_property_preserved_by_composition k (· ≠ 0) Field.zero_ne_one.symm fun x y hx hy h0 => hy <| by
    calc y = x⁻¹ * x * y := by rw [Field.inv_mul_cancel hx]; constructive_ring
      _ = x⁻¹ * (x * y) := by constructive_ring
      _ = 0 := by rw [h0]; constructive_ring

end FieldGuard

section OrderedGuard
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- A positive slope is guarded. -/
theorem guard_pos_slope (k : K) : Guarded k (fun a => 0 < 1 + k * a) :=
  yield_slope_property_preserved_by_composition k (0 < ·) OrderedFieldFacts.zero_lt_one fun _ _ => yield_product_keeps_sign_above_zero .strict

/-- **yield_probabilistic_sum_stays_in_unit_interval** (was clamp; guard on dial −1): chances stay in [0, 1]; a ∘ b = a + b − ab is the chance of either.
    Plain words: On dial −1, combining two chances gives another chance, so the answer stays between 0 and 1.
    Formal: Guarded (−1) (fun a => 0 ≤ a ∧ a ≤ 1): on dial −1, a ∘ b = a + b − ab stays in [0, 1] when a and b do.
Mathlib: `unitInterval`.
    Standard terms: probabilistic sum, a t-conorm (fuzzy logic); P(A or B) for independent events (probability); screen blend mode 1 − (1 − a)(1 − b) (graphics); reliability of parallel parts (engineering).
    Was: yield chance range (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_probabilistic_sum_stays_in_unit_interval : Guarded (-1 : K) (fun a => 0 ≤ a ∧ a ≤ 1) := by
  refine ⟨⟨by constructive_linarith, by constructive_linarith⟩, fun a b ⟨a0, a1⟩ ⟨b0, b1⟩ => ?_⟩
  have h1 : 0 ≤ (1 - a) * b := yield_product_keeps_sign_above_zero .weak (by constructive_linarith) b0
  have h2 : 0 ≤ (1 - a) * (1 - b) := yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (by constructive_linarith)
  show 0 ≤ circK (-1) a b ∧ circK (-1) a b ≤ 1
  unfold circK; constructor <;> constructive_linarith

-- `guard_chance`: same statement as `Moves.Borrowed.yield_probabilistic_sum_stays_in_unit_interval`, kept there (one proof per fact, Dec 17, 2026).

-- `bracket`: same statement as `Moves.Borrowed.yield_composition_monotone_in_both_inputs`, kept there (one proof per fact, Dec 17, 2026).

end OrderedGuard

section ConeOrder
open Moves.Limits
variable {R : Type} [CommRing R] (P : NonnegPart R)

/-- **yield_composition_monotone_in_both_inputs** (was bracket): composition keeps order wherever the slopes it uses are
    not negative, so a row [a₁, a₂] composed with a row [b₁, b₂] lands in [a₁ ∘ b₁, a₂ ∘ b₂]: one row stands for a whole
    range.
    Plain words: making either input bigger makes the composite bigger, as long as the operation's slope 1 + k·x is not
    negative at the inputs it multiplies by. On a nonnegative dial with nonnegative numbers that always holds.
    Formal: on a commutative ring with a notion of not negative P (`NonnegPart`; x ≤ y reads P.nonneg (y − x)): if
    a₂ − a₁, b₂ − b₁, 1 + k·a₁ and 1 + k·b₂ are not negative, so is circK k a₂ b₂ − circK k a₁ b₁, on every dial k,
    with no split on the sign of k, from a₂ ∘ b₂ − a₁ ∘ b₁ = (a₂ − a₁)(1 + k·b₂) + (b₂ − b₁)(1 + k·a₁). It needs only
    that sums and products of numbers that are not negative are not negative, so it never asks whether a number is
    negative.
    Shape: a ∘ b is the line of a applied to b, with slope 1 + k·a; a line whose stretch is not negative keeps order.
    The gap between the two composites is two strips: the rise in a stretched by b₂'s slope, and the rise in b
    stretched by a₁'s slope.
    Settings: fractions and any ordered field, with P := `NonnegPart.ofLinearOrder` (P.nonneg x is 0 ≤ x); the
    constructive reals and bracket numbers, with P := `NonnegPart.ofConstructiveReals`. Dial 0 ≤ k with nonnegative
    inputs (the first form of this move, both slopes at least 1); a chance on dial −1 (inputs at most 1); the bound for
    a chain of steps (yield aggregate bound by stepwise bound) calls it once per step.
    Standard terms: monotonicity of an operation in each argument; interval arithmetic (the row as an interval). -/
theorem yield_composition_monotone_in_both_inputs {k a₁ a₂ b₁ b₂ : R} (ha : P.nonneg (1 + k * a₁))
    (hb : P.nonneg (1 + k * b₂)) (h₁ : P.nonneg (a₂ - a₁)) (h₂ : P.nonneg (b₂ - b₁)) :
    P.nonneg (circK k a₂ b₂ - circK k a₁ b₁) := by
  have e : circK k a₂ b₂ - circK k a₁ b₁ = (a₂ - a₁) * (1 + k * b₂) + (b₂ - b₁) * (1 + k * a₁) := by
    unfold circK; constructive_ring
  rw [e]; exact P.add (P.mul h₁ hb) (P.mul h₂ ha)

/-- The slope of an aggregate is the product of its links' slopes, so it is not negative when none of theirs is:
    1 + k·xᵢ not negative for every link gives 1 + k·(the aggregate) not negative. -/
theorem aggregate_slope_nonneg (k : R) (l : List R) (h : ∀ x ∈ l, P.nonneg (1 + k * x)) : P.nonneg (1 + k * (chain k l).aggregate) :=
  guard_fold (yield_slope_property_preserved_by_composition k P.nonneg P.one fun _ _ => P.mul) l h

/-- **boundWithNonnegativeSlope**: a goes with a' when a is at most a' and neither slope is negative. Composition keeps it, by
    yield composition monotone in both inputs, so yield aggregate relation by stepwise relation carries it along a chain.
    Was: boundOnDial (renamed on review, Dec 23, 2026). -/
def boundWithNonnegativeSlope (k : R) : CompositionCompatibleRelation (circK k) 0 (circK k) 0 where
  rel a a' := P.nonneg (a' - a) ∧ P.nonneg (1 + k * a) ∧ P.nonneg (1 + k * a')
  identity := by
    rw [show (0 : R) - 0 = 0 by constructive_ring, show (1 : R) + k * 0 = 1 by constructive_ring]
    exact ⟨P.zero, P.one, P.one⟩
  composition h h' :=
    ⟨yield_composition_monotone_in_both_inputs P h.2.1 h'.2.2 h.1 h'.1,
      by rw [circK_lift]; exact P.mul h.2.1 h'.2.1, by rw [circK_lift]; exact P.mul h.2.2 h'.2.2⟩

/-- **yield aggregate bound by stepwise bound** (candidate move, query level; a flow move).
    Plain words: if every step is at most its limit, the steps compose to at most what the limits compose to, on any
    dial, as long as no step or limit makes the operation's slope negative.
    Formal: on a commutative ring with a notion of not negative P (`NonnegPart`), for a list of pairs (xᵢ, yᵢ) with
    yᵢ − xᵢ, 1 + k·xᵢ and 1 + k·yᵢ not negative: the aggregate of the yᵢ less that of the xᵢ is not negative. The dial k
    is a parameter; k = 0 is plain adding.
    A flow move: yield aggregate relation by stepwise relation (page 9.2.5.9) with the relation `boundWithNonnegativeSlope`, which calls
    yield composition monotone in both inputs once per step. The walk along the list is not repeated here.
    Shape: each step is a line with a stretch that is not negative, and such a line keeps order.
    Settings: fractions and any ordered field (P := `NonnegPart.ofLinearOrder`); the constructive reals and bracket
    numbers (P := `NonnegPart.ofConstructiveReals`, with `NonnegPart.le_iff_nonneg` reading a bracket inequality).
    Familiar terms: at k = 0, a telescoping sum of step bounds (the sum of the steps is at most the sum of their
    bounds); at k = 1, compounding growth (up to 10 percent, then up to 20 percent, is at most 32 percent in all);
    at k = −1, chances of either event (each at most its bound, the chance of any at most the bound's).
    Standard terms: comparison of sums (`Finset.sum_le_sum`) and of products (`Finset.prod_le_prod`) in Mathlib;
    compound growth bounds (finance).
    On sums: the dial-0 form for a sum over 0, …, m − 1 is `NonnegPart.rsum_le`, which reads this move through
    `aggregate_zero_range_eq_rsum`; on fractions it is `CircleOp.E.rsum_le`.
    Recipes (special cases kept here, not as moves of their own):
    - A sum under a geometric series: dial 0, step limits c·rᵏ with 0 ≤ r < 1, then the geometric total
      (`CircleOp.E.rsum_geometric`): the first m terms plus the tail c·rᵐ/(1 − r) are at most c/(1 − r). Familiar
      terms: the comparison test with a geometric series, a geometric majorant. Used for the Stirling step,
      page 9.2.5.4.41 (`atSum_le_cap`). Was the move yield partial sum at most geometric series by termwise bound.
    - A power sum with coefficients at or above 0 rises with its argument: dial 0, steps a_k·xᵏ, limits a_k·yᵏ, for
      every a_k ≥ 0 and 0 ≤ x ≤ y, each step from yield product monotone in one input with `pow_between`. Familiar
      terms: a power series with nonnegative coefficients, an absolutely monotone function. Used for sinh z / z,
      page 9.2.5.4.46 (`odd_part_cross_le`). Was the move yield power sum monotone in argument for nonnegative
      coefficients.
    - A run of steps under a staircase, on bracket numbers: dial 0 on the constructive reals, steps the falls of a
      number D, limits the falls of a staircase u; the two sums fold with `CircleOp.E.rsum_telescope` to
      D j − D (j + m) and u j − u (j + m). Used for the Stirling gap, page 9.2.5.4.42 (`gap_run_above`,
      `gap_run_below`). Was the move yield bound across many steps by telescoping step bounds.
    Was: yield bound across many steps by telescoping step bounds (made general over the dial on review, Dec 22, 2026,
    and over any notion of not negative, so fractions and bracket numbers share one proof).
    Was: yield chain bound by stepwise bound (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_bound_by_stepwise_bound (k : R) (l : List (R × R))
    (h : ∀ p ∈ l, P.nonneg (p.2 - p.1) ∧ P.nonneg (1 + k * p.1) ∧ P.nonneg (1 + k * p.2)) :
    P.nonneg ((chain k (l.map Prod.snd)).aggregate - (chain k (l.map Prod.fst)).aggregate) :=
  (yield_aggregate_relation_by_stepwise_relation (boundWithNonnegativeSlope P k) Prod.fst Prod.snd l h).1

/-- **yield limit of composition equal composition of limits** (candidate move, query level; a flow move).
    Plain words: if a is close to A and b is close to B, then a composed with b is close to A composed with B, on any
    dial, with an error you can write down. Read along a family whose errors shrink to nothing, the composites settle
    on the composition of the limits.
    Formal: on a commutative ring with a notion of not negative P and a half h (h + h = 1), with |k| ≤ K,
    |a − A| ≤ s, |b − B| ≤ t, |a| ≤ M and |B| ≤ N (`NonnegPart.sizeAtMost`):
    |a ∘ₖ b − A ∘ₖ B| ≤ s + t + K·(M·t + N·s), from
    a ∘ₖ b − A ∘ₖ B = (a − A) + (b − B) + k·(a·(b − B) + B·(a − A)). The dial k is a parameter.
    A flow move: it adds the two shifts (`sizeAtMost_add`) and bounds the cross term with the signed product bound
    (`sizeAtMost_mul`), with no order fact of its own.
    Shape: the composite is the sum plus the dial times the box a·b; moving a box's corner by (s, t) changes its area by
    at most the two thin strips M·t and N·s.
    Settings: fractions (P := `NonnegPart.ofLinearOrder`, h := 1/2); the constructive reals and bracket numbers
    (P := `NonnegPart.ofConstructiveReals`, h := ofQ (1/2)).
    Familiar terms: at k = 0, the limit of a sum is the sum of the limits (error s + t); at k = 1, the limit of a
    product through the lift A·B = 1 + (A − 1) ∘₁ (B − 1); the limit of a square with B = A.
    Standard terms: continuity of addition and multiplication (analysis; Mathlib `Filter.Tendsto.add`,
    `Filter.Tendsto.mul`); error propagation through a sum and a product (physics, engineering: δ(ab) ≈ a·δb + b·δa);
    interval arithmetic (computer science).
    Recipes (special cases kept here, not as moves of their own):
    - A product of limits: shift both families down by 1 (|(a − 1) − (A − 1)| ≤ s, same error), compose on dial 1
      with K = 1, and read (a − 1) ∘₁ (b − 1) = a·b − 1: |a·b − A·B| ≤ s + t + (M·t + N·s), M and N the sizes of
      a − 1 and B − 1.
    - A square of a limit: the product with b = a. Used for the bell's area squared, page 9.2.5.4.39
      (`yield_square_of_area_to_infinity_equal_by_shrinking_bound`). Was the move yield limit of squares equal square
      of limit. -/
theorem yield_limit_of_composition_equal_composition_of_limits {h : R} (hh : h + h = 1) {k K a b A B s t M N : R}
    (hk : P.sizeAtMost k K) (ha : P.sizeAtMost (a - A) s) (hb : P.sizeAtMost (b - B) t)
    (haM : P.sizeAtMost a M) (hBN : P.sizeAtMost B N) :
    P.sizeAtMost (circK k a b - circK k A B) (s + t + K * (M * t + N * s)) := by
  have e : circK k a b - circK k A B = (a - A) + (b - B) + k * (a * (b - B) + B * (a - A)) := by
    unfold circK; constructive_ring
  rw [e]
  exact P.sizeAtMost_add (P.sizeAtMost_add ha hb)
    (P.sizeAtMost_mul hh hk (P.sizeAtMost_add (P.sizeAtMost_mul hh haM hb) (P.sizeAtMost_mul hh hBN ha)))

end ConeOrder

/-! ## The three kept despite "no gain": decline (NULL), unroll (lazy streams), swizzle

Each was first marked "no gain" because it does not shorten a proof. They are kept because each is reversible and
shows where it comes from: a known idea is better as one named function than written out longer each time. -/

section Decline
variable {K : Type} [Field K] [DecidableEq K]

/-- The input that gives c, or nothing at the wall: no junk value. -/
def solveOpt (f : Aff K) (c : K) : Option K := if f.slope = 0 then none else some ((c - f.b) / f.slope)

/-- **decline**: an answer that comes back is a real answer...
    Not an RCL move: the move decline was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `Option` (core Lean). -/
theorem decline_some {f : Aff K} {c x : K} (h : solveOpt f c = some x) : f.apply x = c := by
  unfold solveOpt at h
  split at h
  · cases h
  · rename_i hm
    cases h
    exact solve f c hm

/-- ... and nothing comes back exactly at the wall. -/
theorem decline_none (f : Aff K) (c : K) : solveOpt f c = none ↔ f.slope = 0 := by
  unfold solveOpt; split <;> simp_all

end Decline

section Unroll
variable {R : Type} [CommSemiring R]

/-- The fold of the first n values of an endless list (a stream), computed only as far as asked. -/
def unroll (k : R) (s : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => circK k (unroll k s n) (s n)

/-- `unroll` of a stream is the aggregate of its first n values. -/
theorem aggregate_range_eq_unroll (k : R) (s : Nat → R) : ∀ n, (chain k ((List.range n).map s)).aggregate = unroll k s n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, fold_append, aggregate_range_eq_unroll k s n]
    exact congrArg (circK k _) (circK_zero k (s n))

/-- **unroll**: any prefix's slope is the product of its slopes, with no limit taken. -/
theorem unroll_stretch (k : R) (s : Nat → R) : ∀ n, 1 + k * unroll k s (n + 1) = (1 + k * unroll k s n) * (1 + k * s n)
  | n => by simp only [unroll]; exact CircleOp.circK_lift k _ _

/-- Unroll m values, then n more: the same as m + n at once (the stream shifted by m for the rest).
    Not an RCL move: the move unroll was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `Function.iterate_add`. -/
theorem unroll_add (k : R) (s : Nat → R) (m n : Nat) :
    unroll k s (m + n) = circK k (unroll k s m) (unroll k (fun i => s (m + i)) n) := by
  rw [← aggregate_range_eq_unroll, List.range_add, List.map_append, fold_append, List.map_map, aggregate_range_eq_unroll]
  exact congrArg (circK k _) (aggregate_range_eq_unroll k (fun i => s (m + i)) n)

/-- A guard holds at every depth of the stream. -/
theorem guard_unroll {k : R} {P : R → Prop} (h : Guarded k P) (s : Nat → R) (hs : ∀ i, P (s i)) (n : Nat) :
    P (unroll k s n) := by
  rw [← aggregate_range_eq_unroll]
  exact guard_fold h _ fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact hs i

end Unroll

section Swizzle
variable {K : Type} [CommRing K]

/-- Swap the two parts of a two-part number (v.yx). -/
def swizzle (z : K × K) : K × K := (z.2, z.1)

/-- **swizzle** is its own undo... -/
theorem swizzle_twice (z : K × K) : swizzle (swizzle z) = z := rfl

/-- ... keeps the size ... -/
theorem swizzle_size (z : K × K) : Moves.Shortcuts.size2 (swizzle z) = Moves.Shortcuts.size2 z := by
  unfold Moves.Shortcuts.size2 swizzle; simp only; constructive_ring

/-- ... and goes through a product by mirroring the other factor: (zw).yx = z.yx · w̄. -/
theorem swizzle_cmul (z w : K × K) :
    swizzle (Moves.Shortcuts.cmul z w) = Moves.Shortcuts.cmul (swizzle z) (Moves.Shortcuts.conj w) := by
  unfold swizzle Moves.Shortcuts.cmul Moves.Shortcuts.conj; simp only [Prod.mk.injEq]; constructor <;> first | trivial | constructive_ring

end Swizzle

section Examples

example (a b c d : Int) : (chain 2 ([a, b] ++ [c, d])).aggregate = circK 2 (chain 2 [a, b]).aggregate (chain 2 [c, d]).aggregate := fold_append 2 _ _

end Examples

end Moves.Borrowed

/-! ## The functional veneer: map, filter, fold, zip, scan

Operations like JavaScript's map, each a name and the core Lean function it stands for: a thin veneer over the core
function. Monads are left out on purpose, so the language stays easy to follow. Each name below is one line over a core
Lean list function, with one move that says what it does with the operation. -/

namespace Moves.Veneer

open CircleOp Lean.Grind Moves Moves.Borrowed

variable {R : Type} [CommSemiring R]

/-- **map** is `List.map`: do f to every item. -/
abbrev map {α β : Type} (f : α → β) (l : List α) : List β := List.map f l

/-- **filter** is `List.filter`: keep the items that pass the test. -/
abbrev filter {α : Type} (p : α → Bool) (l : List α) : List α := List.filter p l

/-- **fold** is the aggregate of a chain under its programming name: compose every item, starting from 0. New text says
    aggregate. -/
abbrev fold (k : R) (l : List R) : R := (chain k l).aggregate

/-- **zip** is `List.zipWith` with the operation: compose two lists item by item. -/
abbrev zip (k : R) (l l' : List R) : List R := List.zipWith (circK k) l l'

/-- **scan** is `List.scanl` with the operation: the running aggregates, 0 first (winding as accumulated turning). -/
abbrev scan (k : R) (l : List R) : List R := List.scanl (circK k) 0 l

/-- fold is the aggregate of the chain.
    Not an RCL move: the move fold was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.prod`, `List.foldr`. -/
theorem fold_is_aggregate (k : R) (l : List R) : fold k l = (chain k l).aggregate := rfl

/-- **map through a fold**: a map that carries composition on dial k to composition on dial k′, and 0 to 0, goes
    through the whole fold. The lift (to lines) and every camera move that keeps composition are of this kind.
    Not an RCL move: the move map was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `map_list_prod`. -/
theorem map_fold {k k' : R} (f : R → R) (hf : ∀ a b, f (circK k a b) = circK k' (f a) (f b)) (h0 : f 0 = 0)
    (l : List R) : f (fold k l) = fold k' (map f l) := map_aggregate f h0 hf l

/-- **filter under a guard**: a guarded property holds for the fold of the items that pass a test, if every item
    that passes has it.
    Not an RCL move: the move filter was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.filter`. -/
theorem filter_guard {k : R} {P : R → Prop} (h : Guarded k P) (p : R → Bool) (l : List R)
    (hl : ∀ a ∈ l, p a = true → P a) : P (fold k (filter p l)) := by
  rw [fold_is_aggregate]
  exact guard_fold h _ fun a ha => by
    have := List.mem_filter.mp ha
    exact hl a this.1 this.2

/-- **zip** as a move: fold the zip, or fold each list and compose.
    Not an RCL move: the move zip was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.zipWith`. -/
theorem zip_fold' (k : R) (l l' : List R) (h : l.length = l'.length) :
    fold k (zip k l l') = circK k (fold k l) (fold k l') := by
  rw [fold_is_aggregate, fold_is_aggregate, fold_is_aggregate]; exact zip_fold k l l' h

/-- **scan under a guard**: every running aggregate has a guarded property, if every item has it.
    Not an RCL move: the move scan was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.scanl`. -/
theorem scan_guard {k : R} {P : R → Prop} (h : Guarded k P) :
    ∀ (l : List R) (b : R), P b → (∀ a ∈ l, P a) → ∀ x ∈ List.scanl (circK k) b l, P x
  | [], b, hb, _, x, hx => by rw [List.scanl_nil, List.mem_singleton] at hx; rw [hx]; exact hb
  | a :: l, b, hb, hl, x, hx => by
    rw [List.scanl_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact scan_guard h l _ (h.2 b a hb (hl a (by simp))) (fun z hz => hl z (by simp [hz])) x hx

theorem scan_guard' {k : R} {P : R → Prop} (h : Guarded k P) (l : List R) (hl : ∀ a ∈ l, P a) :
    ∀ x ∈ scan k l, P x := scan_guard h l 0 h.1 hl

/-! ### unnest (LINQ's SelectMany)

Picked from the LINQ survey on 9.2.5.1 (SelectMany).
`unnest f l` is `List.flatMap f l`: turn every item into a list and run the lists together, as SQL's `UNNEST` opens a
nested column into rows. The move is that a chain of chains is one chain: compose each block, then compose the
results, or compose everything at once. Flatten after map, with no monad. -/

/-- **unnest** is `List.flatMap`: turn every item into a list, then run the lists together. -/
abbrev unnest {α β : Type} (f : α → List β) (l : List α) : List β := List.flatMap f l

/-- **unnest a list of blocks**: folding the blocks run together is folding each block, then folding the results. -/
theorem unnest_blocks (k : R) (ls : List (List R)) : fold k ls.flatten = fold k (map (fold k) ls) :=
  yield_aggregate_equal_by_regrouped_composition k (.refl _)

/-- **unnest**: a chain of chains is one chain, with the same aggregate. Folding the unnested list is folding each item's block, then folding
    the results; one statement for any number of blocks of any size.
    Not an RCL move: the move unnest was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.prod_flatten` (core Lean). -/
theorem unnest_fold {α : Type} (k : R) (f : α → List R) (l : List α) :
    fold k (unnest f l) = fold k (map (fun x => fold k (f x)) l) := by
  show fold k (List.flatMap f l) = _
  rw [List.flatMap_def, unnest_blocks]; show fold k (List.map (fold k) (List.map f l)) = _; rw [List.map_map]; rfl

example (a b c d e : Int) : fold 2 (unnest id [[a, b], [c], [d, e]]) = fold 2 [fold 2 [a, b], fold 2 [c], fold 2 [d, e]] :=
  unnest_fold 2 id _

/-! ### probe (LINQ's Any) and cut (LINQ's Take, Skip, TakeWhile, SkipWhile)

The top three of the LINQ survey on 9.2.5.1.

**probe** asks a chain's aggregate a yes-or-no question by asking its pieces. It works for any test that a composition
passes exactly when one of its two pieces does and that 0 fails, the way a product is 0 exactly when a factor is.
Being on the wall −1/k is such a test, because the slope of an aggregate is the product of the slopes (`yield_slope_of_composition_equal_product_of_slopes_of_numbers`).

**cut** splits a chain at any point and glues it back: its aggregate is that of the first part composed
with that of the rest. `cut_while` cuts where a test first fails, such as the rising part of a one-peak list. -/

/-- An "or" run along a list says that some item passes. -/
theorem foldr_or_iff {α : Type} (P : α → Prop) : ∀ l : List α, (l.map P).foldr Or False ↔ ∃ a ∈ l, P a
  | [] => ⟨False.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | a :: l => (or_congr Iff.rfl (foldr_or_iff P l)).trans
      ⟨fun h => h.elim (fun h => ⟨a, List.mem_cons_self, h⟩) fun ⟨b, hb, h⟩ => ⟨b, List.mem_cons_of_mem a hb, h⟩,
        fun ⟨_, hb, h⟩ => (List.mem_cons.mp hb).elim (fun e => .inl (e ▸ h)) fun hb => .inr ⟨_, hb, h⟩⟩

/-- **probe**: a test that a composition passes exactly when one piece does, and that 0 fails, holds for a
    chain's aggregate exactly when it holds for some piece. The yes-or-no-test setting of yield aggregate relation by stepwise relation
    (page 9.2.5.9). -/
theorem probe {k : R} {P : R → Prop} (hP : ∀ a b, P (circK k a b) ↔ P a ∨ P b) (h0 : ¬ P 0) (l : List R) :
    P (fold k l) ↔ ∃ a ∈ l, P a := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofTest P h0 hP) (fun a => a) P l fun _ _ => Iff.rfl
  rw [List.map_id'] at c
  exact Iff.trans c (foldr_or_iff P l)

/-- **yield_zero_product_property_of_aggregate** (was probe the wall): a chain's aggregate lands on the wall −1/k (its slope 1 + k·x is 0) exactly when some piece does. Needs
    values where a product is 0 only when a factor is (whole numbers, fractions), and 1 ≠ 0.
    Plain words: Numbers compose to the wall (slope 0) exactly when one of them is on it.
    Formal: where products vanish only through a factor and 1 ≠ 0: 1 + k·fold k l = 0 ↔ ∃ a ∈ l, 1 + k·a = 0.
Mathlib: `List.prod_eq_zero_iff`.
    Was: is on wall (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: zero-product property, no zero divisors (algebra; Mathlib `mul_eq_zero`, `NoZeroDivisors`); absorbing element (computer science).
    Was: yield chain equals absorbing element iff some piece does (naming pass, Dec 14, 2026: "All of them").
    Was: yield zero product property of chain (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links).
-/
theorem yield_zero_product_property_of_aggregate {k : R} (hz : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (h1 : (1 : R) ≠ 0) (l : List R) :
    1 + k * fold k l = 0 ↔ ∃ a ∈ l, 1 + k * a = 0 := by
  refine probe (P := fun x => 1 + k * x = 0) (fun a b => ?_) ?_ l
  · show 1 + k * circK k a b = 0 ↔ _
    rw [CircleOp.circK_lift]
    constructor
    · exact hz _ _
    · rintro (h | h)
      · rw [h, Semiring.zero_mul]
      · rw [h, Semiring.mul_zero]
  · show ¬ (1 + k * 0 = 0)
    rw [Semiring.mul_zero, Semiring.add_zero]; exact h1

-- `probe_wall`: same statement as `Moves.Veneer.yield_zero_product_property_of_aggregate`, kept there (one proof per fact, Dec 17, 2026).

/-- **cut**: a chain's aggregate is that of its first n pieces composed with that of the rest.
    Not an RCL move: the move cut was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `List.prod_append` (core Lean). -/
theorem cut (k : R) (n : Nat) (l : List R) :
    fold k l = circK k (fold k (l.take n)) (fold k (l.drop n)) := by
  rw [fold_is_aggregate, fold_is_aggregate, fold_is_aggregate, ← fold_append, List.take_append_drop]

/-- **cut where a test first fails** (TakeWhile and SkipWhile): the aggregate of the pieces up to the first
    one that fails, composed with the aggregate from there on. -/
theorem cut_while (k : R) (p : R → Bool) (l : List R) :
    fold k l = circK k (fold k (l.takeWhile p)) (fold k (l.dropWhile p)) := by
  rw [fold_is_aggregate, fold_is_aggregate, fold_is_aggregate, ← fold_append, List.takeWhile_append_dropWhile]

example (a b c : Int) (h : 1 + 2 * b = 0) : 1 + 2 * fold 2 [a, b, c] = 0 :=
  (yield_zero_product_property_of_aggregate (fun x y => Int.mul_eq_zero.mp) (by decide) _).mpr ⟨b, by simp, h⟩

end Moves.Veneer
