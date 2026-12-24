/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross: two borrowed operations as proof moves (tree 9.2.5.1)
  =========================================================================================================

  Two operations from the catalogue of borrowed operations (page 9.2.5.1), tried in Lean on Dec 10, 2026.

  **GROUP BY.** A chain a₁ ∘ a₂ ∘ … ∘ aₙ on dial k, expanded and grouped by how many elements each product
  uses: the products of size j are the elementary symmetric function eⱼ, and their weight is k^(j−1).
      a₁ ∘ … ∘ aₙ = e₁ + k·e₂ + k²·e₃ + … + k^(n−1)·eₙ.
  Three elements give the three-way expansion `dial_three` (page 0.2.2) as one instance. The proof is the
  fold–map fusion of the catalogue: the slope of the aggregate is the product of the slopes, 1 + k·(aggregate) =
  ∏(1 + k·aᵢ), and expanding a product of (1 + k·aᵢ) is what elementary symmetric functions count.

  **Cross product.** Send a line y = m·x + b to its arrow (m − 1, b). The order gap of two lines is the
  cross product (2×2 determinant) of their arrows, for any two lines, on a dial or not. A line on dial k has
  arrow a·(k, 1): every line on one dial points the same way, so same-dial arrows are parallel and their
  cross product is 0 (that is swap), and across two dials the cross product is a·b·(k₁ − k₂). The move
  `yield_commutator_equal_translation_by_cross_product` swaps two lines on any dials at the price of a shift by their cross product, and over a
  field, two lines that move 0 commute exactly when they lie on one dial.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Borrowed

open CircleOp SlopeIntercept Lean.Grind Moves

set_option linter.unusedSectionVars false

/-! ## 1. GROUP BY: the aggregate grouped by layer size -/

section GroupBy
variable {R : Type} [CommSemiring R]

/-- The elementary symmetric function eⱼ: the sum of the products of the j-element sub-lists. -/
def esymm : List R → Nat → R
  | _, 0 => 1
  | [], _ + 1 => 0
  | a :: l, j + 1 => esymm l (j + 1) + a * esymm l j

/-- GROUP BY layer: the first n layers, e₁ + k·e₂ + … + k^(n−1)·eₙ. -/
def layers (k : R) (l : List R) : Nat → R
  | 0 => 0
  | n + 1 => layers k l n + k ^ n * esymm l (n + 1)

/-- The slope of a chain's aggregate is the product of the slopes of its links: the map setting of yield aggregate relation by
    stepwise relation (page 9.2.5.9), for the map a ↦ 1 + k·a, which turns composing into multiplying. -/
theorem stretch_aggregate (k : R) (l : List R) :
    1 + k * (chain k l).aggregate = (l.map (fun a => 1 + k * a)).foldr (· * ·) 1 :=
  map_aggregate (fun a => 1 + k * a) (by constructive_ring) (circK_lift k) l

/-- No sub-list is longer than the list. -/
theorem esymm_of_lt : ∀ (l : List R) (j : Nat), l.length < j → esymm l j = 0
  | [], 0, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_lt_zero _)
  | a :: l, j + 1, h => by
    simp only [List.length_cons] at h
    simp only [esymm]
    rw [esymm_of_lt l (j + 1) (by constructive_linarith), esymm_of_lt l j (by constructive_linarith)]; constructive_ring

/-- Past the list's length, more layers add nothing. -/
theorem layers_stable (k : R) (l : List R) (n : Nat) (h : l.length ≤ n) :
    layers k l (n + 1) = layers k l n := by
  simp only [layers]; rw [esymm_of_lt l (n + 1) (by constructive_linarith)]; constructive_ring

/-- The layers counted from size 0: 1 + k·(the first n layers). -/
def layers0 (k : R) (l : List R) : Nat → R
  | 0 => 0
  | n + 1 => layers0 k l n + k ^ n * esymm l n

theorem layers0_succ (k : R) (l : List R) : ∀ n, layers0 k l (n + 1) = 1 + k * layers k l n
  | 0 => by simp only [layers0, layers, esymm]; constructive_ring
  | n + 1 => by
    rw [layers0, layers0_succ k l n, layers]
    have : k ^ (n + 1) = k * k ^ n := by rw [view_as_power_with_one_factor_split_off]; constructive_ring
    rw [this]; constructive_ring

/-- One more element: the layers of a :: l are a, the layers of l, and a times k times the layers of l. -/
theorem layers_cons (k a : R) (l : List R) :
    ∀ n, layers k (a :: l) (n + 1) = a + layers k l (n + 1) + k * a * layers k l n := by
  have step : ∀ n, layers k (a :: l) n = layers k l n + a * layers0 k l n := by
    intro n
    induction n with
    | zero => simp only [layers, layers0]; constructive_ring
    | succ n ih => simp only [layers, layers0, esymm]; rw [ih]; constructive_ring
  intro n
  rw [step, layers0_succ]; constructive_ring

/-- **GROUP BY**: a chain's aggregate is its layers, the products of each size weighted by k^(size − 1).
    Plain words: A long chain of compositions splits into layers: the single numbers, then all products of two, of three, and so on.
    Formal: (chain k l).aggregate = layers k l l.length, layer j being the sum of the j-fold products of l weighted by k^(j − 1).
Mathlib: `Finset.prod_one_add`.
    Was: GROUP BY (chain_groupBy) (renamed in the Dec 14, 2026 move review; the old name is kept here so readers can map it).
    Was: yield chain equal weighted sum of elementary symmetric polynomials (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials (k : R) (l : List R) : (chain k l).aggregate = layers k l l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [aggregate_cons, List.length_cons]
    rw [layers_cons, layers_stable k l l.length (Nat.le_refl _), ← ih]; unfold circK; constructive_ring

/-- Three elements: `dial_three` as one instance of GROUP BY. -/
theorem groupBy_three (k a b c : R) :
    (chain k [a, b, c]).aggregate = (a + b + c) + k * (a * b + b * c + c * a) + k * k * (a * b * c) := by
  rw [yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials]; simp only [List.length_cons, List.length_nil, layers, esymm]; constructive_ring

/-- The layers in a fixed order are the aggregate in that order (one bracketing of three). -/
theorem aggregate_three (k a b c : R) : (chain k [a, b, c]).aggregate = circK k a (circK k b c) := by
  simp only [aggregate_cons, aggregate_nil]; unfold circK; constructive_ring

end GroupBy

/-! ## 2. The cross product: the order gap as a determinant -/

section Cross
variable {R : Type} [CommRing R]

/-- The arrow of a line y = m·x + b is (m − 1, b): how far it is from y = x. -/
def arrow (f : Aff R) : R × R := (f.slope - 1, f.b)

/-- The cross product (2×2 determinant) of two arrows. -/
def cross (u v : R × R) : R := u.1 * v.2 - v.1 * u.2

/-- A line on dial k has arrow a·(k, 1): every line on one dial points the same way. -/
theorem arrow_lift (k a : R) : arrow (lawMap k a) = (a * k, a * 1) := by
  unfold arrow lawMap; simp only [Prod.mk.injEq]; constructor <;> constructive_ring

/-- **The order gap is a cross product**, for any two lines. -/
theorem order_gap_cross (f g : Aff R) :
    (Aff.comp f g).b - (Aff.comp g f).b = cross (arrow f) (arrow g) := by
  rw [order_gap]; rfl

/-- **yield commutator equal translation by cross product** (merges swap and swap across,
    the Dec 14, 2026 move review).
    Plain words: Two lines composed in either order differ only by a shift, and the shift is the cross product of their arrows.
    Formal: for f, g : Aff R, f ⊚ g = (shift by cross (arrow f) (arrow g)) ⊚ (g ⊚ f), the shift being the line ⟨1, cross⟩.
    Settings: two dials, shift a·b·(k₁ − k₂) (`swap_across_dials`); one dial, shift 0, which is commutativity
    (`yield_commutator_equal_translation_by_cross_product_same_dial`, was swap, page 9.2.5).
    Familiar names: the commutator of two affine maps is a translation; commutativity on one dial.
    Mathlib: `mul_comm` on `Weighted k`; `AffineMap` composition (affine maps in general don't commute).
    Was: swap across.
    Standard terms: group commutator (algebra; Mathlib `commutatorElement`); transform order matters (graphics); commutator [A, B] (physics).
    Was: yield composition equal reversed composition shifted by cross product (renamed in the Dec 14, 2026 naming pass). -/
theorem yield_commutator_equal_translation_by_cross_product (f g : Aff R) :
    Aff.comp f g = Aff.comp ⟨1, cross (arrow f) (arrow g)⟩ (Aff.comp g f) := by
  unfold Aff.comp cross arrow; apply Aff.ext' <;> simp only <;> constructive_ring

/-- Across two dials the cross product is a·b·(k₁ − k₂), the determinant of the directions (k₁, 1), (k₂, 1). -/
theorem cross_dials (k₁ k₂ a b : R) :
    cross (arrow (lawMap k₁ a)) (arrow (lawMap k₂ b)) = a * b * (k₁ * 1 - k₂ * 1) := by
  rw [arrow_lift, arrow_lift]; unfold cross; simp only; constructive_ring

/-- One dial: parallel arrows, cross product 0, so the shift is nothing (the same-dial setting). -/
theorem cross_same_dial (k a b : R) : cross (arrow (lawMap k a)) (arrow (lawMap k b)) = 0 := by
  rw [cross_dials]; constructive_ring

-- `order_gap_dials'` (`order_gap_dials` (page 0.7) read as a determinant): same statement as `SlopeIntercept.order_gap_dials`, kept there (one proof per fact, Dec 17, 2026).

/-- The cross product turns sign when the two lines swap. -/
theorem cross_swap (u v : R × R) : cross v u = -cross u v := by unfold cross; constructive_ring

/-- Two lines commute exactly when the cross product of their arrows is 0.
    Plain words: Test whether two lines give the same result in either order: they do exactly when their cross product is zero.
    Formal: f ⊚ g = g ⊚ f ↔ cross (arrow f) (arrow g) = 0.
Mathlib: `Commute` (generic; ours is the cross-product test).
    Was: is commuting (renamed in the Dec 14, 2026 move review; the old name is kept here so readers can map it).
    Standard terms: commuting elements (algebra; Mathlib `Commute`); when two transforms can be swapped (graphics); commuting observables (physics).
    Was: yield lines commute iff cross product is zero (renamed in the Dec 14, 2026 naming pass).
-/
theorem yield_affine_maps_commute_iff_cross_product_is_zero (f g : Aff R) :
    Aff.comp f g = Aff.comp g f ↔ cross (arrow f) (arrow g) = 0 := by
  constructor
  · intro h; rw [← order_gap_cross, h]; constructive_ring
  · intro h; rw [yield_commutator_equal_translation_by_cross_product f g, h]; exact Aff.id_comp _

-- `comm_iff_cross`: same statement as `Moves.Borrowed.yield_affine_maps_commute_iff_cross_product_is_zero`, kept there (one proof per fact, Dec 17, 2026).

/-- swap across in use: two lines on dials k₁ and k₂ swap at the price of a shift by a·b·(k₁ − k₂). -/
theorem swap_across_dials (k₁ k₂ a b : R) :
    Aff.comp (lawMap k₁ a) (lawMap k₂ b)
      = Aff.comp ⟨1, a * b * (k₁ * 1 - k₂ * 1)⟩ (Aff.comp (lawMap k₂ b) (lawMap k₁ a)) := by
  rw [yield_commutator_equal_translation_by_cross_product, cross_dials]

end Cross

section CrossField
variable {K : Type} [Field K]

/-- The dial of a line that moves 0 is k = (m − 1)/b: the line is lawMap k b. -/
theorem on_dial (f : Aff K) (hb : f.b ≠ 0) : f = lawMap ((f.slope - 1) / f.b) f.b := by
  have hi : f.b⁻¹ * f.b = 1 := by rw [CommSemiring.mul_comm]; exact yield_equal_one_from_product_with_inverse .second _ hb
  unfold lawMap; apply Aff.ext' <;> simp only
  rw [Field.div_eq_mul_inv]
  calc f.slope = 1 + (f.slope - 1) * (f.b⁻¹ * f.b) := by rw [hi]; constructive_ring
    _ = _ := by constructive_ring

/-- **Commute exactly when on one dial**: two lines that move 0 commute if and only if they have the same dial. -/
theorem comm_iff_same_dial (f g : Aff K) (hf : f.b ≠ 0) (hg : g.b ≠ 0) :
    Aff.comp f g = Aff.comp g f ↔ (f.slope - 1) / f.b = (g.slope - 1) / g.b := by
  have hf' : f.b * f.b⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hf
  have hg' : g.b * g.b⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hg
  rw [yield_affine_maps_commute_iff_cross_product_is_zero]; unfold cross arrow; simp only; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  constructor
  · intro h
    have e : (f.slope - 1) * g.b = (g.slope - 1) * f.b := by
      calc (f.slope - 1) * g.b = ((f.slope - 1) * g.b - (g.slope - 1) * f.b) + (g.slope - 1) * f.b := by
            constructive_ring
        _ = (g.slope - 1) * f.b := by rw [h]; constructive_ring
    calc (f.slope - 1) * f.b⁻¹ = (f.slope - 1) * g.b * (f.b⁻¹ * g.b⁻¹) := by
          rw [show (f.slope - 1) * g.b * (f.b⁻¹ * g.b⁻¹) = (f.slope - 1) * f.b⁻¹ * (g.b * g.b⁻¹) by constructive_ring,
            hg']; constructive_ring
      _ = (g.slope - 1) * f.b * (f.b⁻¹ * g.b⁻¹) := by rw [e]
      _ = (g.slope - 1) * g.b⁻¹ := by
          rw [show (g.slope - 1) * f.b * (f.b⁻¹ * g.b⁻¹) = (g.slope - 1) * g.b⁻¹ * (f.b * f.b⁻¹) by constructive_ring,
            hf']; constructive_ring
  · intro h
    calc (f.slope - 1) * g.b - (g.slope - 1) * f.b
        = ((f.slope - 1) * f.b⁻¹) * (f.b * g.b) - (g.slope - 1) * f.b := by
          rw [show ((f.slope - 1) * f.b⁻¹) * (f.b * g.b) = (f.slope - 1) * g.b * (f.b * f.b⁻¹) by constructive_ring,
            hf']; constructive_ring
      _ = ((g.slope - 1) * g.b⁻¹) * (f.b * g.b) - (g.slope - 1) * f.b := by rw [h]
      _ = 0 := by
          rw [show ((g.slope - 1) * g.b⁻¹) * (f.b * g.b) = (g.slope - 1) * f.b * (g.b * g.b⁻¹) by constructive_ring,
            hg']; constructive_ring

end CrossField

end Moves.Borrowed
