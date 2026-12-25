import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder

/-!
# Rows and columns of a rising-times-falling surface (page 9.2.5.4.49)

Stage 6c, part 1, of rung 6 (Beta moments) on the bound ladder toward Lee–Yang (docs/LEE-YANG-BOUNDS.md).

A surface on a rectangle [a, b] × [c, d] whose height is a rising part times a falling part (rising and falling in
both directions together) has the same area whether you add up its rows or its columns.

* **Cells.** Cut the rectangle into cells. A cell's floor is the rising part's lower cut at its low corner times the
  falling part's at its high corner; its ceiling is the other way round. Every point of the cell sits between them.
* **Two-direction telescope.** The ceiling-minus-floor sum over all cells telescopes along both directions, through
  the potential βA − αB, and comes out at most 2αβ(N + M) + NMδ(α + β): small once both grids are fine and the
  precision is high (`grid_telescope`, `cells_close`).
* **Swap.** Rows (lines x = const) and columns (lines y = const) are each a `RisingFalling` shape, so each has an
  area; the cell sums bound both, so `yield_equal_iterated_areas_by_swapping_order` (page 9.2.5.4.38) gives
  rows = columns (`row_areas_equiv_column_areas`).

Known math (Fubini's theorem for a bounded monotone-in-each-factor surface on a rectangle), reframed on brackets of
fractions in core Lean. Part 2 (page 9.2.5.4.50, next) pushes the rectangle out to the quarter-plane for
B(a, b)·Γ(a + b) = Γ(a)·Γ(b).
-/

namespace Moves.Limits.SwapRisingFalling

open Moves.Limits.NegativePowers Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.SwapOrder
open CircleOp.E Moves

/-! ## A grid telescope in two directions -/

section Generic
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽]
attribute [local instance] Semiring.natCast

/-- h(x) − h(y) ≤ 2αβ for h = βA − αB with A in [0, α] and B in [0, β]. -/
theorem potential_gap_le {α β A A₁ B B₁ : 𝔽} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A₁) (hA' : A ≤ α)
    (hB : 0 ≤ B) (hB' : B₁ ≤ β) : (β * A - α * B) - (β * A₁ - α * B₁) ≤ 2 * (α * β) := by
  have t1 := yield_product_monotone_in_one_input .weak .second hA' hβ
  have t2 := yield_product_monotone_in_one_input .weak .second hB' hα
  have t3 := yield_product_monotone_in_one_input .weak .second hA hβ
  have t4 := yield_product_monotone_in_one_input .weak .second hB hα
  simp only [ProductInput.withFactor, Strictness.bound] at t1 t2 t3 t4
  have t1' : β * A ≤ β * α := t1
  have t2' : α * B₁ ≤ α * β := t2
  have t3' : β * 0 ≤ β * A₁ := t3
  have t4' : α * 0 ≤ α * B := t4
  constructive_linarith

variable [OrderedFieldFacts.WholeNumbersUnbounded 𝔽]

/-- **The two-direction telescope.** On an (N + 1) × (M + 1) grid of points, with A a lower and A' an upper cut of a
    surface rising in both directions, B and B' the same for one falling in both, all within δ of each other, the cell
    gaps A'(i+1, j+1)·B'(i, j) − A(i, j)·B(i+1, j+1) add up to at most 2αβ(N + M) + NMδ(α + β). -/
theorem grid_telescope (A A' B B' : Nat → Nat → 𝔽) (N M : Nat) {α β δ : 𝔽} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA0 : ∀ i j, i ≤ N → j ≤ M → 0 ≤ A i j) (hAa : ∀ i j, i ≤ N → j ≤ M → A i j ≤ α)
    (hAd : ∀ i j, i ≤ N → j ≤ M → A' i j ≤ A i j + δ)
    (hAA : ∀ i j, i < N → j < M → A i j ≤ A' (i + 1) (j + 1))
    (hB0 : ∀ i j, i ≤ N → j ≤ M → 0 ≤ B i j) (hBb : ∀ i j, i ≤ N → j ≤ M → B' i j ≤ β)
    (hBB' : ∀ i j, i ≤ N → j ≤ M → B i j ≤ B' i j) (hBd : ∀ i j, i ≤ N → j ≤ M → B' i j ≤ B i j + δ)
    (hBB : ∀ i j, i < N → j < M → B (i + 1) (j + 1) ≤ B' i j) :
    rsum (fun j => rsum (fun i => A' (i + 1) (j + 1) * B' i j - A i j * B (i + 1) (j + 1)) N) M ≤
      2 * (α * β) * ((N : 𝔽) + M) + (N : 𝔽) * M * (δ * (α + β)) := by
  let h : Nat → Nat → 𝔽 := fun i j => β * A i j - α * B i j
  have cell : ∀ j, j < M → ∀ i, i < N → A' (i + 1) (j + 1) * B' i j - A i j * B (i + 1) (j + 1) ≤
      ((h (i + 1) (j + 1) - h i (j + 1)) + (h i (j + 1) - h i j)) + δ * (α + β) := by
    intro j hj i hi
    have e1 := hAA i j hi hj
    have e2 := hBB i j hi hj
    have t1 := yield_product_monotone_in_one_input .weak .second (hBb i j (by constructive_linarith) (by constructive_linarith))
      (show 0 ≤ A' (i + 1) (j + 1) - A i j by constructive_linarith)
    have t2 := yield_product_monotone_in_one_input .weak .first (hAa i j (by constructive_linarith) (by constructive_linarith))
      (show 0 ≤ B' i j - B (i + 1) (j + 1) by constructive_linarith)
    have t3 := yield_product_monotone_in_one_input .weak .second
      (show A' (i + 1) (j + 1) - A (i + 1) (j + 1) ≤ δ by have := hAd (i + 1) (j + 1) (by constructive_linarith) (by constructive_linarith); constructive_linarith) hβ
    have t4 := yield_product_monotone_in_one_input .weak .second
      (show B' i j - B i j ≤ δ by have := hBd i j (by constructive_linarith) (by constructive_linarith); constructive_linarith) hα
    simp only [ProductInput.withFactor, Strictness.bound] at t1 t2 t3 t4
    have t1' : (A' (i + 1) (j + 1) - A i j) * B' i j ≤ (A' (i + 1) (j + 1) - A i j) * β := t1
    have t2' : A i j * (B' i j - B (i + 1) (j + 1)) ≤ α * (B' i j - B (i + 1) (j + 1)) := t2
    have t3' : β * (A' (i + 1) (j + 1) - A (i + 1) (j + 1)) ≤ β * δ := t3
    have t4' : α * (B' i j - B i j) ≤ α * δ := t4
    simp only [h]; constructive_linarith
  have s1 : rsum (fun j => rsum (fun i => A' (i + 1) (j + 1) * B' i j - A i j * B (i + 1) (j + 1)) N) M ≤
      rsum (fun j => rsum (fun i => ((h (i + 1) (j + 1) - h i (j + 1)) + (h i (j + 1) - h i j)) + δ * (α + β)) N) M :=
    CircleOp.E.rsum_le _ _ M fun j hj => CircleOp.E.rsum_le _ _ N fun i hi => cell j hj i hi
  have s2 : rsum (fun j => rsum (fun i => ((h (i + 1) (j + 1) - h i (j + 1)) + (h i (j + 1) - h i j)) + δ * (α + β)) N) M =
      rsum (fun j => h N (j + 1) - h 0 (j + 1)) M + rsum (fun i => h i M - h i 0) N + (N : 𝔽) * M * (δ * (α + β)) := by
    have inner : ∀ j, rsum (fun i => ((h (i + 1) (j + 1) - h i (j + 1)) + (h i (j + 1) - h i j)) + δ * (α + β)) N =
        (h N (j + 1) - h 0 (j + 1)) + rsum (fun i => h i (j + 1) - h i j) N + (N : 𝔽) * (δ * (α + β)) := by
      intro j
      rw [CircleOp.E.rsum_add, CircleOp.E.rsum_add, rsum_telescope (fun i => h i (j + 1)) N, rsum_of_constant]
    rw [rsum_congr M (fun j _ => inner j), CircleOp.E.rsum_add, CircleOp.E.rsum_add, rsum_of_constant]
    have sw := rsum_swap (fun j i => h i (j + 1) - h i j) N M
    rw [sw, rsum_congr N (fun i _ => rsum_telescope (fun j => h i j) M)]
    constructive_linarith
  have hX : rsum (fun j => h N (j + 1) - h 0 (j + 1)) M ≤ rsum (fun _ => 2 * (α * β)) M :=
    CircleOp.E.rsum_le _ _ M fun j hj => potential_gap_le hα hβ (hA0 0 (j + 1) (by constructive_linarith) (by constructive_linarith))
      (hAa N (j + 1) (by constructive_linarith) (by constructive_linarith)) (hB0 N (j + 1) (by constructive_linarith) (by constructive_linarith))
      (OrderedFieldFacts.le_trans (hBB' 0 (j + 1) (by constructive_linarith) (by constructive_linarith)) (hBb 0 (j + 1) (by constructive_linarith) (by constructive_linarith)))
  have hY : rsum (fun i => h i M - h i 0) N ≤ rsum (fun _ => 2 * (α * β)) N :=
    CircleOp.E.rsum_le _ _ N fun i hi => potential_gap_le hα hβ (hA0 i 0 (by constructive_linarith) (by constructive_linarith))
      (hAa i M (by constructive_linarith) (by constructive_linarith)) (hB0 i M (by constructive_linarith) (by constructive_linarith))
      (OrderedFieldFacts.le_trans (hBB' i 0 (by constructive_linarith) (by constructive_linarith)) (hBb i 0 (by constructive_linarith) (by constructive_linarith)))
  rw [rsum_of_constant] at hX hY
  constructive_linarith

end Generic

/-! ## A rising-times-falling surface on a rectangle -/

/-- Heights on the rectangle [a, b] × [c, d]: a number at each point of it (over any ordered type with a subtraction
    and a zero). -/
abbrev SurfaceHeights {α : Type} [Sub α] [Zero α] [LE α] [LT α] (a b c d : α) :=
  (x y : α) → a ≤ x ∧ x ≤ b → c ≤ y ∧ y ≤ d → Bracket α

section SurfaceGeneric
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] maxOfLe

/-- **Rising times falling on a rectangle.** Layman's: a surface that is one surface rising in both directions times
    one falling in both, both never below 0. Formal: heights P(x, y)·Q(x, y) on [a, b] × [c, d], with P ≥ 0 rising and
    Q ≥ 0 falling in the order (x, y) ≤ (x', y') when x ≤ x' and y ≤ y'. The surface form of `RisingFalling`. -/
structure RisingFallingSurface (a b c d : α) where
  le_x : a ≤ b
  le_y : c ≤ d
  rising : SurfaceHeights a b c d
  falling : SurfaceHeights a b c d
  rising_nonneg : ∀ x y hx hy, ofRat (0 : α) ≤ rising x y hx hy
  falling_nonneg : ∀ x y hx hy, ofRat (0 : α) ≤ falling x y hx hy
  rises : ∀ x y x' y' hx hy hx' hy', x ≤ x' → y ≤ y' → rising x y hx hy ≤ rising x' y' hx' hy'
  falls : ∀ x y x' y' hx hy hx' hy', x ≤ x' → y ≤ y' → falling x' y' hx' hy' ≤ falling x y hx hy

namespace RisingFallingSurface

variable {a b c d : α} (S : RisingFallingSurface a b c d)

/-- The surface's height: rising times falling. -/
def height : SurfaceHeights a b c d := fun x y hx hy => mul (S.rising x y hx hy) (S.falling x y hx hy)

/-! ## Cuts at points and in cells -/
/-- A surface's lower cut at a point of the rectangle (0 off it). -/
def loAt2 (F : SurfaceHeights a b c d) (m : Nat) (x y : α) : α :=
  if h : (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) then (F x y h.1 h.2).lo m else 0

/-- A surface's upper cut at a point of the rectangle (0 off it). -/
def hiAt2 (F : SurfaceHeights a b c d) (m : Nat) (x y : α) : α :=
  if h : (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) then (F x y h.1 h.2).hi m else 0

theorem loAt2_of {F : SurfaceHeights a b c d} {m : Nat} {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    loAt2 F m x y = (F x y hx hy).lo m := by unfold loAt2; rw [dite_eq_left ⟨hx, hy⟩]

theorem hiAt2_of {F : SurfaceHeights a b c d} {m : Nat} {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    hiAt2 F m x y = (F x y hx hy).hi m := by unfold hiAt2; rw [dite_eq_left ⟨hx, hy⟩]

theorem gap2_eventually (F : SurfaceHeights a b c d) {δ : α} (hδ : 0 < δ) (x y : α) :
    ∃ m0, ∀ m, m0 ≤ m → hiAt2 F m x y - loAt2 F m x y ≤ δ := by
  by_cases h : (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d)
  · obtain ⟨m0, hm0⟩ := (F x y h.1 h.2).narrows δ hδ
    exact ⟨m0, fun m hm => by rw [hiAt2_of h.1 h.2, loAt2_of h.1 h.2]; exact OrderedFieldFacts.le_trans (gap_anti _ hm) hm0⟩
  · exact ⟨0, fun m _ => by unfold hiAt2 loAt2; rw [dite_eq_right h, dite_eq_right h]; constructive_linarith⟩

/-- The floor of a cell [x₀, x₁] × [y₀, y₁]: the rising part's lower cut at the low corner times the falling part's
    lower cut at the high corner (each kept at least 0). -/
def cellFloor (m : Nat) (x0 x1 y0 y1 : α) : α :=
  max (loAt2 S.rising m x0 y0) 0 * max (loAt2 S.falling m x1 y1) 0

/-- The ceiling of a cell: the rising part's upper cut at the high corner times the falling part's at the low one. -/
def cellCeiling (m : Nat) (x0 x1 y0 y1 : α) : α := hiAt2 S.rising m x1 y1 * hiAt2 S.falling m x0 y0

theorem rising_hi_nonneg {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (p : Nat) :
    0 ≤ hiAt2 S.rising p x y := by rw [hiAt2_of hx hy]; exact S.rising_nonneg x y hx hy p

theorem falling_hi_nonneg {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (p : Nat) :
    0 ≤ hiAt2 S.falling p x y := by rw [hiAt2_of hx hy]; exact S.falling_nonneg x y hx hy p

end RisingFallingSurface

end SurfaceGeneric

namespace RisingFallingSurface
section NumberGeneric
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽] [OrderedFieldFacts.WholeNumbersUnbounded 𝔽]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable {a b c d : 𝔽}

variable (S : RisingFallingSurface a b c d)

/-- The line x = x₀ of the surface, a rising-times-falling curve on [c, d]. -/
def lineAtX (x : 𝔽) (hx : a ≤ x ∧ x ≤ b) : RisingFalling c d where
  le := S.le_y
  rising y hy := S.rising x y hx hy
  falling y hy := S.falling x y hx hy
  rising_nonneg y hy := S.rising_nonneg x y hx hy
  falling_nonneg y hy := S.falling_nonneg x y hx hy
  rises y y' hy hy' h := S.rises x y x y' hx hy hx hy' OrderedFieldFacts.le_refl h
  falls y y' hy hy' h := S.falls x y x y' hx hy hx hy' OrderedFieldFacts.le_refl h

/-- The line y = y₀ of the surface, a rising-times-falling curve on [a, b]. -/
def lineAtY (y : 𝔽) (hy : c ≤ y ∧ y ≤ d) : RisingFalling a b where
  le := S.le_x
  rising x hx := S.rising x y hx hy
  falling x hx := S.falling x y hx hy
  rising_nonneg x hx := S.rising_nonneg x y hx hy
  falling_nonneg x hx := S.falling_nonneg x y hx hy
  rises x x' hx hx' h := S.rises x y x' y hx hy hx' hy h OrderedFieldFacts.le_refl
  falls x x' hx hx' h := S.falls x y x' y hx hy hx' hy h OrderedFieldFacts.le_refl

theorem cell_floor_le {m : Nat} {x0 x1 y0 y1 x y : 𝔽} (hx0 : a ≤ x0) (hx1 : x1 ≤ b) (hy0 : c ≤ y0) (hy1 : y1 ≤ d)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (h0 : x0 ≤ x) (h1 : x ≤ x1) (k0 : y0 ≤ y) (k1 : y ≤ y1) :
    ofRat (S.cellFloor m x0 x1 y0 y1) ≤ S.height x y hx hy := by
  have p0 : a ≤ x0 ∧ x0 ≤ b := ⟨hx0, by constructive_linarith⟩
  have p1 : a ≤ x1 ∧ x1 ≤ b := ⟨by constructive_linarith, hx1⟩
  have q0 : c ≤ y0 ∧ y0 ≤ d := ⟨hy0, by constructive_linarith⟩
  have q1 : c ≤ y1 ∧ y1 ≤ d := ⟨by constructive_linarith, hy1⟩
  unfold cellFloor; rw [loAt2_of p0 q0, loAt2_of p1 q1]
  refine Bracket.le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => OrderedFieldFacts.le_max_right _ _)
    (fun _ => OrderedFieldFacts.le_max_right _ _) ?_ ?_)
  · exact Bracket.le_trans (RisingFalling.ofRat_max_lo_le _ (S.rising_nonneg x0 y0 p0 q0) m)
      (S.rises x0 y0 x y p0 q0 hx hy h0 k0)
  · exact Bracket.le_trans (RisingFalling.ofRat_max_lo_le _ (S.falling_nonneg x1 y1 p1 q1) m)
      (S.falls x y x1 y1 hx hy p1 q1 h1 k1)

theorem le_cell_ceiling {m : Nat} {x0 x1 y0 y1 x y : 𝔽} (hx0 : a ≤ x0) (hx1 : x1 ≤ b) (hy0 : c ≤ y0) (hy1 : y1 ≤ d)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (h0 : x0 ≤ x) (h1 : x ≤ x1) (k0 : y0 ≤ y) (k1 : y ≤ y1) :
    S.height x y hx hy ≤ ofRat (S.cellCeiling m x0 x1 y0 y1) := by
  have p0 : a ≤ x0 ∧ x0 ≤ b := ⟨hx0, by constructive_linarith⟩
  have p1 : a ≤ x1 ∧ x1 ≤ b := ⟨by constructive_linarith, hx1⟩
  have q0 : c ≤ y0 ∧ y0 ≤ d := ⟨hy0, by constructive_linarith⟩
  have q1 : c ≤ y1 ∧ y1 ≤ d := ⟨by constructive_linarith, hy1⟩
  unfold cellCeiling; rw [hiAt2_of p1 q1, hiAt2_of p0 q0]
  exact Bracket.le_trans (bracket_mul_le_mul_of_nonneg (S.rising_nonneg x y hx hy) (S.falling_nonneg x y hx hy)
    (Bracket.le_trans (S.rises x y x1 y1 hx hy p1 q1 h1 k1) (RisingFalling.le_ofRat_hi _ m))
    (Bracket.le_trans (S.falls x0 y0 x y p0 q0 hx hy h0 k0) (RisingFalling.le_ofRat_hi _ m))) (mul_ofRat _ _).1

/-- A grid of cells added row by row: the nested grid sums are one double sum times the cell area. -/
theorem nested_gridSum (H : 𝔽 → 𝔽 → 𝔽 → 𝔽 → 𝔽) (n g : Nat) :
    gridSum a b (fun x0 x1 => gridSum c d (H x0 x1) g) n =
      rsum (fun j => rsum (fun i => H (boxPoint a b n j) (boxPoint a b n (j + 1)) (boxPoint c d g i)
        (boxPoint c d g (i + 1))) (boxCount g)) (boxCount n) * (boxWidth c d g * boxWidth a b n) := by
  show rsum (fun j => gridSum c d (H (boxPoint a b n j) (boxPoint a b n (j + 1))) g * boxWidth a b n) (boxCount n) = _
  rw [← rsum_mul_right]
  apply rsum_congr; intro j _
  show rsum (fun i => H _ _ (boxPoint c d g i) (boxPoint c d g (i + 1)) * boxWidth c d g) (boxCount g) * boxWidth a b n = _
  rw [rsum_mul_right]; constructive_linarith

/-- The rising part's lower cut at a point is below its upper cut at any point up and to the right. -/
theorem rising_lo_le_hi {x y x' y' : 𝔽} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (hx' : a ≤ x' ∧ x' ≤ b)
    (hy' : c ≤ y' ∧ y' ≤ d) (h : x ≤ x') (k : y ≤ y') (p q : Nat) :
    loAt2 S.rising p x y ≤ hiAt2 S.rising q x' y' := by
  rw [loAt2_of hx hy, hiAt2_of hx' hy']; exact lo_le_hi_of_le (S.rises x y x' y' hx hy hx' hy' h k) p q

/-- The falling part's lower cut at a point is below its upper cut at any point down and to the left. -/
theorem falling_lo_le_hi {x y x' y' : 𝔽} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (hx' : a ≤ x' ∧ x' ≤ b)
    (hy' : c ≤ y' ∧ y' ≤ d) (h : x ≤ x') (k : y ≤ y') (p q : Nat) :
    loAt2 S.falling p x' y' ≤ hiAt2 S.falling q x y := by
  rw [loAt2_of hx' hy', hiAt2_of hx hy]; exact lo_le_hi_of_le (S.falls x y x' y' hx hy hx' hy' h k) p q

/-- **The cell gaps add up small.** On grids with n and g halvings, at a precision where every grid point's cuts are
    within δ ≤ 1, the ceiling-minus-floor cell sum is at most 2αβ(N + M) + NMδ(α + β). -/
theorem cell_sums_gap (p n g : Nat) {δ : 𝔽} (hδ1 : δ ≤ 1)
    (hw : ∀ i j, i ≤ boxCount g → j ≤ boxCount n →
      hiAt2 S.rising p (boxPoint a b n j) (boxPoint c d g i) - loAt2 S.rising p (boxPoint a b n j) (boxPoint c d g i) ≤ δ ∧
      hiAt2 S.falling p (boxPoint a b n j) (boxPoint c d g i) - loAt2 S.falling p (boxPoint a b n j) (boxPoint c d g i) ≤ δ) :
    rsum (fun j => rsum (fun i =>
        S.cellCeiling p (boxPoint a b n j) (boxPoint a b n (j + 1)) (boxPoint c d g i) (boxPoint c d g (i + 1)) -
        S.cellFloor p (boxPoint a b n j) (boxPoint a b n (j + 1)) (boxPoint c d g i) (boxPoint c d g (i + 1)))
        (boxCount g)) (boxCount n) ≤
      2 * (hiAt2 S.rising 0 b d * (hiAt2 S.falling 0 a c + 1)) * ((boxCount g : 𝔽) + boxCount n) +
        (boxCount g : 𝔽) * boxCount n * (δ * (hiAt2 S.rising 0 b d + (hiAt2 S.falling 0 a c + 1))) := by
  have hb : a ≤ b ∧ b ≤ b := ⟨S.le_x, OrderedFieldFacts.le_refl⟩
  have ha : a ≤ a ∧ a ≤ b := ⟨OrderedFieldFacts.le_refl, S.le_x⟩
  have hd : c ≤ d ∧ d ≤ d := ⟨S.le_y, OrderedFieldFacts.le_refl⟩
  have hc : c ≤ c ∧ c ≤ d := ⟨OrderedFieldFacts.le_refl, S.le_y⟩
  have hα := S.rising_hi_nonneg hb hd 0
  have hβ : 0 ≤ hiAt2 S.falling 0 a c + 1 := by have := S.falling_hi_nonneg ha hc 0; constructive_linarith
  let xp := fun j => boxPoint a b n j
  let yp := fun i => boxPoint c d g i
  have xin : ∀ j, j ≤ boxCount n → a ≤ xp j ∧ xp j ≤ b := fun j hj => boxPoint_in S.le_x n hj
  have yin : ∀ i, i ≤ boxCount g → c ≤ yp i ∧ yp i ≤ d := fun i hi => boxPoint_in S.le_y g hi
  let N := boxCount g
  let M := boxCount n
  let A : Nat → Nat → 𝔽 := fun i j => max (loAt2 S.rising p (xp j) (yp i)) 0
  let A' : Nat → Nat → 𝔽 := fun i j => hiAt2 S.rising p (xp j) (yp i)
  let B : Nat → Nat → 𝔽 := fun i j => max (loAt2 S.falling p (xp j) (yp i)) 0
  let B' : Nat → Nat → 𝔽 := fun i j => hiAt2 S.falling p (xp j) (yp i)
  have xm : ∀ j, j < M → xp j ≤ xp (j + 1) := fun j _ => boxPoint_mono S.le_x n (Nat.le_succ j)
  have ym : ∀ i, i < N → yp i ≤ yp (i + 1) := fun i _ => boxPoint_mono S.le_y g (Nat.le_succ i)
  exact grid_telescope A A' B B' N M hα hβ (δ := δ)
    (fun i j _ _ => by simp only [A]; exact OrderedFieldFacts.le_max_right _ _)
    (fun i j hi hj => by
      have := S.rising_lo_le_hi (xin j hj) (yin i hi) hb hd (xin j hj).2 (yin i hi).2 p 0
      simp only [A]; exact OrderedFieldFacts.max_le this hα)
    (fun i j hi hj => by
      have := (hw i j hi hj).1; have := OrderedFieldFacts.le_max_left (loAt2 S.rising p (xp j) (yp i)) 0
      simp only [A, A']; constructive_linarith)
    (fun i j hi hj => by
      have := S.rising_lo_le_hi (xin j (by constructive_linarith)) (yin i (by constructive_linarith)) (xin (j + 1) (by constructive_linarith)) (yin (i + 1) (by constructive_linarith))
        (xm j hj) (ym i hi) p p
      have h2 := S.rising_hi_nonneg (xin (j + 1) (by constructive_linarith)) (yin (i + 1) (by constructive_linarith)) p
      simp only [A, A']; exact OrderedFieldFacts.max_le this h2)
    (fun i j _ _ => by simp only [B]; exact OrderedFieldFacts.le_max_right _ _)
    (fun i j hi hj => by
      have e1 := (hw i j hi hj).2
      have e2 := S.falling_lo_le_hi ha hc (xin j hj) (yin i hi) (xin j hj).1 (yin i hi).1 p 0
      show hiAt2 S.falling p (xp j) (yp i) ≤ hiAt2 S.falling 0 a c + 1
      have e3 : hiAt2 S.falling p (xp j) (yp i) - loAt2 S.falling p (xp j) (yp i) ≤ δ := e1
      constructive_linarith)
    (fun i j hi hj => by
      have := S.falling_lo_le_hi (xin j hj) (yin i hi) (xin j hj) (yin i hi) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl p p
      have h2 := S.falling_hi_nonneg (xin j hj) (yin i hi) p
      simp only [B, B']; exact OrderedFieldFacts.max_le this h2)
    (fun i j hi hj => by
      have := (hw i j hi hj).2; have := OrderedFieldFacts.le_max_left (loAt2 S.falling p (xp j) (yp i)) 0
      simp only [B, B']; constructive_linarith)
    (fun i j hi hj => by
      have := S.falling_lo_le_hi (xin j (by constructive_linarith)) (yin i (by constructive_linarith)) (xin (j + 1) (by constructive_linarith)) (yin (i + 1) (by constructive_linarith))
        (xm j hj) (ym i hi) p p
      have h2 := S.falling_hi_nonneg (xin j (by constructive_linarith)) (yin i (by constructive_linarith)) p
      simp only [B, B']; exact OrderedFieldFacts.max_le this h2)

/-- **The cell sums close in.** On fine enough grids in both directions, at a fine enough precision, the ceiling sum
    over the cells is within ε of the floor sum. -/
theorem cells_close (ε : 𝔽) (hε : 0 < ε) : ∃ G, ∀ n g, G ≤ n → G ≤ g → ∃ p,
    gridSum a b (fun x0 x1 => gridSum c d (S.cellCeiling p x0 x1) g) n -
      gridSum a b (fun x0 x1 => gridSum c d (S.cellFloor p x0 x1) g) n ≤ ε := by
  have hb : a ≤ b ∧ b ≤ b := ⟨S.le_x, OrderedFieldFacts.le_refl⟩
  have ha : a ≤ a ∧ a ≤ b := ⟨OrderedFieldFacts.le_refl, S.le_x⟩
  have hd : c ≤ d ∧ d ≤ d := ⟨S.le_y, OrderedFieldFacts.le_refl⟩
  have hc : c ≤ c ∧ c ≤ d := ⟨OrderedFieldFacts.le_refl, S.le_y⟩
  let α := (S.rising b d hb hd).hi 0
  have hαe : α = (S.rising b d hb hd).hi 0 := rfl
  let β := (S.falling a c ha hc).hi 0 + 1
  have hβe : β = (S.falling a c ha hc).hi 0 + 1 := rfl
  have hα : 0 ≤ α := S.rising_nonneg b d hb hd 0
  have hβ : 0 ≤ β := by have : (0 : 𝔽) ≤ (S.falling a c ha hc).hi 0 := S.falling_nonneg a c ha hc 0
                        constructive_linarith
  have hW : 0 ≤ (b - a) * (d - c) := by
    have := yield_product_monotone_in_one_input .weak .second (show 0 ≤ d - c by have := S.le_y; constructive_linarith)
      (show 0 ≤ b - a by have := S.le_x; constructive_linarith)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : (b - a) * 0 ≤ (b - a) * (d - c) := this
    constructive_linarith
  let K := (b - a) * (d - c) * (α + β)
  have hKe : K = (b - a) * (d - c) * (α + β) := rfl
  have hK : 0 ≤ K := by
    have := yield_product_monotone_in_one_input .weak .second (show 0 ≤ α + β by constructive_linarith) hW
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : (b - a) * (d - c) * 0 ≤ (b - a) * (d - c) * (α + β) := this
    constructive_linarith
  let D := 2 * K + 2 + 2 * ε
  have hDe : D = 2 * K + 2 + 2 * ε := rfl
  have hD : 0 < D := by constructive_linarith
  let δ := ε * D⁻¹
  have hδe : δ = ε * D⁻¹ := rfl
  have hDi := OrderedFieldFacts.inv_pos_of_pos hD
  have hδ : 0 < δ := OrderedFieldFacts.mul_pos hε hDi
  have hδ1 : δ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first (show ε ≤ D by constructive_linarith) (OrderedFieldFacts.le_of_lt hDi)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : ε * D⁻¹ ≤ D * D⁻¹ := this
    have := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hD); show ε * D⁻¹ ≤ 1; constructive_linarith
  have hδK : δ * K ≤ ε / 2 := by
    have := yield_product_monotone_in_one_input .weak .second (show (0 : 𝔽) ≤ 2 + 2 * ε by constructive_linarith) (OrderedFieldFacts.le_of_lt hδ)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : δ * 0 ≤ δ * (2 + 2 * ε) := this
    have hDD := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hD)
    have e : δ * D = 2 * (δ * K) + δ * (2 + 2 * ε) := by
      show ε * D⁻¹ * (2 * K + 2 + 2 * ε) = 2 * (ε * D⁻¹ * K) + ε * D⁻¹ * (2 + 2 * ε); constructive_ring
    have e2 : δ * D = ε := by
      show ε * D⁻¹ * D = ε
      rw [show ε * D⁻¹ * D = ε * (D * D⁻¹) by constructive_ring, hDD, OrderedFieldFacts.mul_one]
    constructive_linarith
  have hαβ : 0 ≤ 2 * (α * β) := by
    have := yield_product_monotone_in_one_input .weak .second hβ hα
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : α * 0 ≤ α * β := this
    constructive_linarith
  -- the grid widths
  let gx : Nat → 𝔽 := fun j => 2 * (α * β) * (d - c) * boxWidth a b j
  let gy : Nat → 𝔽 := fun j => 2 * (α * β) * (b - a) * boxWidth c d j
  have hgx : ∀ j, gx (j + 1) * 2 ≤ gx j := by intro j; simp only [gx, boxWidth]; constructive_linarith
  have hgy : ∀ j, gy (j + 1) * 2 ≤ gy j := by intro j; simp only [gy, boxWidth]; constructive_linarith
  have hgx0 : ∀ j, 0 ≤ gx j := fun j => by
    have := yield_product_monotone_in_one_input .weak .second (boxWidth_nonneg S.le_x j)
      (show 0 ≤ 2 * (α * β) * (d - c) by
        have := yield_product_monotone_in_one_input .weak .second (show 0 ≤ d - c by have := S.le_y; constructive_linarith) hαβ
        simp only [ProductInput.withFactor, Strictness.bound] at this
        have : 2 * (α * β) * 0 ≤ 2 * (α * β) * (d - c) := this
        constructive_linarith)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : 2 * (α * β) * (d - c) * 0 ≤ 2 * (α * β) * (d - c) * boxWidth a b j := this
    simp only [gx]; constructive_linarith
  have hgy0 : ∀ j, 0 ≤ gy j := fun j => by
    have := yield_product_monotone_in_one_input .weak .second (boxWidth_nonneg S.le_y j)
      (show 0 ≤ 2 * (α * β) * (b - a) by
        have := yield_product_monotone_in_one_input .weak .second (show 0 ≤ b - a by have := S.le_x; constructive_linarith) hαβ
        simp only [ProductInput.withFactor, Strictness.bound] at this
        have : 2 * (α * β) * 0 ≤ 2 * (α * β) * (b - a) := this
        constructive_linarith)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : 2 * (α * β) * (b - a) * 0 ≤ 2 * (α * β) * (b - a) * boxWidth c d j := this
    simp only [gy]; constructive_linarith
  obtain ⟨N1, hN1⟩ := halving_to_zero gx hgx (ε / 4) (by constructive_linarith)
  obtain ⟨N2, hN2⟩ := halving_to_zero gy hgy (ε / 4) (by constructive_linarith)
  refine ⟨max N1 N2, fun n g hn hg => ?_⟩
  have wx := halving_antitone hgx hgx0 (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have wy := halving_antitone hgy hgy0 (Nat.le_trans (Nat.le_max_right N1 N2) hg)
  -- the precision, at the finitely many grid points
  let xp := fun j => boxPoint a b n j
  let yp := fun i => boxPoint c d g i
  have xin : ∀ j, j ≤ boxCount n → a ≤ xp j ∧ xp j ≤ b := fun j hj => boxPoint_in S.le_x n hj
  have yin : ∀ i, i ≤ boxCount g → c ≤ yp i ∧ yp i ≤ d := fun i hi => boxPoint_in S.le_y g hi
  let W : Nat → Nat → Nat → Prop := fun j i m =>
    hiAt2 S.rising m (xp j) (yp i) - loAt2 S.rising m (xp j) (yp i) ≤ δ ∧
      hiAt2 S.falling m (xp j) (yp i) - loAt2 S.falling m (xp j) (yp i) ≤ δ
  have hrow : ∀ j, ∃ m0, ∀ m, m0 ≤ m → ∀ i, i ≤ boxCount g → W j i m := fun j =>
    eventually_all_of (W j) (fun i => by
      obtain ⟨m1, h1⟩ := gap2_eventually S.rising hδ (xp j) (yp i)
      obtain ⟨m2, h2⟩ := gap2_eventually S.falling hδ (xp j) (yp i)
      exact ⟨max m1 m2, fun m hm => ⟨h1 m (Nat.le_trans (Nat.le_max_left m1 m2) hm), h2 m (Nat.le_trans (Nat.le_max_right m1 m2) hm)⟩⟩) (boxCount g)
  obtain ⟨p, hp⟩ := eventually_all_of (fun j m => ∀ i, i ≤ boxCount g → W j i m) hrow (boxCount n)
  refine ⟨p, ?_⟩
  have hw : ∀ i j, i ≤ boxCount g → j ≤ boxCount n → W j i p := fun i j hi hj => hp p (Nat.le_refl _) j hj i hi
  rw [nested_gridSum, nested_gridSum]
  have hww : 0 ≤ boxWidth c d g * boxWidth a b n := by
    have := yield_product_monotone_in_one_input .weak .second (boxWidth_nonneg S.le_x n) (boxWidth_nonneg S.le_y g)
    simp only [ProductInput.withFactor, Strictness.bound] at this
    have : boxWidth c d g * 0 ≤ boxWidth c d g * boxWidth a b n := this
    constructive_linarith
  have tele := S.cell_sums_gap p n g hδ1 hw
  rw [rsum_congr _ (fun j _ => rsum_sub _ _ _), rsum_sub] at tele
  have t := yield_product_monotone_in_one_input .weak .first tele hww
  simp only [ProductInput.withFactor, Strictness.bound] at t
  rw [hiAt2_of hb hd, hiAt2_of ha hc] at t
  have cy := boxWidth_mul_count c d g
  have cx := boxWidth_mul_count a b n
  have key : (2 * (α * β) * ((boxCount g : 𝔽) + boxCount n) + (boxCount g : 𝔽) * boxCount n * (δ * (α + β))) *
      (boxWidth c d g * boxWidth a b n) = gx n + gy g + δ * K := by
    simp only [gx, gy, K]
    have u : (boxCount g : 𝔽) * boxWidth c d g = d - c := by rw [OrderedFieldFacts.mul_comm]; exact cy
    have v : (boxCount n : 𝔽) * boxWidth a b n = b - a := by rw [OrderedFieldFacts.mul_comm]; exact cx
    have k1 : 2 * (α * β) * boxWidth a b n * ((boxCount g : 𝔽) * boxWidth c d g) =
        2 * (α * β) * boxWidth a b n * (d - c) := by rw [u]
    have k2 : 2 * (α * β) * boxWidth c d g * ((boxCount n : 𝔽) * boxWidth a b n) =
        2 * (α * β) * boxWidth c d g * (b - a) := by rw [v]
    have k3 : δ * (α + β) * (((boxCount g : 𝔽) * boxWidth c d g) * ((boxCount n : 𝔽) * boxWidth a b n)) =
        δ * (α + β) * ((d - c) * (b - a)) := by rw [u, v]
    constructive_linarith
  have t2 : (2 * (α * β) * ((boxCount g : 𝔽) + boxCount n) + (boxCount g : 𝔽) * boxCount n * (δ * (α + β))) *
      (boxWidth c d g * boxWidth a b n) ≤ ε := by rw [key]; constructive_linarith
  have t3 := OrderedFieldFacts.le_trans t t2
  constructive_linarith

/-! ## Rows and columns -/

/-- A sum over cells in a column strip [x₀, x₁] is a floor for the row areas there. -/
theorem row_floor (p ns : Nat) {x0 x1 : 𝔽} (h0 : a ≤ x0) (_h01 : x0 ≤ x1) (h1 : x1 ≤ b) :
    IsFloorOn (fun x hx => (S.lineAtX x hx).toBoxHeights.area) x0 x1 (gridSum c d (S.cellFloor p x0 x1) ns) :=
  fun t ht ht0 ht1 => grid_floor_le_area_of (S.lineAtX t ht).toBoxHeights (S.cellFloor p x0 x1)
    (fun _ _ k0 _ k1 _ hy hy0 hy1 => S.cell_floor_le h0 h1 k0 k1 ht hy ht0 ht1 hy0 hy1) ns

theorem row_ceiling (p ns : Nat) {x0 x1 : 𝔽} (h0 : a ≤ x0) (_h01 : x0 ≤ x1) (h1 : x1 ≤ b) :
    IsCeilingOn (fun x hx => (S.lineAtX x hx).toBoxHeights.area) x0 x1 (gridSum c d (S.cellCeiling p x0 x1) ns) :=
  fun t ht ht0 ht1 => area_le_grid_ceiling_of (S.lineAtX t ht).toBoxHeights (S.cellCeiling p x0 x1)
    (fun _ _ k0 _ k1 _ hy hy0 hy1 => S.le_cell_ceiling h0 h1 k0 k1 ht hy ht0 ht1 hy0 hy1) ns

/-- A sum over cells in a row strip [y₀, y₁] is a floor for the column areas there. -/
theorem col_floor (p nx : Nat) {y0 y1 : 𝔽} (k0 : c ≤ y0) (_k01 : y0 ≤ y1) (k1 : y1 ≤ d) :
    IsFloorOn (fun y hy => (S.lineAtY y hy).toBoxHeights.area) y0 y1
      (gridSum a b (fun x0 x1 => S.cellFloor p x0 x1 y0 y1) nx) :=
  fun t ht ht0 ht1 => grid_floor_le_area_of (S.lineAtY t ht).toBoxHeights (fun x0 x1 => S.cellFloor p x0 x1 y0 y1)
    (fun _ _ h0 _ h1 _ hx hx0 hx1 => S.cell_floor_le h0 h1 k0 k1 hx ht hx0 hx1 ht0 ht1) nx

theorem col_ceiling (p nx : Nat) {y0 y1 : 𝔽} (k0 : c ≤ y0) (_k01 : y0 ≤ y1) (k1 : y1 ≤ d) :
    IsCeilingOn (fun y hy => (S.lineAtY y hy).toBoxHeights.area) y0 y1
      (gridSum a b (fun x0 x1 => S.cellCeiling p x0 x1 y0 y1) nx) :=
  fun t ht ht0 ht1 => area_le_grid_ceiling_of (S.lineAtY t ht).toBoxHeights (fun x0 x1 => S.cellCeiling p x0 x1 y0 y1)
    (fun _ _ h0 _ h1 _ hx hx0 hx1 => S.le_cell_ceiling h0 h1 k0 k1 hx ht hx0 hx1 ht0 ht1) nx

/-- The row areas: at each x, the area under the line x = const, as heights on [a, b]. One index carries both the
    inner grid and the precision, through the diagonal pairing. -/
def rowAreas : BoxHeights a b where
  le := S.le_x
  height x hx := (S.lineAtX x hx).toBoxHeights.area
  floor m x0 x1 := gridSum c d (S.cellFloor (diagonalPair m).2 x0 x1) (diagonalPair m).1
  ceiling m x0 x1 := gridSum c d (S.cellCeiling (diagonalPair m).2 x0 x1) (diagonalPair m).1
  floor_ok m _ _ h0 h01 h1 := S.row_floor _ _ h0 h01 h1
  ceiling_ok m _ _ h0 h01 h1 := S.row_ceiling _ _ h0 h01 h1
  closes ε hε := by
    obtain ⟨G, hG⟩ := S.cells_close ε hε
    refine ⟨G, fun n hn => ?_⟩
    obtain ⟨p, hp⟩ := hG n G hn (Nat.le_refl _)
    obtain ⟨m, hm⟩ := diagonalPair_onto G p
    exact ⟨m, by simp only [hm]; exact hp⟩

/-- The column areas: at each y, the area under the line y = const, as heights on [c, d]. -/
def colAreas : BoxHeights c d where
  le := S.le_y
  height y hy := (S.lineAtY y hy).toBoxHeights.area
  floor m y0 y1 := gridSum a b (fun x0 x1 => S.cellFloor (diagonalPair m).2 x0 x1 y0 y1) (diagonalPair m).1
  ceiling m y0 y1 := gridSum a b (fun x0 x1 => S.cellCeiling (diagonalPair m).2 x0 x1 y0 y1) (diagonalPair m).1
  floor_ok m _ _ k0 k01 k1 := S.col_floor _ _ k0 k01 k1
  ceiling_ok m _ _ k0 k01 k1 := S.col_ceiling _ _ k0 k01 k1
  closes ε hε := by
    obtain ⟨G, hG⟩ := S.cells_close ε hε
    refine ⟨G, fun n hn => ?_⟩
    obtain ⟨p, hp⟩ := hG G n (Nat.le_refl _) hn
    rw [gridSum_swap a b c d (S.cellCeiling p) G n, gridSum_swap a b c d (S.cellFloor p) G n] at hp
    obtain ⟨m, hm⟩ := diagonalPair_onto G p
    exact ⟨m, by simp only [hm]; exact hp⟩

/-- **Rows and columns give the same area** for a rising-times-falling surface on a rectangle: adding up the areas
    under the lines x = const equals adding up the areas under the lines y = const. A setting of
    `yield_equal_iterated_areas_by_swapping_order`, with the cells' floors and ceilings read off the corners. -/
theorem row_areas_equiv_column_areas : S.rowAreas.area ≈ S.colAreas.area :=
  yield_equal_iterated_areas_by_swapping_order S.rowAreas S.colAreas S.cellFloor S.cellCeiling
    (fun ns m _ _ h0 h01 h1 => ⟨S.row_floor m ns h0 h01 h1, S.row_ceiling m ns h0 h01 h1⟩)
    (fun nx m _ _ k0 k01 k1 => ⟨S.col_floor m nx k0 k01 k1, S.col_ceiling m nx k0 k01 k1⟩)
    (fun ε hε => by
      obtain ⟨G, hG⟩ := S.cells_close ε hε
      obtain ⟨p, hp⟩ := hG G G (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨G, G, p, hp⟩)

end NumberGeneric
end RisingFallingSurface

end Moves.Limits.SwapRisingFalling
