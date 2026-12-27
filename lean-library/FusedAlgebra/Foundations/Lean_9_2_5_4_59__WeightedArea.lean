/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_59__WeightedArea: the area under a falling weight times a steady curve (tree 9.2.5.4.59)
  ==============================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_59__weighted-area/README.md.

  The box areas of page 9.2.5.4.26 take a height that is a rising curve times a falling one. A wave is neither. But a curve g
  that never falls faster than some speed L becomes rising once the ramp L·t + M is added, so
  F·g = F·(g + L·t + M) − F·(L·t + M), two shapes that box areas already read. The samples of F·g on finer and finer grids settle
  to that area, with an error below any ε. Section 1 has the small tools: a number within a fraction of zero on both sides.

  Known: the Riemann integral of a monotone function times a Lipschitz one. Mathlib: `intervalIntegral`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_57__ExpOfComplex
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas

namespace Moves.Limits.WeightedArea

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.Integral
open Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex
open CircleOp CircleOp.E Lean.Grind

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-! ## 1. Numbers and fractions that bound them -/

/-- If x + ε is not negative for every fraction ε > 0, neither is x. -/
theorem nonneg_of_nonneg_add_ofQ (x : BracketConstructiveReal α) (every : ∀ ε : α, 0 < ε → (NonnegPart.ofConstructiveReals (α := α)).nonneg (x + BracketConstructiveReal.ofQ ε)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg x := by
  induction x using BracketConstructiveReal.ind with
  | h X =>
    have b : ofRat (0 : α) ≤ X := ToInfinity.le_of_le_add_small fun ε positive => (NonnegPart.le_iff_nonneg _ _).2 (by
      have := every ε positive
      exact (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (show BracketConstructiveReal.mk X + BracketConstructiveReal.ofQ ε = BracketConstructiveReal.mk (add X (ofRat ε)) - 0 by
        rw [← BracketConstructiveReal.mk_add]; show _ = BracketConstructiveReal.mk X + BracketConstructiveReal.ofQ ε - 0; constructive_ring)).mp this)
    exact ⟨X, rfl, b⟩

/-- If y ≥ 0 and x² ≤ y², then x ≤ y. -/
theorem nonneg_sub_of_sq (x y : BracketConstructiveReal α) (nonnegative : (NonnegPart.ofConstructiveReals (α := α)).nonneg y)
    (squares : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y * y - x * x)) : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y - x) := by
  induction x using BracketConstructiveReal.ind with | h X => induction y using BracketConstructiveReal.ind with | h Y =>
  have hY : ofRat (0 : α) ≤ Y := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (show BracketConstructiveReal.mk Y = BracketConstructiveReal.mk Y - 0 by constructive_ring)).mp nonnegative)
  have hS : mul X X ≤ mul Y Y := (NonnegPart.le_iff_nonneg _ _).2 squares
  refine (NonnegPart.le_iff_nonneg X Y).1 fun n => ?_
  apply OrderedFieldFacts.le_of_lt_imp_false
  intro apart
  -- X.lo n > Y.hi n ≥ 0
  have y0 : 0 ≤ Y.hi n := hY n
  have low : ofRat (X.lo n * X.lo n) ≤ mul X X := Bracket.le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg
    (fun _ => by show (0 : α) ≤ X.lo n; constructive_linarith) (fun _ => by show (0 : α) ≤ X.lo n; constructive_linarith)
    (fun m => X.lo_le_hi_any n m) (fun m => X.lo_le_hi_any n m))
  have high : mul Y Y ≤ ofRat (Y.hi n * Y.hi n) := Bracket.le_trans (bracket_mul_le_mul_of_nonneg hY hY
    (RisingFalling.le_ofRat_hi Y n) (RisingFalling.le_ofRat_hi Y n)) (mul_ofRat _ _).1
  have both : X.lo n * X.lo n ≤ Y.hi n * Y.hi n := Bracket.le_trans low (Bracket.le_trans hS high) 0
  have e : X.lo n * X.lo n - Y.hi n * Y.hi n = (X.lo n - Y.hi n) * (X.lo n + Y.hi n) := by constructive_ring
  have p : 0 < (X.lo n - Y.hi n) * (X.lo n + Y.hi n) := OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)
  constructive_linarith

/-- **x is within the fraction q of zero**, on both sides. Standard term: |x| ≤ q. -/
abbrev SizeAtMostFraction (x : BracketConstructiveReal α) (q : α) : Prop := (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost x (BracketConstructiveReal.ofQ q)

/-- Every constructive real is within some fraction of zero. -/
theorem exists_sizeAtMostFraction (x : BracketConstructiveReal α) : ∃ q : α, 0 ≤ q ∧ SizeAtMostFraction x q := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  induction x using BracketConstructiveReal.ind with
  | h X =>
    have up := (NonnegPart.le_iff_nonneg _ _).1 (RisingFalling.le_ofRat_hi X 0)
    have down := (NonnegPart.le_iff_nonneg (ofRat (X.lo 0)) X).1 (fun n => X.lo_le_hi_any 0 n)
    have l1 := OrderedFieldFacts.le_max_left (X.hi 0) 0
    have l0 := OrderedFieldFacts.le_max_right (X.hi 0) 0
    have m1 := OrderedFieldFacts.le_max_left (-X.lo 0) 0
    have m0 := OrderedFieldFacts.le_max_right (-X.lo 0) 0
    refine ⟨max (X.hi 0) 0 + max (-X.lo 0) 0, by constructive_linarith, ?_, ?_⟩
    · have r := ofQ_nonneg (show 0 ≤ max (X.hi 0) 0 + max (-X.lo 0) 0 - X.hi 0 by constructive_linarith)
      rw [BracketConstructiveReal.ofQ_sub] at r
      exact (congrArg P.nonneg (by show _ - BracketConstructiveReal.ofQ (X.hi 0) + (BracketConstructiveReal.ofQ (X.hi 0) - _) = _; constructive_ring)).mp (P.add r up)
    · have r := ofQ_nonneg (show 0 ≤ max (X.hi 0) 0 + max (-X.lo 0) 0 + X.lo 0 by constructive_linarith)
      rw [BracketConstructiveReal.ofQ_add _ (X.lo 0)] at r
      exact (congrArg P.nonneg (by show _ + BracketConstructiveReal.ofQ (X.lo 0) + (_ - BracketConstructiveReal.ofQ (X.lo 0)) = _; constructive_ring)).mp (P.add r down)

/-- Bounds add. -/
theorem sizeAtMostFraction_add {x y : BracketConstructiveReal α} {p q : α} (first : SizeAtMostFraction x p) (second : SizeAtMostFraction y q) : SizeAtMostFraction (x + y) (p + q) :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_congr rfl (BracketConstructiveReal.ofQ_add _ _).symm ((NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_add first second)

/-- Bounds multiply. -/
theorem sizeAtMostFraction_mul {x y : BracketConstructiveReal α} {p q : α} (first : SizeAtMostFraction x p) (second : SizeAtMostFraction y q) : SizeAtMostFraction (x * y) (p * q) :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_congr rfl (BracketConstructiveReal.ofQ_mul _ _).symm ((NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_mul NonnegPart.half_add_half first second)

/-- A bound can be widened. -/
theorem sizeAtMostFraction_mono {x : BracketConstructiveReal α} {p q : α} (bound : SizeAtMostFraction x p) (wider : p ≤ q) : SizeAtMostFraction x q :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_mono bound ((congrArg _ (BracketConstructiveReal.ofQ_sub _ _)).mp (ofQ_nonneg (show 0 ≤ q - p by constructive_linarith)))

/-- Equal numbers have the same bounds. -/
theorem sizeAtMostFraction_congr {x y : BracketConstructiveReal α} {p : α} (same : x = y) (bound : SizeAtMostFraction x p) : SizeAtMostFraction y p := same ▸ bound

/-! ## 2. Samples settle to a box area -/

/-- **The sampled sum on grid n**: the heights at the left ends of the boxes, times the box width.
    Standard terms: a left Riemann sum; the rectangle rule (numerical analysis). -/
def sampleSum {a b : α} (H : α → BracketConstructiveReal α) (n : Nat) : BracketConstructiveReal α :=
  rsum (fun i => H (boxPoint a b n i) * BracketConstructiveReal.ofQ (boxWidth a b n)) (boxCount n)

/-- **Samples settle to the area**: from some grid on, the sampled sum is within ε of the box area.
    Shape: each sample lies between the floor and the ceiling of its box, and floors and ceilings close in. -/
theorem sample_sums_settle_to_the_area {a b : α} (B : BoxHeights a b) (H : α → BracketConstructiveReal α)
    (same : ∀ t ht, H t = BracketConstructiveReal.mk (B.height t ht)) (ε : α) (positive : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost
      (sampleSum (a := a) (b := b) H n - BracketConstructiveReal.mk B.area) (BracketConstructiveReal.ofQ ε) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  obtain ⟨N, settled⟩ := B.closes ε positive
  refine ⟨N, fun n late => ?_⟩
  obtain ⟨m, gap⟩ := settled n late
  have width := ofQ_nonneg (boxWidth_nonneg B.le n)
  have inside : ∀ i, i < boxCount n → (a ≤ boxPoint a b n i ∧ boxPoint a b n i ≤ b) := fun i below => boxPoint_in B.le n (Nat.le_of_lt below)
  have rises : ∀ i, boxPoint a b n i ≤ boxPoint a b n (i + 1) := fun i => boxPoint_mono B.le n (Nat.le_succ i)
  have total : ∀ h : α → α → α, BracketConstructiveReal.ofQ (gridSum a b h n)
      = rsum (fun i => BracketConstructiveReal.ofQ (h (boxPoint a b n i) (boxPoint a b n (i + 1))) * BracketConstructiveReal.ofQ (boxWidth a b n)) (boxCount n) := fun h => by
    unfold gridSum; rw [← NonnegPart.ofQ_rsum]; exact rsum_congr _ fun i _ => BracketConstructiveReal.ofQ_mul _ _
  have above : P.nonneg (sampleSum (a := a) (b := b) H n - BracketConstructiveReal.ofQ (gridSum a b (B.floor m) n)) := by
    rw [total]; exact P.rsum_le _ _ _ fun i below => by
      have f := B.floor_ok m _ _ (inside i below).1 (rises i) (boxPoint_in B.le n below).2 _ (inside i below) OrderedFieldFacts.le_refl (rises i)
      rw [same _ (inside i below)]
      exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul ((NonnegPart.le_iff_nonneg _ _).1 f) width)
  have under : P.nonneg (BracketConstructiveReal.ofQ (gridSum a b (B.ceiling m) n) - sampleSum (a := a) (b := b) H n) := by
    rw [total]; exact P.rsum_le _ _ _ fun i below => by
      have f := B.ceiling_ok m _ _ (inside i below).1 (rises i) (boxPoint_in B.le n below).2 _ (inside i below) OrderedFieldFacts.le_refl (rises i)
      rw [same _ (inside i below)]
      exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul ((NonnegPart.le_iff_nonneg _ _).1 f) width)
  have area_above := (NonnegPart.le_iff_nonneg _ _).1 (B.floor_sum_le_area (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 => B.floor_ok m x y h1 h2 h3)) (gridPieces_end' a b _ n))
  have area_under := (NonnegPart.le_iff_nonneg _ _).1 (B.area_le_ceiling_sum (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 => B.ceiling_ok m x y h1 h2 h3)) (gridPieces_end' a b _ n))
  rw [← gridSum_eq_pieceSum] at area_above area_under
  have gap' := ofQ_nonneg (show 0 ≤ ε - (gridSum a b (B.ceiling m) n - gridSum a b (B.floor m) n) by constructive_linarith)
  rw [BracketConstructiveReal.ofQ_sub, BracketConstructiveReal.ofQ_sub] at gap'
  exact ⟨(congrArg P.nonneg (by show _ + (_ + (BracketConstructiveReal.mk B.area - BracketConstructiveReal.ofQ _)) = _; constructive_ring)).mp (P.add gap' (P.add under area_above)),
    (congrArg P.nonneg (by show _ + (_ + (BracketConstructiveReal.ofQ _ - BracketConstructiveReal.mk B.area)) = _; constructive_ring)).mp (P.add gap' (P.add above area_under))⟩

/-! ## 3. A falling weight times a steady curve -/

/-- **A falling weight** on [0, 1]: a height at every fraction, never negative and never rising. -/
structure FallingWeight (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α] where
  height : Heights (0 : α) 1
  nonneg : ∀ t ht, ofRat (0 : α) ≤ height t ht
  falls : ∀ x y hx hy, x ≤ y → height y hy ≤ height x hx

/-- **A curve of bounded fall** on [0, 1]: it never falls faster than `speed`.
    Standard term: a one-sided Lipschitz function. -/
structure CurveOfBoundedFall (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α] where
  value : α → Bracket α
  speed : α
  speed_nonneg : 0 ≤ speed
  falls_at_most : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → value x ≤ add (value y) (ofRat (speed * (y - x)))

/-- How far below 0 such a curve can get: its start, by its first cut, less one unit at full speed. -/
def CurveOfBoundedFall.depth (g : CurveOfBoundedFall α) : α := g.speed + max (-(g.value 0).lo 0) 0

/-- The depth is not negative. -/
theorem CurveOfBoundedFall.depth_nonneg (g : CurveOfBoundedFall α) : 0 ≤ g.depth := by
  have := g.speed_nonneg; have := OrderedFieldFacts.le_max_right (-(g.value 0).lo 0) 0
  show 0 ≤ g.speed + max (-(g.value 0).lo 0) 0; constructive_linarith

/-- The curve stays at or above minus its depth. -/
theorem CurveOfBoundedFall.zero_le_add_depth (g : CurveOfBoundedFall α) (x : α) (start : 0 ≤ x) (at_most_one : x ≤ 1) :
    ofRat (0 : α) ≤ add (g.value x) (ofRat g.depth) := fun n => by
  have near : (g.value 0).lo 0 ≤ (g.value x).hi n + g.speed * (x - 0) :=
    Bracket.le_trans (x := ofRat ((g.value 0).lo 0)) (fun m => (g.value 0).lo_le_hi_any 0 m) (g.falls_at_most 0 x OrderedFieldFacts.le_refl start at_most_one) n
  have room := OrderedFieldFacts.mul_nonneg g.speed_nonneg (show 0 ≤ 1 - x by constructive_linarith)
  rw [show g.speed * (1 - x) = g.speed - g.speed * (x - 0) by constructive_ring] at room
  have below := OrderedFieldFacts.le_max_left (-(g.value 0).lo 0) 0
  show 0 ≤ (g.value x).hi n + (g.speed + max (-(g.value 0).lo 0) 0); constructive_linarith

/-- The weight times the curve with its ramp added: rising times falling. -/
def tiltedProduct (F : FallingWeight α) (g : CurveOfBoundedFall α) : RisingFalling (0 : α) 1 where
  le := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  rising t _ := add (g.value t) (ofRat (g.speed * t + g.depth))
  falling := F.height
  rising_nonneg t ht n := by
    have low : (0 : α) ≤ (g.value t).hi n + g.depth := g.zero_le_add_depth t ht.1 ht.2 n
    have := OrderedFieldFacts.mul_nonneg g.speed_nonneg ht.1
    show (0 : α) ≤ (g.value t).hi n + (g.speed * t + g.depth); constructive_linarith
  falling_nonneg := F.nonneg
  rises x y hx hy hxy n := by
    have near : (g.value x).lo n ≤ (g.value y).hi n + g.speed * (y - x) := g.falls_at_most x y hx.1 hxy hy.2 n
    rw [show g.speed * (y - x) = g.speed * y - g.speed * x by constructive_ring] at near
    show (g.value x).lo n + (g.speed * x + g.depth) ≤ (g.value y).hi n + (g.speed * y + g.depth); constructive_linarith
  falls := F.falls

/-- The weight times the ramp alone: rising times falling. -/
def rampProduct (F : FallingWeight α) (g : CurveOfBoundedFall α) : RisingFalling (0 : α) 1 where
  le := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  rising t _ := ofRat (g.speed * t + g.depth)
  falling := F.height
  rising_nonneg t ht _ := by
    have := OrderedFieldFacts.mul_nonneg g.speed_nonneg ht.1; have := g.depth_nonneg
    show (0 : α) ≤ g.speed * t + g.depth; constructive_linarith
  falling_nonneg := F.nonneg
  rises x y hx hy hxy _ := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy g.speed_nonneg
    show g.speed * x + g.depth ≤ g.speed * y + g.depth; constructive_linarith
  falls := F.falls

/-- **The area under weight times curve**, from 0 to 1.
    Plain words: tilt the curve until it only rises, take the area, then take the tilt's own area away.
    Formal: ∫ F·(g + L·t + M) − ∫ F·(L·t + M). Standard term: ∫₀¹ F(t)·g(t) dt. -/
def weightedArea (F : FallingWeight α) (g : CurveOfBoundedFall α) : BracketConstructiveReal α :=
  BracketConstructiveReal.mk (tiltedProduct F g).toBoxHeights.area - BracketConstructiveReal.mk (rampProduct F g).toBoxHeights.area

/-- The weight as a function on all fractions, 0 outside [0, 1]. -/
def FallingWeight.heightAt (F : FallingWeight α) (t : α) : BracketConstructiveReal α :=
  if ht : 0 ≤ t ∧ t ≤ 1 then BracketConstructiveReal.mk (F.height t ht) else 0

/-- Inside [0, 1] it is the height itself. -/
theorem FallingWeight.heightAt_eq (F : FallingWeight α) (t : α) (inside : 0 ≤ t ∧ t ≤ 1) : F.heightAt t = BracketConstructiveReal.mk (F.height t inside) := dite_eq_left inside

/-- **Samples of weight times curve settle to the weighted area**, within any ε from some grid on. -/
theorem sample_sums_settle_to_the_weighted_area (F : FallingWeight α) (g : CurveOfBoundedFall α) (ε : α) (positive : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost
      (sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (g.value t)) n - weightedArea F g) (BracketConstructiveReal.ofQ ε) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have two : (0 : α) < 2 := by constructive_linarith
  have half : 0 < ε * (1 / 2) := OrderedFieldFacts.mul_pos positive (OrderedFieldFacts.one_div_pos two)
  obtain ⟨N, first⟩ := sample_sums_settle_to_the_area (tiltedProduct F g).toBoxHeights (fun t => (BracketConstructiveReal.mk (g.value t) + BracketConstructiveReal.ofQ (g.speed * t + g.depth)) * F.heightAt t)
    (fun t ht => by rw [F.heightAt_eq t ht]; rfl) _ half
  obtain ⟨M, second⟩ := sample_sums_settle_to_the_area (rampProduct F g).toBoxHeights (fun t => BracketConstructiveReal.ofQ (g.speed * t + g.depth) * F.heightAt t)
    (fun t ht => by rw [F.heightAt_eq t ht]; rfl) _ half
  refine ⟨N + M, fun n late => ?_⟩
  have both := P.sizeAtMost_add (first n (Nat.le_trans (Nat.le_add_right _ _) late)) (P.sizeAtMost_neg (second n (Nat.le_trans (Nat.le_add_left _ _) late)))
  refine P.sizeAtMost_congr ?_ ?_ both
  · have split : sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (g.value t)) n
        = sampleSum (a := 0) (b := 1) (fun t => (BracketConstructiveReal.mk (g.value t) + BracketConstructiveReal.ofQ (g.speed * t + g.depth)) * F.heightAt t) n
          - sampleSum (a := 0) (b := 1) (fun t => BracketConstructiveReal.ofQ (g.speed * t + g.depth) * F.heightAt t) n := by
      unfold sampleSum; rw [← rsum_sub]; exact rsum_congr _ fun i _ => by dsimp only; constructive_ring
    rw [split]; unfold weightedArea; constructive_ring
  · rw [← BracketConstructiveReal.ofQ_add]; congr 1
    calc _ = ε * (2 * (1 / 2)) := by constructive_ring
      _ = ε := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt two)]; constructive_ring

end Moves.Limits.WeightedArea
