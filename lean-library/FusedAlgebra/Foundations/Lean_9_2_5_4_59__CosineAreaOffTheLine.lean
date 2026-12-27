import FusedAlgebra.Foundations.Lean_9_2_5_4_56__FallingConcaveWeights
import FusedAlgebra.Foundations.Lean_9_2_5_4_57__ExpOfComplex
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas
namespace Moves.Limits.CosineAreaOffLine
open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.PowerOfNumber Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex Moves.Limits.Integral
open CircleOp CircleOp.E Lean.Grind
open ComplexNumber (squaredNorm)
open Moves.Limits.FallingConvexWeights Moves.Limits.FallingConcaveWeights
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe
theorem ofQ_nonneg {q : α} (h : 0 ≤ q) : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ q) := ⟨ofRat q, rfl, fun _ => h⟩

/-- the whole-step total over N equal steps, times the step -/
def cosineSum (h : Nat → BracketConstructiveReal α) (z : BracketConstructiveComplex α) (N : Nat) (δ : BracketConstructiveReal α) : BracketConstructiveComplex α :=
  ComplexNumber.ofReal δ * (ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) *
    (expOfComplex (((j + 1 : Nat) : BracketConstructiveComplex α) * (ComplexNumber.ofReal δ * z)) + expOfComplex (-(((j + 1 : Nat) : BracketConstructiveComplex α) * (ComplexNumber.ofReal δ * z))))) N)

theorem cosineSum_margin (z : BracketConstructiveComplex α) (forward : (NonnegPart.ofConstructiveReals (α := α)).nonneg z.re)
    (N : Nat) (δ : BracketConstructiveReal α) (δ_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg δ)
    (steps : (N : BracketConstructiveReal α) * δ = 1) (h : Nat → BracketConstructiveReal α) (ends_at_zero : h N = 0)
    (first_fall : (NonnegPart.ofConstructiveReals (α := α)).nonneg (h 0 - h 1))
    (weights_concave : ∀ j, j + 1 < N → (NonnegPart.ofConstructiveReals (α := α)).nonneg (-secondDifference h j)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (expOfConstructiveReal (δ * z.re) * expOfConstructiveReal (δ * z.re) * (squaredNorm z * squaredNorm z) * squaredNorm (cosineSum h z N δ)
        - (z.re * (h 0 * (1 - expOfConstructiveReal (-z.re)))) * (z.re * (h 0 * (1 - expOfConstructiveReal (-z.re))))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let s : BracketConstructiveComplex α := ComplexNumber.ofReal δ * z
  have s_re : s.re = δ * z.re := by show δ * z.re - 0 * z.im = _; constructive_ring
  have s_im : s.im = δ * z.im := by show δ * z.im + 0 * z.re = _; constructive_ring
  have s_forward : P.nonneg s.re := by rw [s_re]; exact P.mul δ_nonneg forward
  have back := expOfConstructiveReal_mul_neg s.re
  have grown : P.nonneg (expOfConstructiveReal s.re - 1 - s.re) := (congrArg P.nonneg (by constructive_ring)).mp (one_add_le_expOfConstructiveReal s_forward)
  have at_least_one : P.nonneg (expOfConstructiveReal s.re - 1) := (congrArg P.nonneg (by constructive_ring)).mp (P.add grown s_forward)
  have margin := falling_concave_weights_total_off_the_unit_circle_at_least_a_margin P NonnegPart.half_add_half (expOfConstructiveReal_nonneg s.re)
    (expOfConstructiveReal_nonneg (-s.re)) back at_least_one (expOfComplex s) (expOfComplex (-s)) (expOfComplex_mul_neg s) (squaredNorm_expOfComplex s)
    (squaredNorm_expOfComplex (-s)) h N ends_at_zero first_fall weights_concave
  have small := squaredNorm_expOfComplex_sub_one_le s s_forward
  have far_end : expOfConstructiveReal (-s.re) ^ N = expOfConstructiveReal (-z.re) := by
    have e : ∀ n : Nat, expOfConstructiveReal (-s.re) ^ n = expOfConstructiveReal ((n : BracketConstructiveReal α) * -s.re) := fun n => by
      induction n with
      | zero => rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul, expOfConstructiveReal_zero]
      | succ n known => rw [Semiring.pow_succ, known, ← expOfConstructiveReal_add, Semiring.natCast_succ]; congr 1; constructive_ring
    rw [e, s_re]; congr 1
    calc _ = -((N : BracketConstructiveReal α) * δ * z.re) := by constructive_ring
      _ = _ := by rw [steps]; constructive_ring
  have same : cosineSum h z N δ = ComplexNumber.ofReal δ * (ComplexNumber.ofReal (h 0)
      + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (expOfComplex s ^ (j + 1) + expOfComplex (-s) ^ (j + 1))) N) := by
    unfold cosineSum; congr 2
    exact rsum_congr N fun j _ => by
      rw [← expOfComplex_natCast_mul s, ← expOfComplex_natCast_mul (-s),
        show ((j + 1 : Nat) : BracketConstructiveComplex α) * -s = -(((j + 1 : Nat) : BracketConstructiveComplex α) * s) by constructive_ring]
  rw [same, show squaredNorm (ComplexNumber.ofReal δ * _) = _ from ComplexNumber.squaredNorm_mul _ _,
    show squaredNorm (ComplexNumber.ofReal δ) = δ * δ by show δ * δ + 0 * 0 = _; constructive_ring, ← s_re]
  rw [far_end, show squaredNorm ((expOfComplex s - 1) * ((expOfComplex s - 1) * _)) = _ from ComplexNumber.squaredNorm_mul _ _,
    show squaredNorm ((expOfComplex s - 1) * _) = _ from ComplexNumber.squaredNorm_mul _ _] at margin
  have size_s : squaredNorm s = δ * δ * squaredNorm z := by
    show s.re * s.re + s.im * s.im = δ * δ * (z.re * z.re + z.im * z.im); rw [s_re, s_im]; constructive_ring
  rw [size_s] at small
  have total_nonneg := ChebyshevCircle.squaredNorm_nonneg P (ComplexNumber.ofReal (h 0)
      + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (expOfComplex s ^ (j + 1) + expOfComplex (-s) ^ (j + 1))) N)
  generalize squaredNorm (ComplexNumber.ofReal (h 0) + rsum _ N) = T at margin total_nonneg ⊢
  have step_nonneg := ChebyshevCircle.squaredNorm_nonneg P (expOfComplex s - 1)
  generalize squaredNorm (expOfComplex s - 1) = D at margin small step_nonneg
  have undo : expOfConstructiveReal s.re * expOfConstructiveReal (-s.re) = 1 := back
  generalize expOfConstructiveReal (-s.re) = r' at undo
  generalize expOfConstructiveReal s.re = r at *
  generalize 1 - expOfConstructiveReal (-z.re) = q at *
  generalize squaredNorm z = Z at *
  have wide := P.mul (P.mul small (P.add small (P.two_mul step_nonneg))) total_nonneg
  have tall := P.mul (P.mul grown (P.add grown (P.two_mul s_forward))) (P.mul_self (h 0 * (r * q)))
  have whole := P.mul (P.mul_self (r' * (N : BracketConstructiveReal α))) (P.add (P.add wide margin) tall)
  refine (congrArg P.nonneg ?_).mp whole
  rw [s_re] at *
  calc _ = (r * r') * (r * r') * ((N : BracketConstructiveReal α) * δ) * ((N : BracketConstructiveReal α) * δ) * (r * r * (Z * Z) * (δ * δ * T))
        - (r * r') * (r * r') * ((N : BracketConstructiveReal α) * δ) * ((N : BracketConstructiveReal α) * δ) * (z.re * (h 0 * q) * (z.re * (h 0 * q))) := by constructive_ring
    _ = _ := by rw [undo, steps]; constructive_ring

local notation "K" => BracketConstructiveReal
/-- closedness -/
theorem nonneg_of_every (x : BracketConstructiveReal α) (h : ∀ ε : α, 0 < ε → (NonnegPart.ofConstructiveReals (α := α)).nonneg (x + BracketConstructiveReal.ofQ ε)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg x := by
  induction x using BracketConstructiveReal.ind with
  | h X =>
    have b : ofRat (0 : α) ≤ X := ToInfinity.le_of_le_add_small fun ε positive => (NonnegPart.le_iff_nonneg _ _).2 (by
      have := h ε positive
      exact (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (show BracketConstructiveReal.mk X + BracketConstructiveReal.ofQ ε = BracketConstructiveReal.mk (add X (ofRat ε)) - 0 by
        rw [← BracketConstructiveReal.mk_add]; show _ = BracketConstructiveReal.mk X + BracketConstructiveReal.ofQ ε - 0; constructive_ring)).mp this)
    exact ⟨X, rfl, b⟩

/-- comparing squares -/
theorem nonneg_sub_of_sq (x y : BracketConstructiveReal α) (hy : (NonnegPart.ofConstructiveReals (α := α)).nonneg y)
    (squares : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y * y - x * x)) : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y - x) := by
  induction x using BracketConstructiveReal.ind with | h X => induction y using BracketConstructiveReal.ind with | h Y =>
  have hY : ofRat (0 : α) ≤ Y := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (show BracketConstructiveReal.mk Y = BracketConstructiveReal.mk Y - 0 by constructive_ring)).mp hy)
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

/-- the sampled sum on grid n -/
def sampleSum {a b : α} (H : α → BracketConstructiveReal α) (n : Nat) : BracketConstructiveReal α :=
  rsum (fun i => H (boxPoint a b n i) * BracketConstructiveReal.ofQ (boxWidth a b n)) (boxCount n)

/-- samples settle to the area -/
theorem sampleSum_near_area {a b : α} (B : BoxHeights a b) (H : α → BracketConstructiveReal α)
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

/-- a falling weight on [0,1] -/
structure FallingWeight (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α] where
  height : Heights (0 : α) 1
  nonneg : ∀ t ht, ofRat (0 : α) ≤ height t ht
  falls : ∀ x y hx hy, x ≤ y → height y hy ≤ height x hx

/-- a curve that never falls faster than `speed`, and never goes below −`depth` -/
structure SteadyCurve (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α] where
  value : α → Bracket α
  speed : α
  speed_nonneg : 0 ≤ speed
  depth : α
  depth_nonneg : 0 ≤ depth
  falls_at_most : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → value x ≤ add (value y) (ofRat (speed * (y - x)))
  at_least : ∀ x, 0 ≤ x → x ≤ 1 → ofRat (0 : α) ≤ add (value x) (ofRat depth)

def tilted (F : FallingWeight α) (g : SteadyCurve α) : RisingFalling (0 : α) 1 where
  le := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  rising t _ := add (g.value t) (ofRat (g.speed * t + g.depth))
  falling := F.height
  rising_nonneg t ht n := by
    have low : (0 : α) ≤ (g.value t).hi n + g.depth := g.at_least t ht.1 ht.2 n
    have := OrderedFieldFacts.mul_nonneg g.speed_nonneg ht.1
    show (0 : α) ≤ (g.value t).hi n + (g.speed * t + g.depth); constructive_linarith
  falling_nonneg := F.nonneg
  rises x y hx hy hxy n := by
    have near : (g.value x).lo n ≤ (g.value y).hi n + g.speed * (y - x) := g.falls_at_most x y hx.1 hxy hy.2 n
    rw [show g.speed * (y - x) = g.speed * y - g.speed * x by constructive_ring] at near
    show (g.value x).lo n + (g.speed * x + g.depth) ≤ (g.value y).hi n + (g.speed * y + g.depth); constructive_linarith
  falls := F.falls

def ramp (F : FallingWeight α) (g : SteadyCurve α) : RisingFalling (0 : α) 1 where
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

def weightedArea (F : FallingWeight α) (g : SteadyCurve α) : BracketConstructiveReal α :=
  BracketConstructiveReal.mk (tilted F g).toBoxHeights.area - BracketConstructiveReal.mk (ramp F g).toBoxHeights.area

/-- the weight as a function on all fractions (0 outside) -/
def FallingWeight.at (F : FallingWeight α) (t : α) : BracketConstructiveReal α :=
  if ht : 0 ≤ t ∧ t ≤ 1 then BracketConstructiveReal.mk (F.height t ht) else 0

theorem FallingWeight.at_eq (F : FallingWeight α) (t : α) (ht : 0 ≤ t ∧ t ≤ 1) : F.at t = BracketConstructiveReal.mk (F.height t ht) := dite_eq_left ht

theorem sampleSum_near_weightedArea (F : FallingWeight α) (g : SteadyCurve α) (ε : α) (positive : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost
      (sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (g.value t)) n - weightedArea F g) (BracketConstructiveReal.ofQ ε) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have two : (0 : α) < 2 := by constructive_linarith
  have half : 0 < ε * (1 / 2) := OrderedFieldFacts.mul_pos positive (OrderedFieldFacts.one_div_pos two)
  obtain ⟨N, first⟩ := sampleSum_near_area (tilted F g).toBoxHeights (fun t => (BracketConstructiveReal.mk (g.value t) + BracketConstructiveReal.ofQ (g.speed * t + g.depth)) * F.at t)
    (fun t ht => by rw [F.at_eq t ht]; rfl) _ half
  obtain ⟨M, second⟩ := sampleSum_near_area (ramp F g).toBoxHeights (fun t => BracketConstructiveReal.ofQ (g.speed * t + g.depth) * F.at t)
    (fun t ht => by rw [F.at_eq t ht]; rfl) _ half
  refine ⟨N + M, fun n late => ?_⟩
  have both := P.sizeAtMost_add (first n (Nat.le_trans (Nat.le_add_right _ _) late)) (P.sizeAtMost_neg (second n (Nat.le_trans (Nat.le_add_left _ _) late)))
  refine P.sizeAtMost_congr ?_ ?_ both
  · have split : sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (g.value t)) n
        = sampleSum (a := 0) (b := 1) (fun t => (BracketConstructiveReal.mk (g.value t) + BracketConstructiveReal.ofQ (g.speed * t + g.depth)) * F.at t) n
          - sampleSum (a := 0) (b := 1) (fun t => BracketConstructiveReal.ofQ (g.speed * t + g.depth) * F.at t) n := by
      unfold sampleSum; rw [← rsum_sub]; exact rsum_congr _ fun i _ => by dsimp only; constructive_ring
    rw [split]; unfold weightedArea; constructive_ring
  · rw [← BracketConstructiveReal.ofQ_add]; congr 1
    calc _ = ε * (2 * (1 / 2)) := by constructive_ring
      _ = ε := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt two)]; constructive_ring

/-- the pair of waves e^{tz} + e^{-tz} -/
def twoWaves (z : BracketConstructiveComplex α) (t : BracketConstructiveReal α) : BracketConstructiveComplex α :=
  expOfComplex (ComplexNumber.ofReal t * z) + expOfComplex (-(ComplexNumber.ofReal t * z))

theorem exp_at_least_one {x : BracketConstructiveReal α} (hx : (NonnegPart.ofConstructiveReals (α := α)).nonneg x) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal x - 1) :=
  (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (by constructive_ring)).mp
    ((NonnegPart.ofConstructiveReals (α := α)).add (one_add_le_expOfConstructiveReal hx) hx)

theorem ofReal_mul_re_im (t : BracketConstructiveReal α) (z : BracketConstructiveComplex α) :
    ComplexNumber.ofReal t * z = ⟨t * z.re, t * z.im⟩ :=
  ComplexNumber.ext (by show t * z.re - 0 * z.im = t * z.re; constructive_ring) (by show t * z.im + 0 * z.re = t * z.im; constructive_ring)

/-- |(A+B)|^2 ≤ 2|A|^2+2|B|^2 -/
theorem squaredNorm_add_le (P : NonnegPart (BracketConstructiveReal α)) (a b : BracketConstructiveComplex α) :
    P.nonneg (2 * squaredNorm a + 2 * squaredNorm b - squaredNorm (a + b)) := by
  refine (congrArg P.nonneg ?_).mp (ChebyshevCircle.squaredNorm_nonneg P (a - b))
  show (a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im) = 2 * (a.re * a.re + a.im * a.im) + 2 * (b.re * b.re + b.im * b.im)
    - ((a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im))
  constructive_ring

theorem twoWaves_step (z : BracketConstructiveComplex α) (forward : (NonnegPart.ofConstructiveReals (α := α)).nonneg z.re)
    (x d : BracketConstructiveReal α) (hx : (NonnegPart.ofConstructiveReals (α := α)).nonneg x) (hd : (NonnegPart.ofConstructiveReals (α := α)).nonneg d)
    (hy : (NonnegPart.ofConstructiveReals (α := α)).nonneg (1 - (x + d))) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (4 * (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z) * (d * d) - squaredNorm (twoWaves z (x + d) - twoWaves z x)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let j : BracketConstructiveComplex α := ComplexNumber.ofReal d * z
  let i : BracketConstructiveComplex α := ComplexNumber.ofReal x * z
  have sum : (ComplexNumber.ofReal (x + d) * z : BracketConstructiveComplex α) = i + j := by
    show _ = ComplexNumber.ofReal x * z + ComplexNumber.ofReal d * z
    rw [ofReal_mul_re_im, ofReal_mul_re_im, ofReal_mul_re_im]
    exact ComplexNumber.ext (by show (x + d) * z.re = x * z.re + d * z.re; constructive_ring) (by show (x + d) * z.im = x * z.im + d * z.im; constructive_ring)
  have i_re : i.re = x * z.re := by show (ComplexNumber.ofReal x * z).re = _; rw [ofReal_mul_re_im]
  have j_re : j.re = d * z.re := by show (ComplexNumber.ofReal d * z).re = _; rw [ofReal_mul_re_im]
  have undo := expOfComplex_mul_neg j
  have change : twoWaves z (x + d) - twoWaves z x = expOfComplex i * (expOfComplex j - 1) + expOfComplex (-(i + j)) * (1 - expOfComplex j) := by
    show expOfComplex (ComplexNumber.ofReal (x + d) * z) + expOfComplex (-(ComplexNumber.ofReal (x + d) * z)) - (expOfComplex i + expOfComplex (-i)) = _
    rw [sum, expOfComplex_add, show -(i + j) = -i + -j by constructive_ring, expOfComplex_add]
    refine Eq.symm ?_
    calc _ = expOfComplex i * expOfComplex j + expOfComplex (-i) * expOfComplex (-j) - expOfComplex i - expOfComplex (-i) * (expOfComplex j * expOfComplex (-j)) := by constructive_ring
      _ = _ := by rw [undo]; constructive_ring
  have small := squaredNorm_expOfComplex_sub_one_le j (by rw [j_re]; exact P.mul hd forward)
  have size_j : squaredNorm j = d * d * squaredNorm z := by
    show squaredNorm (ComplexNumber.ofReal d * z) = _; rw [ofReal_mul_re_im]
    show d * z.re * (d * z.re) + d * z.im * (d * z.im) = d * d * (z.re * z.re + z.im * z.im); constructive_ring
  have Z0 := ChebyshevCircle.squaredNorm_nonneg P z
  have e0 := fun t : BracketConstructiveReal α => expOfConstructiveReal_nonneg t
  rw [size_j] at small
  -- an arrow of length G, moved by the step: at most E·d·|z| when G·e^(j) ≤ E
  have moved : ∀ G : BracketConstructiveReal α, P.nonneg G → P.nonneg (expOfConstructiveReal z.re - G * expOfConstructiveReal j.re) →
      P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - G * G * squaredNorm (expOfComplex j - 1)) := fun G hG reach => by
    have p := P.mul hG (e0 j.re)
    have wide := P.mul (P.mul reach (P.add reach (P.two_mul p))) (P.mul (P.mul_self d) Z0)
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.add wide (P.mul (P.mul hG hG) small))
  have xz := P.mul hx forward
  have dz := P.mul hd forward
  have E1 := exp_at_least_one forward
  have one : P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - squaredNorm (expOfComplex i * (expOfComplex j - 1))) := by
    rw [show squaredNorm (expOfComplex i * (expOfComplex j - 1)) = _ from ComplexNumber.squaredNorm_mul _ _, squaredNorm_expOfComplex]
    refine moved _ (e0 _) ?_
    have whole : expOfConstructiveReal z.re = expOfConstructiveReal i.re * expOfConstructiveReal j.re * expOfConstructiveReal ((1 - (x + d)) * z.re) := by
      rw [← expOfConstructiveReal_add, ← expOfConstructiveReal_add, i_re, j_re]; congr 1; constructive_ring
    rw [whole]
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul (P.mul (e0 i.re) (e0 j.re)) (exp_at_least_one (P.mul hy forward)))
  have two : P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - squaredNorm (expOfComplex (-(i + j)) * (1 - expOfComplex j))) := by
    rw [show squaredNorm (expOfComplex (-(i + j)) * (1 - expOfComplex j)) = _ from ComplexNumber.squaredNorm_mul _ _, squaredNorm_expOfComplex,
      show squaredNorm (1 - expOfComplex j) = squaredNorm (expOfComplex j - 1) by
        show (1 - (expOfComplex j).re) * (1 - (expOfComplex j).re) + (0 - (expOfComplex j).im) * (0 - (expOfComplex j).im)
          = ((expOfComplex j).re - 1) * ((expOfComplex j).re - 1) + ((expOfComplex j).im - 0) * ((expOfComplex j).im - 0)
        constructive_ring]
    refine moved _ (e0 _) ?_
    have shrunk : expOfConstructiveReal (-(i + j)).re * expOfConstructiveReal j.re = expOfConstructiveReal (-(x * z.re)) := by
      rw [← expOfConstructiveReal_add]; congr 1; show -(i.re + j.re) + j.re = _; rw [i_re]; constructive_ring
    rw [shrunk]
    have under : P.nonneg (1 - expOfConstructiveReal (-(x * z.re))) := by
      have b := expOfConstructiveReal_mul_neg (x * z.re)
      refine (congrArg P.nonneg ?_).mp (P.mul (e0 (-(x * z.re))) (exp_at_least_one xz))
      calc _ = expOfConstructiveReal (x * z.re) * expOfConstructiveReal (-(x * z.re)) - expOfConstructiveReal (-(x * z.re)) := by constructive_ring
        _ = _ := by rw [b]
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.add E1 under)
  rw [change]
  exact (congrArg P.nonneg (by constructive_ring)).mp (P.add (P.add (P.two_mul one) (P.two_mul two)) (squaredNorm_add_le P (expOfComplex i * (expOfComplex j - 1)) (expOfComplex (-(i + j)) * (1 - expOfComplex j))))

/-- the complex number V + iU of two brackets -/
def ofBrackets (V U : Bracket α) : BracketConstructiveComplex α := ⟨BracketConstructiveReal.mk V, BracketConstructiveReal.mk U⟩

theorem mk_scale (c : α) (X : Bracket α) : BracketConstructiveReal.mk (scale c X) = BracketConstructiveReal.ofQ c * BracketConstructiveReal.mk X :=
  BracketConstructiveReal.sound (equal_of_points fun n => ⟨_, _, scale_holds _ (holds_lo _ n), mul_holds (ofRat_holds _ n) (holds_lo _ n), rfl⟩)

def waveRe (V U : Bracket α) (t : α) : Bracket α :=
  add (mul (expOfNumber (scale t V)) (cosOfNumber (scale t U))) (mul (expOfNumber (neg (scale t V))) (cosOfNumber (neg (scale t U))))
def waveIm (V U : Bracket α) (t : α) : Bracket α :=
  add (mul (expOfNumber (scale t V)) (sinOfNumber (scale t U))) (mul (expOfNumber (neg (scale t V))) (sinOfNumber (neg (scale t U))))

theorem twoWaves_eq (V U : Bracket α) (t : α) :
    twoWaves (ofBrackets V U) (BracketConstructiveReal.ofQ t) = ⟨BracketConstructiveReal.mk (waveRe V U t), BracketConstructiveReal.mk (waveIm V U t)⟩ := by
  unfold twoWaves; rw [ofReal_mul_re_im]
  show expOfComplex ⟨BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk V, BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk U⟩
    + expOfComplex (-⟨BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk V, BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk U⟩) = _
  rw [← mk_scale, ← mk_scale]; rfl

/-- a fraction above 4·(e^V)²·|z|² -/
def waveSpeed (V U : Bracket α) : α :=
  (scale 4 (mul (mul (expOfNumber V) (expOfNumber V)) (add (mul V V) (mul U U)))).hi 0 + 1

theorem waveSpeed_sq (V U : Bracket α) : 0 ≤ waveSpeed V U ∧ (NonnegPart.ofConstructiveReals (α := α)).nonneg
    (BracketConstructiveReal.ofQ (waveSpeed V U) * BracketConstructiveReal.ofQ (waveSpeed V U)
      - 4 * (expOfConstructiveReal (ofBrackets V U).re * expOfConstructiveReal (ofBrackets V U).re * squaredNorm (ofBrackets V U))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let B : Bracket α := scale 4 (mul (mul (expOfNumber V) (expOfNumber V)) (add (mul V V) (mul U U)))
  have is_B : BracketConstructiveReal.mk B = 4 * (expOfConstructiveReal (ofBrackets V U).re * expOfConstructiveReal (ofBrackets V U).re * squaredNorm (ofBrackets V U)) := mk_scale 4 _
  have B0 : ofRat (0 : α) ≤ B := (NonnegPart.le_iff_nonneg _ _).2 (by
    refine (congrArg P.nonneg ?_).mp (P.two_mul (P.two_mul (P.mul (P.mul_self (expOfConstructiveReal (ofBrackets V U).re)) (ChebyshevCircle.squaredNorm_nonneg P (ofBrackets V U)))))
    rw [is_B]; show _ = _ - (0 : BracketConstructiveReal α); constructive_ring)
  have q0 : 0 ≤ B.hi 0 := B0 0
  have q1 : waveSpeed V U = B.hi 0 + 1 := rfl
  refine ⟨by rw [q1]; constructive_linarith, ?_⟩
  have above := (NonnegPart.le_iff_nonneg _ _).1 (RisingFalling.le_ofRat_hi B 0)
  rw [is_B] at above
  have room := P.add (ofQ_nonneg (OrderedFieldFacts.mul_nonneg q0 q0)) (P.add (ofQ_nonneg q0) P.one)
  refine (congrArg P.nonneg ?_).mp (P.add above room)
  rw [q1, BracketConstructiveReal.ofQ_add, BracketConstructiveReal.ofQ_mul]
  show BracketConstructiveReal.ofQ (B.hi 0) - _ + _ = (BracketConstructiveReal.ofQ (B.hi 0) + 1) * (BracketConstructiveReal.ofQ (B.hi 0) + 1) - _
  constructive_ring

/-- both parts move at most speed·d -/
theorem waves_steady (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) (x y : α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ (waveSpeed V U * (y - x))
        - (BracketConstructiveReal.mk (waveRe V U x) - BracketConstructiveReal.mk (waveRe V U y))) ∧
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ (waveSpeed V U * (y - x))
        - (BracketConstructiveReal.mk (waveIm V U x) - BracketConstructiveReal.mk (waveIm V U y))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  obtain ⟨C0, C2⟩ := waveSpeed_sq V U
  have d0 : 0 ≤ y - x := by constructive_linarith
  have forward : P.nonneg (ofBrackets V U).re := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 hV)
  have step := twoWaves_step (ofBrackets V U) forward (BracketConstructiveReal.ofQ x) (BracketConstructiveReal.ofQ (y - x)) (ofQ_nonneg hx) (ofQ_nonneg d0)
    (by rw [← BracketConstructiveReal.ofQ_add]; exact (congrArg P.nonneg (BracketConstructiveReal.ofQ_sub 1 _)).mp (ofQ_nonneg (by constructive_linarith)))
  rw [← BracketConstructiveReal.ofQ_add, show x + (y - x) = y by constructive_ring, twoWaves_eq, twoWaves_eq] at step
  have bound := P.add (P.mul C2 (P.mul_self (BracketConstructiveReal.ofQ (y - x)))) step
  have product : BracketConstructiveReal.ofQ (waveSpeed V U * (y - x)) = BracketConstructiveReal.ofQ (waveSpeed V U) * BracketConstructiveReal.ofQ (y - x) := BracketConstructiveReal.ofQ_mul _ _
  have reach := ofQ_nonneg (OrderedFieldFacts.mul_nonneg C0 d0)
  rw [product] at reach ⊢
  generalize BracketConstructiveReal.ofQ (waveSpeed V U) = C at *
  generalize BracketConstructiveReal.ofQ (y - x) = d at *
  generalize BracketConstructiveReal.mk (waveRe V U x) = p at *
  generalize BracketConstructiveReal.mk (waveRe V U y) = q at *
  generalize BracketConstructiveReal.mk (waveIm V U x) = p' at *
  generalize BracketConstructiveReal.mk (waveIm V U y) = q' at *
  have split : squaredNorm ((⟨q, q'⟩ : BracketConstructiveComplex α) - ⟨p, p'⟩) = (p - q) * (p - q) + (p' - q') * (p' - q') := by
    show (q - p) * (q - p) + (q' - p') * (q' - p') = _; constructive_ring
  rw [split] at bound
  exact ⟨nonneg_sub_of_sq _ _ reach ((congrArg P.nonneg (by constructive_ring)).mp (P.add bound (P.mul_self (p' - q')))),
    nonneg_sub_of_sq _ _ reach ((congrArg P.nonneg (by constructive_ring)).mp (P.add bound (P.mul_self (p - q))))⟩

theorem twoWaves_zero (z : BracketConstructiveComplex α) : twoWaves z 0 = ⟨2, 0⟩ := by
  have z0 : ComplexNumber.ofReal (0 : BracketConstructiveReal α) * z = 0 := by
    show (0 : BracketConstructiveComplex α) * z = 0; constructive_ring
  unfold twoWaves; rw [z0, show -(0 : BracketConstructiveComplex α) = 0 by constructive_ring, expOfComplex_zero]
  exact ComplexNumber.ext (by show (1 : BracketConstructiveReal α) + 1 = 2; constructive_ring) (by show (0 : BracketConstructiveReal α) + 0 = 0; constructive_ring)

theorem le_add_of_nonneg_sub {X Y Z : Bracket α} (h : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.mk Z - (BracketConstructiveReal.mk X - BracketConstructiveReal.mk Y))) :
    X ≤ add Y Z := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (by rw [← BracketConstructiveReal.mk_add]; constructive_ring)).mp h)

theorem at_least_of_steady {A B : Bracket α} {C x : α} (hC : 0 ≤ C) (hx1 : x ≤ 1) (start : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.mk A))
    (steady : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ (C * (x - 0)) - (BracketConstructiveReal.mk A - BracketConstructiveReal.mk B))) :
    ofRat (0 : α) ≤ add B (ofRat C) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have room := ofQ_nonneg (OrderedFieldFacts.mul_nonneg hC (show 0 ≤ 1 - x by constructive_linarith))
  have total := P.add (P.add steady start) room
  refine (NonnegPart.le_iff_nonneg _ _).2 ((congrArg P.nonneg ?_).mp total)
  have e : BracketConstructiveReal.ofQ C = BracketConstructiveReal.ofQ (C * (x - 0)) + BracketConstructiveReal.ofQ (C * (1 - x)) := by
    rw [← BracketConstructiveReal.ofQ_add]; congr 1; constructive_ring
  show _ = BracketConstructiveReal.mk B + BracketConstructiveReal.ofQ C - 0
  rw [e]; constructive_ring

def steadyRe (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) : SteadyCurve α where
  value := waveRe V U
  speed := waveSpeed V U
  speed_nonneg := (waveSpeed_sq V U).1
  depth := waveSpeed V U
  depth_nonneg := (waveSpeed_sq V U).1
  falls_at_most x y hx hxy hy := le_add_of_nonneg_sub (waves_steady V U hV x y hx hxy hy).1
  at_least x hx hx1 := by
    have start : BracketConstructiveReal.mk (waveRe V U 0) = 2 := congrArg ComplexNumber.re ((twoWaves_eq V U 0).symm.trans (twoWaves_zero _))
    exact at_least_of_steady (waveSpeed_sq V U).1 hx1 (by rw [start]; exact ofQ_nonneg (α := α) (q := 2) (by constructive_linarith)) (waves_steady V U hV 0 x OrderedFieldFacts.le_refl hx hx1).1

def steadyIm (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) : SteadyCurve α where
  value := waveIm V U
  speed := waveSpeed V U
  speed_nonneg := (waveSpeed_sq V U).1
  depth := waveSpeed V U
  depth_nonneg := (waveSpeed_sq V U).1
  falls_at_most x y hx hxy hy := le_add_of_nonneg_sub (waves_steady V U hV x y hx hxy hy).2
  at_least x hx hx1 := by
    have start : BracketConstructiveReal.mk (waveIm V U 0) = 0 := congrArg ComplexNumber.im ((twoWaves_eq V U 0).symm.trans (twoWaves_zero _))
    exact at_least_of_steady (waveSpeed_sq V U).1 hx1 (by rw [start]; exact (NonnegPart.ofConstructiveReals (α := α)).zero) (waves_steady V U hV 0 x OrderedFieldFacts.le_refl hx hx1).2

/-- twice the area under F(x) cos(z x), for z = U - iV -/
def cosineArea (F : FallingWeight α) (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) : BracketConstructiveComplex α :=
  ⟨weightedArea F (steadyRe V U hV), weightedArea F (steadyIm V U hV)⟩

theorem natCast_ofReal (j : Nat) : ((j : Nat) : BracketConstructiveComplex α) = ComplexNumber.ofReal ((j : Nat) : BracketConstructiveReal α) := rfl

/-- the whole-step total is the sample minus one small box -/
theorem cosineSum_eq_sample (F : FallingWeight α) (V U : Bracket α) (n : Nat) (last : F.at 1 = 0) :
    cosineSum (fun j => F.at (boxPoint 0 1 n j)) (ofBrackets V U) (boxCount n) (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n))
      = ⟨sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveRe V U t)) n, sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveIm V U t)) n⟩
        - ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n) * F.at 0) := by
  let H : Nat → BracketConstructiveComplex α := fun j => ComplexNumber.ofReal (F.at (boxPoint 0 1 n j)) * twoWaves (ofBrackets V U) (BracketConstructiveReal.ofQ (boxPoint 0 1 n j))
  let δ : BracketConstructiveComplex α := ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n))
  have samples : (⟨sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveRe V U t)) n, sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveIm V U t)) n⟩ : BracketConstructiveComplex α)
      = δ * rsum H (boxCount n) := by
    rw [← rsum_mul]
    refine ComplexNumber.ext ?_ ?_
    · rw [map_rsum (fun z : BracketConstructiveComplex α => z.re) rfl (fun _ _ => rfl)]
      exact rsum_congr _ fun j _ => by
        show F.at _ * _ * _ = (δ * (ComplexNumber.ofReal _ * twoWaves _ _)).re
        rw [twoWaves_eq]
        show _ = BracketConstructiveReal.ofQ _ * (F.at _ * _ - 0 * _) - 0 * _
        constructive_ring
    · rw [map_rsum (fun z : BracketConstructiveComplex α => z.im) rfl (fun _ _ => rfl)]
      exact rsum_congr _ fun j _ => by
        show F.at _ * _ * _ = (δ * (ComplexNumber.ofReal _ * twoWaves _ _)).im
        rw [twoWaves_eq]
        show _ = BracketConstructiveReal.ofQ _ * (F.at _ * _ + 0 * _) + 0 * _
        constructive_ring
  have ends : H (boxCount n) = 0 := by
    show ComplexNumber.ofReal (F.at (boxPoint 0 1 n (boxCount n))) * _ = 0
    rw [BoxAreas.boxPoint_count, last]; show (0 : BracketConstructiveComplex α) * _ = 0; constructive_ring
  have begins : H 0 = 2 * ComplexNumber.ofReal (F.at 0) := by
    show ComplexNumber.ofReal (F.at (boxPoint 0 1 n 0)) * twoWaves _ _ = _
    rw [BoxAreas.boxPoint_zero, show BracketConstructiveReal.ofQ (0 : α) = 0 from rfl, twoWaves_zero, ofReal_mul_re_im]
    exact ComplexNumber.ext (by show F.at 0 * 2 = 2 * F.at 0 - 0 * 0; constructive_ring) (by show F.at 0 * 0 = 2 * 0 + 0 * F.at 0; constructive_ring)
  have shifted : rsum H (boxCount n) = 2 * ComplexNumber.ofReal (F.at 0) + rsum (fun j => H (j + 1)) (boxCount n) := by
    have a := rsum_shift H (boxCount n)
    rw [show rsum H (boxCount n + 1) = rsum H (boxCount n) + H (boxCount n) from rfl, ends, begins] at a
    rw [← a]; constructive_ring
  rw [samples, shifted]
  unfold cosineSum
  have inner : rsum (fun j => H (j + 1)) (boxCount n) = rsum (fun j => ComplexNumber.ofReal (F.at (boxPoint 0 1 n (j + 1))) *
      (expOfComplex (((j + 1 : Nat) : BracketConstructiveComplex α) * (δ * ofBrackets V U)) + expOfComplex (-(((j + 1 : Nat) : BracketConstructiveComplex α) * (δ * ofBrackets V U))))) (boxCount n) :=
    rsum_congr _ fun j _ => by
      show _ * twoWaves _ _ = _
      unfold twoWaves
      have at_point : ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxPoint (0 : α) 1 n (j + 1))) = ((j + 1 : Nat) : BracketConstructiveComplex α) * δ := by
        rw [natCast_ofReal, ofReal_mul_re_im]
        refine ComplexNumber.ext ?_ (by show (0 : BracketConstructiveReal α) = _ * 0; constructive_ring)
        show BracketConstructiveReal.ofQ (0 + ((j + 1 : Nat) : α) * boxWidth 0 1 n) = BracketConstructiveReal.ofQ ((j + 1 : Nat) : α) * BracketConstructiveReal.ofQ (boxWidth 0 1 n)
        rw [← BracketConstructiveReal.ofQ_mul]; congr 1; constructive_ring
      rw [at_point, Semiring.mul_assoc]
  rw [inner, show ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n) * F.at 0) = δ * ComplexNumber.ofReal (F.at 0) by
    show _ = ComplexNumber.ofReal _ * _; rw [ofReal_mul_re_im]; exact ComplexNumber.ext rfl (by show (0 : BracketConstructiveReal α) = _ * 0; constructive_ring)]
  show δ * (ComplexNumber.ofReal (F.at (boxPoint 0 1 n 0)) + _) = _
  rw [BoxAreas.boxPoint_zero]
  have key : ∀ o S : BracketConstructiveComplex α, δ * (o + S) = δ * (2 * o + S) - δ * o := fun o S => by constructive_ring
  exact key _ _

abbrev bounded (x : BracketConstructiveReal α) (q : α) : Prop := (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost x (BracketConstructiveReal.ofQ q)

theorem exists_bound (x : BracketConstructiveReal α) : ∃ q : α, 0 ≤ q ∧ bounded x q := by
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

theorem bounded_add {x y : BracketConstructiveReal α} {p q : α} (hx : bounded x p) (hy : bounded y q) : bounded (x + y) (p + q) :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_congr rfl (BracketConstructiveReal.ofQ_add _ _).symm ((NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_add hx hy)
theorem bounded_mul {x y : BracketConstructiveReal α} {p q : α} (hx : bounded x p) (hy : bounded y q) : bounded (x * y) (p * q) :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_congr rfl (BracketConstructiveReal.ofQ_mul _ _).symm ((NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_mul NonnegPart.half_add_half hx hy)
theorem bounded_mono {x : BracketConstructiveReal α} {p q : α} (hx : bounded x p) (h : p ≤ q) : bounded x q :=
  (NonnegPart.ofConstructiveReals (α := α)).sizeAtMost_mono hx ((congrArg _ (BracketConstructiveReal.ofQ_sub _ _)).mp (ofQ_nonneg (show 0 ≤ q - p by constructive_linarith)))
theorem bounded_congr {x y : BracketConstructiveReal α} {p : α} (e : x = y) (hx : bounded x p) : bounded y p := e ▸ hx

/-- a fraction small enough for a coefficient -/
theorem exists_small (ε k : α) (positive : 0 < ε) (hk : 0 ≤ k) : ∃ q : α, 0 < q ∧ q ≤ 1 ∧ 4 * (k * q) ≤ ε := by
  have D : 0 < 4 * (k + 1) + ε := by constructive_linarith
  have i := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt D)
  have ipos := OrderedFieldFacts.inv_pos_of_pos D
  have a := OrderedFieldFacts.mul_nonneg (show 0 ≤ 4 * (k + 1) by constructive_linarith) (OrderedFieldFacts.le_of_lt ipos)
  have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) (OrderedFieldFacts.le_of_lt ipos)
  refine ⟨ε * (4 * (k + 1) + ε)⁻¹, OrderedFieldFacts.mul_pos positive ipos, ?_, ?_⟩
  · have e : (4 * (k + 1) + ε) * (4 * (k + 1) + ε)⁻¹ = 4 * (k + 1) * (4 * (k + 1) + ε)⁻¹ + ε * (4 * (k + 1) + ε)⁻¹ := by constructive_ring
    rw [i] at e; constructive_linarith
  · have c := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) (show 0 ≤ 4 * (4 * (k + 1) + ε)⁻¹ + ε * (4 * (k + 1) + ε)⁻¹ by constructive_linarith)
    have e : ε * ((4 * (k + 1) + ε) * (4 * (k + 1) + ε)⁻¹) = 4 * (k * (ε * (4 * (k + 1) + ε)⁻¹)) + ε * (4 * (4 * (k + 1) + ε)⁻¹ + ε * (4 * (k + 1) + ε)⁻¹) := by constructive_ring
    rw [i] at e; constructive_linarith

theorem boxWidth_eventually_le (q : α) (positive : 0 < q) : ∃ N, ∀ n, N ≤ n → boxWidth (0 : α) 1 n ≤ q := by
  obtain ⟨N, small⟩ := halving_to_zero (fun j => boxWidth (0 : α) 1 j) (fun j => by show boxWidth 0 1 j / 2 * 2 ≤ boxWidth 0 1 j; constructive_linarith) q positive
  exact ⟨N, fun n late => OrderedFieldFacts.le_trans (boxWidth_anti (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) late) small⟩

/-- the limit step on numbers -/
theorem margin_survives (Z M A B : BracketConstructiveReal α)
    (close : ∀ η : α, 0 < η → η ≤ 1 → ∃ e a b : BracketConstructiveReal α, bounded (e - 1) η ∧ bounded (a - A) η ∧ bounded (b - B) η ∧
      (NonnegPart.ofConstructiveReals (α := α)).nonneg (e * (Z * Z) * (a * a + b * b) - M)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (Z * Z * (A * A + B * B) - M) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  refine nonneg_of_every _ fun ε positive => ?_
  obtain ⟨z, z0, hZ⟩ := exists_bound (Z * Z)
  obtain ⟨g, g0, hA⟩ := exists_bound A
  obtain ⟨l, l0, hB⟩ := exists_bound B
  let t := (g + 1) * (g + 1) + (l + 1) * (l + 1)
  let k := z * t + (z * (g + 1 + g) + z * (l + 1 + l))
  have t0 : 0 ≤ t := OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)) (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith))
  have k0 : 0 ≤ k := OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg z0 t0) (OrderedFieldFacts.add_nonneg
    (OrderedFieldFacts.mul_nonneg z0 (by constructive_linarith)) (OrderedFieldFacts.mul_nonneg z0 (by constructive_linarith)))
  obtain ⟨η, η0, η1, small⟩ := exists_small ε k positive k0
  obtain ⟨e, a, b, he, ha, hb, margin⟩ := close η η0 η1
  have ha' : bounded a (g + 1) := bounded_mono (bounded_congr (by constructive_ring) (bounded_add hA ha)) (by constructive_linarith)
  have hb' : bounded b (l + 1) := bounded_mono (bounded_congr (by constructive_ring) (bounded_add hB hb)) (by constructive_linarith)
  have whole := bounded_add (bounded_mul hZ (bounded_mul he (bounded_add (bounded_mul ha' ha') (bounded_mul hb' hb'))))
    (bounded_add (bounded_mul hZ (bounded_mul ha (bounded_add ha' hA))) (bounded_mul hZ (bounded_mul hb (bounded_add hb' hB))))
  have gap : bounded (e * (Z * Z) * (a * a + b * b) - Z * Z * (A * A + B * B)) ε := by
    refine bounded_mono (bounded_congr (by constructive_ring) whole) ?_
    have kη := OrderedFieldFacts.mul_nonneg k0 (OrderedFieldFacts.le_of_lt η0)
    have e : z * (η * ((g + 1) * (g + 1) + (l + 1) * (l + 1))) + (z * (η * (g + 1 + g)) + z * (η * (l + 1 + l))) = k * η := by
      show _ = (z * ((g + 1) * (g + 1) + (l + 1) * (l + 1)) + (z * (g + 1 + g) + z * (l + 1 + l))) * η; constructive_ring
    rw [e]; constructive_linarith
  exact (congrArg P.nonneg (by constructive_ring)).mp (P.add margin gap.1)

/-- **The cosine area keeps its distance from zero off the real line** -/
theorem cosineArea_margin (F : FallingWeight α) (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) (last : F.at 1 = 0)
    (weight_concave : ∀ x d : α, 0 ≤ x → 0 ≤ d → x + d + d ≤ 1 →
      (NonnegPart.ofConstructiveReals (α := α)).nonneg (2 * F.at (x + d) - F.at x - F.at (x + d + d))) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (squaredNorm (ofBrackets V U) * squaredNorm (ofBrackets V U) * squaredNorm (cosineArea F V U hV)
        - ((ofBrackets V U).re * (F.at 0 * (1 - expOfConstructiveReal (-(ofBrackets V U).re)))) * ((ofBrackets V U).re * (F.at 0 * (1 - expOfConstructiveReal (-(ofBrackets V U).re))))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let z := ofBrackets V U
  have forward : P.nonneg z.re := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 hV)
  refine margin_survives (squaredNorm z) _ (cosineArea F V U hV).re (cosineArea F V U hV).im fun η positive _ => ?_
  -- bounds for the first weight and for the growth
  obtain ⟨f, f0, hF⟩ := exists_bound (F.at 0)
  let r1 := expOfConstructiveReal z.re
  obtain ⟨g, g0, hG⟩ := exists_bound (2 * z.re * (r1 * r1))
  obtain ⟨q, q0, q1, small⟩ := exists_small η (f + g) positive (by constructive_linarith)
  obtain ⟨N0, thin⟩ := boxWidth_eventually_le q q0
  have half : 0 < η * (1 / 2) := OrderedFieldFacts.mul_pos positive (OrderedFieldFacts.one_div_pos (by constructive_linarith))
  have halves : η * (1 / 2) + η * (1 / 2) = η := by
    calc _ = η * (2 * (1 / 2)) := by constructive_ring
      _ = η := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt (by constructive_linarith))]; constructive_ring
  obtain ⟨N1, near_re⟩ := sampleSum_near_weightedArea F (steadyRe V U hV) _ half
  obtain ⟨N2, near_im⟩ := sampleSum_near_weightedArea F (steadyIm V U hV) _ half
  let n := N0 + N1 + N2
  have w1 := thin n (by show N0 ≤ N0 + N1 + N2; constructive_linarith)
  have hre := near_re n (by show N1 ≤ N0 + N1 + N2; constructive_linarith)
  have him := near_im n (by show N2 ≤ N0 + N1 + N2; constructive_linarith)
  let w := boxWidth (0 : α) 1 n
  have w0 : 0 ≤ w := boxWidth_nonneg (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) n
  let δ := BracketConstructiveReal.ofQ w
  have δ0 : P.nonneg δ := ofQ_nonneg w0
  have hδ : bounded δ q := ⟨(congrArg P.nonneg (BracketConstructiveReal.ofQ_sub q w)).mp (ofQ_nonneg (show 0 ≤ q - w by constructive_linarith)),
    P.add (ofQ_nonneg (OrderedFieldFacts.le_of_lt q0)) δ0⟩
  have hdF : bounded (δ * F.at 0) (η * (1 / 2)) := by
    refine bounded_mono (bounded_mul hδ hF) ?_
    have := OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0)
    have := OrderedFieldFacts.mul_nonneg f0 (OrderedFieldFacts.le_of_lt q0)
    have e : (f + g) * q = q * f + g * q := by constructive_ring
    have e' : f * q = q * f := by constructive_ring
    rw [e] at small; constructive_linarith
  -- the whole-step total on this grid
  let S := cosineSum (fun j => F.at (boxPoint 0 1 n j)) z (boxCount n) δ
  have points : ∀ j, boxPoint (0 : α) 1 n (j + 1) = boxPoint 0 1 n j + w := fun j => BoxAreas.boxPoint_succ 0 1 n j
  have inside : ∀ j, j ≤ boxCount n → 0 ≤ boxPoint (0 : α) 1 n j ∧ boxPoint (0 : α) 1 n j ≤ 1 := fun j h => boxPoint_in (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) n h
  have count_pos : 0 < boxCount n := IntegralRules.boxCount_pos n
  have margin := cosineSum_margin z forward (boxCount n) δ δ0
    (by show BracketConstructiveReal.ofQ ((boxCount n : Nat) : α) * BracketConstructiveReal.ofQ w = 1
        rw [← BracketConstructiveReal.ofQ_mul, show ((boxCount n : Nat) : α) * w = w * (boxCount n : α) by constructive_ring, boxWidth_mul_count, show (1 : α) - 0 = 1 by constructive_ring]; rfl)
    (fun j => F.at (boxPoint 0 1 n j)) (by show F.at (boxPoint 0 1 n (boxCount n)) = 0; rw [BoxAreas.boxPoint_count, last])
    (by
      have a := inside 0 (Nat.zero_le _); have b := inside 1 count_pos
      show P.nonneg (F.at (boxPoint 0 1 n 0) - F.at (boxPoint 0 1 n 1))
      rw [F.at_eq _ a, F.at_eq _ b]
      exact (NonnegPart.le_iff_nonneg _ _).1 (F.falls _ _ a b (by rw [points 0]; constructive_linarith)))
    (fun j below => by
      have a := inside j (Nat.le_of_lt (Nat.lt_of_succ_lt below)); have b := inside (j + 2) below
      have c := weight_concave (boxPoint 0 1 n j) w a.1 w0 (by rw [← points, ← points]; exact b.2)
      rw [← points, ← points] at c
      exact (congrArg P.nonneg (by show _ = -(F.at (boxPoint 0 1 n j) - 2 * F.at (boxPoint 0 1 n (j + 1)) + F.at (boxPoint 0 1 n (j + 2))); constructive_ring)).mp c)
  have total := cosineSum_eq_sample F V U n last
  have S_re : S.re = sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveRe V U t)) n - δ * F.at 0 := congrArg ComplexNumber.re total
  have S_im : S.im = sampleSum (a := 0) (b := 1) (fun t => F.at t * BracketConstructiveReal.mk (waveIm V U t)) n := by
    refine (congrArg ComplexNumber.im total).trans ?_
    show _ - (0 : BracketConstructiveReal α) = _; constructive_ring
  refine ⟨expOfConstructiveReal (δ * z.re) * expOfConstructiveReal (δ * z.re), S.re, S.im, ?_, ?_, ?_, ?_⟩
  · -- the growth over one box is at most (2v·e^{2v})·(box width)
    let v := z.re
    let r := expOfConstructiveReal (δ * v)
    have r0 := expOfConstructiveReal_nonneg (δ * v)
    have double0 : P.nonneg (δ * v + δ * v) := P.add (P.mul δ0 forward) (P.mul δ0 forward)
    have rr : expOfConstructiveReal (δ * v + δ * v) = r * r := expOfConstructiveReal_add _ _
    have back := expOfConstructiveReal_mul_neg (δ * v + δ * v)
    rw [rr] at back
    have up : P.nonneg (r * r - 1) := (congrArg P.nonneg (by rw [rr]; constructive_ring)).mp (P.add (one_add_le_expOfConstructiveReal double0) double0)
    have low := P.mul (P.mul r0 r0) (one_sub_le_expOfConstructiveReal_neg double0)
    have low' : P.nonneg (r * r * (δ * v + δ * v) - (r * r - 1)) := (congrArg P.nonneg (by
      calc r * r * (expOfConstructiveReal (-(δ * v + δ * v)) - (1 - (δ * v + δ * v)))
          = r * r * expOfConstructiveReal (-(δ * v + δ * v)) - r * r + r * r * (δ * v + δ * v) := by constructive_ring
        _ = 1 - r * r + r * r * (δ * v + δ * v) := by rw [back]
        _ = _ := by constructive_ring)).mp low
    -- the rest of the way to e^{2v}
    have rest0 : P.nonneg ((1 - δ) * v + (1 - δ) * v) := by
      have one_sub : P.nonneg (1 - δ) := (congrArg P.nonneg (show (BracketConstructiveReal.ofQ (1 - w)) = 1 - δ from BracketConstructiveReal.ofQ_sub 1 w)).mp (ofQ_nonneg (by constructive_linarith))
      exact P.add (P.mul one_sub forward) (P.mul one_sub forward)
    have split : r1 * r1 = r * r * expOfConstructiveReal ((1 - δ) * v + (1 - δ) * v) := by
      rw [← rr, ← expOfConstructiveReal_add]
      rw [← expOfConstructiveReal_add]; congr 1
      show v + v = _
      constructive_ring
    have bigger : P.nonneg (r1 * r1 - r * r) := by
      have rise := P.add (one_add_le_expOfConstructiveReal rest0) rest0
      refine (congrArg P.nonneg ?_).mp (P.mul (P.mul r0 r0) rise)
      rw [split]; constructive_ring
    have top : P.nonneg (2 * v * (r1 * r1) * δ - (r * r - 1)) :=
      (congrArg P.nonneg (by constructive_ring)).mp (P.add (P.mul bigger double0) low')
    have product := bounded_mul hG hδ
    have fits : bounded (r * r - 1) (g * q) := by
      have below : P.nonneg (BracketConstructiveReal.ofQ (g * q) - (r * r - 1)) := (congrArg P.nonneg (by constructive_ring)).mp (P.add product.1 top)
      refine ⟨below, ?_⟩
      exact P.add (ofQ_nonneg (OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0))) up
    refine bounded_mono fits ?_
    have := OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0)
    have := OrderedFieldFacts.mul_nonneg f0 (OrderedFieldFacts.le_of_lt q0)
    have e : (f + g) * q = f * q + g * q := by constructive_ring
    rw [e] at small; constructive_linarith
  · exact bounded_mono (bounded_congr (by rw [S_re]; show _ + -(δ * F.at 0) = _ - _ - weightedArea F (steadyRe V U hV); constructive_ring)
      (bounded_add hre (P.sizeAtMost_neg hdF))) (by rw [halves]; exact OrderedFieldFacts.le_refl)
  · rw [S_im]; exact bounded_mono him (by constructive_linarith)
  · exact (congrArg P.nonneg (by rw [BoxAreas.boxPoint_zero]; rfl)).mp margin

end Moves.Limits.CosineAreaOffLine
