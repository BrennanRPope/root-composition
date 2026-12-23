/-
# The integral: area under a curve (9.2.5.4.14)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_14__integral/

  Brennan (Dec 13, 2026, call): "In my own words, I want to work on putting integrals and gamma in the root
  composition language." Typed the same day: "Yes build those 5 steps". This is step 1 of 5: the integral itself.

  The picture: cut [a, b] into 1, 2, 4, 8, ... equal boxes and add up box width times the curve's height at each
  box's left edge (the left sum). If the curve's slope is at most L, the curve can't drift more than L times a box
  width inside a box, so the true area sits within L·(b − a)·w/2 of the left sum, w the box width. Halving the
  boxes halves that error bar, so the brackets close in on one number: the area (`areaUnder`).

  To get an exact value, use a curve F that climbs like f (the move `yield_area_equal_by_antiderivative_of_fraction_curve`): over
  every box, F's rise is the box's left-sum term up to a square of the width, and the rises add up to F b − F a.
  First checks: the area under x from 0 to 1 is 1/2 and under x² is 1/3.

  Known math: all of it (Riemann sums, Newton and Leibniz). Ours: the route, an area built as a number by brackets
  of fractions in core Lean with no real-number type, and slope bounds in place of continuity. Mathlib has
  `intervalIntegral` and `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the reals. The discrete form by the
  operation is `ftc` on page 7.2.1. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerRecord

namespace Moves.Limits.Integral

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **Slope bound.** Plain words: between any two points of [a, b], f changes by at most L times the distance.
    Formal: for a ≤ x ≤ y ≤ b, |f y − f x| ≤ L (y − x) (Lipschitz with constant L). -/
def SlopeBound (f : α → α) (a b L : α) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ L * (y - x) ∧ f x - f y ≤ L * (y - x)

/-- **Box width at step n.** Plain words: [a, b] cut into 2ⁿ equal boxes; each is this wide.
    Formal: (b − a)/2ⁿ, by halving. -/
def boxWidth (a b : α) : Nat → α
  | 0 => b - a
  | n + 1 => boxWidth a b n / 2

/-- **Number of boxes at step n.** Plain words: 1, 2, 4, 8, ... Formal: 2ⁿ. -/
def boxCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * boxCount n

theorem boxWidth_mul_count (a b : α) : ∀ n, boxWidth a b n * (boxCount n : α) = b - a
  | 0 => by simp only [boxWidth, boxCount, Semiring.natCast_one]; constructive_ring
  | n + 1 => by
    have ih := boxWidth_mul_count a b n
    simp only [boxWidth, boxCount]
    have c : ((2 * boxCount n : Nat) : α) = 2 * (boxCount n : α) := by
      rw [OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast 2]
    rw [c]; constructive_linarith

theorem boxWidth_nonneg {a b : α} (hab : a ≤ b) : ∀ n, 0 ≤ boxWidth a b n
  | 0 => by simp only [boxWidth]; constructive_linarith
  | n + 1 => by have := boxWidth_nonneg hab n; simp only [boxWidth]; (first | constructive_ring | constructive_linarith)

theorem boxWidth_anti {a b : α} (hab : a ≤ b) {n m : Nat} (h : n ≤ m) : boxWidth a b m ≤ boxWidth a b n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact OrderedFieldFacts.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · have := ih (by constructive_linarith); have := boxWidth_nonneg hab m; simp only [boxWidth]; (first | constructive_ring | constructive_linarith)
    · have : n = m + 1 := by constructive_linarith
      subst this; exact OrderedFieldFacts.le_refl

/-- **Left edge of box k at step n.** Plain words: start at a and step k box widths. Formal: a + k (b − a)/2ⁿ. -/
def boxPoint (a b : α) (n k : Nat) : α := a + (k : α) * boxWidth a b n

/-- **Left sum at step n.** Plain words: add up width times height at each box's left edge.
    Formal: Σ_{k < 2ⁿ} w · f (a + k w), w = (b − a)/2ⁿ (a Riemann sum). -/
def leftSum (f : α → α) (a b : α) (n : Nat) : α :=
  rsum (fun k => boxWidth a b n * f (boxPoint a b n k)) (boxCount n)

/-- Summing 2M terms is summing M neighbouring pairs. -/
theorem rsum_pairs (g : Nat → α) : ∀ M, rsum g (2 * M) = rsum (fun k => g (2 * k) + g (2 * k + 1)) M
  | 0 => rfl
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_pairs g M]; (first | constructive_ring | constructive_linarith)

/-- Adding the same c, m times, gives m · c. -/
theorem rsum_const (c : α) : ∀ m, rsum (fun _ => c) m = (m : α) * c
  | 0 => by simp only [rsum, Semiring.natCast_zero]; constructive_ring
  | m + 1 => by
    simp only [rsum]; rw [rsum_const c m, OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Inside the interval: the k-th box, k < count, runs from boxPoint k to boxPoint k + width, inside [a, b]. -/
theorem box_inside {a b : α} (hab : a ≤ b) (n : Nat) {k : Nat} (hk : k < boxCount n) :
    a ≤ boxPoint a b n k ∧ boxPoint a b n k + boxWidth a b n ≤ b := by
  have hw := boxWidth_nonneg hab n
  have hc := boxWidth_mul_count a b n
  have hk1 : ((k : α) + 1) ≤ (boxCount n : α) := by
    have : k + 1 ≤ boxCount n := hk
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) this
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one] at this; exact this
  have hk0 : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg
  have m1 : ((k : α) + 1) * boxWidth a b n ≤ (boxCount n : α) * boxWidth a b n :=
    yield_product_monotone_in_one_input .weak .first hk1 hw
  have m2 : 0 ≤ (k : α) * boxWidth a b n := yield_product_keeps_sign_above_zero .weak hk0 hw
  unfold boxPoint
  constructor <;> (first | constructive_ring | constructive_linarith)


/-- The left sum at twice as many boxes: each box splits into its two halves. -/
theorem leftSum_succ (f : α → α) (a b : α) (n : Nat) :
    leftSum f a b (n + 1) = rsum (fun k => boxWidth a b n / 2 * f (boxPoint a b n k) +
      boxWidth a b n / 2 * f (boxPoint a b n k + boxWidth a b n / 2)) (boxCount n) := by
  unfold leftSum
  simp only [boxCount]
  rw [rsum_pairs]
  apply rsum_congr
  intro k _
  simp only [boxPoint, boxWidth]
  have c1 : ((2 * k : Nat) : α) = 2 * (k : α) := by
    rw [OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast 2]
  have c2 : ((2 * k + 1 : Nat) : α) = 2 * (k : α) + 1 := by
    rw [OrderedFieldFacts.natCast_add, c1, Semiring.natCast_one]
  have e1 : a + 2 * (k : α) * (boxWidth a b n / 2) = a + (k : α) * boxWidth a b n := by constructive_linarith
  have e2 : a + (2 * (k : α) + 1) * (boxWidth a b n / 2) = a + (k : α) * boxWidth a b n + boxWidth a b n / 2 := by
    constructive_linarith
  rw [c2, c1, e1, e2]

/-- **Halving the boxes moves the left sum by at most L·(b − a)·w/4**, w the old box width. -/
theorem leftSum_succ_close {f : α → α} {a b L : α} (hab : a ≤ b) (hf : SlopeBound f a b L)
    (n : Nat) :
    leftSum f a b (n + 1) - leftSum f a b n ≤ L * (b - a) * boxWidth a b n / 4 ∧
    leftSum f a b n - leftSum f a b (n + 1) ≤ L * (b - a) * boxWidth a b n / 4 := by
  have hw := boxWidth_nonneg hab n
  have hc := boxWidth_mul_count a b n
  have hd : leftSum f a b (n + 1) - leftSum f a b n =
      rsum (fun k => (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k))) (boxCount n) := by
    rw [leftSum_succ]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; (first | constructive_ring | constructive_linarith)
  have hterm : ∀ k, k < boxCount n →
      (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k)) ≤ L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2) ∧
      -(L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) ≤ (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab n hk
    have hw2 : (0 : α) ≤ (boxWidth a b n) / 2 := by (first | constructive_ring | constructive_linarith)
    obtain ⟨s1, s2⟩ := hf (boxPoint a b n k) (boxPoint a b n k + (boxWidth a b n) / 2) h1 (by (first | constructive_ring | constructive_linarith)) (by (first | constructive_ring | constructive_linarith))
    have m1 : (boxWidth a b n) / 2 * (f (boxPoint a b n k + (boxWidth a b n) / 2) - f (boxPoint a b n k)) ≤
        (boxWidth a b n) / 2 * (L * (boxPoint a b n k + (boxWidth a b n) / 2 - boxPoint a b n k)) :=
      yield_product_monotone_in_one_input .weak .second s1 hw2
    have m2 : (boxWidth a b n) / 2 * (f (boxPoint a b n k) - f (boxPoint a b n k + (boxWidth a b n) / 2)) ≤
        (boxWidth a b n) / 2 * (L * (boxPoint a b n k + (boxWidth a b n) / 2 - boxPoint a b n k)) :=
      yield_product_monotone_in_one_input .weak .second s2 hw2
    constructor <;> (first | constructive_ring | constructive_linarith)
  have u := rsum_le _ (fun _ => L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) (boxCount n) (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2))) _ (boxCount n) (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount n : α) * (L * ((boxWidth a b n) / 2) * ((boxWidth a b n) / 2)) = L * (b - a) * (boxWidth a b n) / 4 := by
    rw [← hc]; (first | constructive_ring | constructive_linarith)
  constructor <;> (first | constructive_ring | constructive_linarith)

/-- **Error bar at step n.** Plain words: how far the true area can be from the left sum, since the curve drifts at
    most L times a box width inside a box. Formal: L (b − a) w/2, w the box width. -/
def errBar (a b L : α) (n : Nat) : α := L * (b - a) * boxWidth a b n / 2

/-- The error bar is never negative. -/
theorem errBar_nonneg {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L) (n : Nat) : 0 ≤ errBar a b L n := by
  have := boxWidth_nonneg hab n
  have h1 : 0 ≤ L * (b - a) := yield_product_keeps_sign_above_zero .weak hL (show (0 : α) ≤ b - a by (first | constructive_ring | constructive_linarith))
  have h2 : 0 ≤ L * (b - a) * boxWidth a b n := yield_product_keeps_sign_above_zero .weak h1 this
  unfold errBar; (first | constructive_ring | constructive_linarith)

/-- **The area under f from a to b.** Plain words: the number the left sums close in on, as the boxes halve.
    Formal: for f with slope bound L on [a, b], the bracket whose step-n ends are the left sum over 2ⁿ boxes minus
    and plus L (b − a) w/2; it is ∫_a^b f (the Riemann integral). -/
def areaUnder (f : α → α) (a b L : α) (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L) : Bracket α where
  lo n := leftSum f a b n - errBar a b L n
  hi n := leftSum f a b n + errBar a b L n
  lo_le_hi n := by have := errBar_nonneg hab hL n; (first | constructive_ring | constructive_linarith)
  lo_up n := by
    have := (leftSum_succ_close hab hf n).2
    simp only [errBar, boxWidth]; (first | constructive_ring | constructive_linarith)
  hi_down n := by
    have := (leftSum_succ_close hab hf n).1
    simp only [errBar, boxWidth]; (first | constructive_ring | constructive_linarith)
  narrows ε hε := by
    have hhalf : ∀ j, L * (b - a) * boxWidth a b (j + 1) * 2 ≤ L * (b - a) * boxWidth a b j := by
      intro j; simp only [boxWidth]; (first | constructive_ring | constructive_linarith)
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => L * (b - a) * boxWidth a b j) hhalf ε hε
    exact ⟨n, by simp only [errBar]; (first | constructive_ring | constructive_linarith)⟩

/-- Every later left sum sits inside the area's step-n bracket. -/
theorem leftSum_holds {f : α → α} {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L)
    {n m : Nat} (h : n ≤ m) : (areaUnder f a b L hab hL hf).Holds n (leftSum f a b m) := by
  have h1 : leftSum f a b n - errBar a b L n ≤ leftSum f a b m - errBar a b L m :=
    (areaUnder f a b L hab hL hf).lo_mono h
  have h2 : leftSum f a b m + errBar a b L m ≤ leftSum f a b n + errBar a b L n :=
    (areaUnder f a b L hab hL hf).hi_anti h
  have := errBar_nonneg hab hL m
  show leftSum f a b n - errBar a b L n ≤ leftSum f a b m ∧ leftSum f a b m ≤ leftSum f a b n + errBar a b L n
  constructor <;> constructive_linarith


/-- **The fraction-curve setting of yield area equal by antiderivative** (one antiderivative F for one fraction curve;
    the move itself, for curves whose heights are numbers, is `NumberCurves.yield_area_equal_by_antiderivative`)
    (Brennan's move review, Dec 14, 2026: "Merge them").

    Plain words: if F climbs like f, so that over any short stretch F's rise is f's height times the length up to
    a square of the length, then the area under f from a to b is F's whole rise, F(b) − F(a).

    Formal: for f with slope bound L on [a, b] and F with |F y − F x − f x · (y − x)| ≤ M (y − x)² for
    a ≤ x ≤ y ≤ b, returns areaUnder f a b ≈ F b − F a.

    Familiar name: the fundamental theorem of calculus (second part, Newton and Leibniz); the discrete form by the
    operation is `ftc` on page 7.2.1. Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

    Example: `area_under_sq_from_zero_to_one` (F = x³/3). -/
theorem yield_area_equal_by_antiderivative_of_fraction_curve {f : α → α} {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : SlopeBound f a b L) (F : α → α) {M : α} (hM : 0 ≤ M)
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x)) :
    areaUnder f a b L hab hL hf ≈ ofRat (F b - F a) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hhalf : ∀ j, M * (b - a) * boxWidth a b (j + 1) * 2 ≤ M * (b - a) * boxWidth a b j := by
    intro j; simp only [boxWidth]; (first | constructive_ring | constructive_linarith)
  obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => M * (b - a) * boxWidth a b j) hhalf ε hε
  refine ⟨leftSum f a b (n + m0), F b - F a, leftSum_holds hab hL hf (by constructive_linarith), ofRat_holds _ _, ?_⟩
  -- the gap between the left sum and F's rise, box by box
  have hw := boxWidth_nonneg hab (n + m0)
  have hc := boxWidth_mul_count a b (n + m0)
  have hwm := boxWidth_anti hab (show m0 ≤ n + m0 by constructive_linarith)
  have hrise : F b - F a = rsum (fun k => F (boxPoint a b (n + m0) (k + 1)) - F (boxPoint a b (n + m0) k))
      (boxCount (n + m0)) := by
    have hcb : (boxCount (n + m0) : α) * boxWidth a b (n + m0) = b - a := by
      rw [← hc]; constructive_ring
    rw [rsum_telescope (fun k => F (boxPoint a b (n + m0) k))]
    simp only [boxPoint]
    rw [hcb, Semiring.natCast_zero, show a + (b - a) = b by constructive_ring,
      show a + 0 * boxWidth a b (n + m0) = a by constructive_ring]
  have hgap : F b - F a - leftSum f a b (n + m0) = rsum (fun k => F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) -
      F (boxPoint a b (n + m0) k) - f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0)) (boxCount (n + m0)) := by
    rw [hrise]; unfold leftSum; rw [← rsum_sub]
    apply rsum_congr; intro k _; simp only [boxPoint]
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one, show a + ((k : α) + 1) * boxWidth a b (n + m0) =
      a + (k : α) * boxWidth a b (n + m0) + boxWidth a b (n + m0) by constructive_ring]
    constructive_ring
  have hterm : ∀ k, k < boxCount (n + m0) →
      F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) - F (boxPoint a b (n + m0) k) -
        f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0) ≤ M * boxWidth a b (n + m0) * boxWidth a b (n + m0) ∧
      -(M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) ≤ F (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) -
        F (boxPoint a b (n + m0) k) - f (boxPoint a b (n + m0) k) * boxWidth a b (n + m0) := by
    intro k hk
    obtain ⟨h1, h2⟩ := box_inside hab (n + m0) hk
    have := hF (boxPoint a b (n + m0) k) (boxPoint a b (n + m0) k + boxWidth a b (n + m0)) h1 (by (first | constructive_ring | constructive_linarith)) h2
    simp only [show ∀ u v : α, u + v - u = v from fun u v => by (first | constructive_ring | constructive_linarith)] at this
    exact this
  have u := rsum_le _ (fun _ => M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) _ (fun k hk => (hterm k hk).1)
  have l := rsum_le (fun _ => -(M * boxWidth a b (n + m0) * boxWidth a b (n + m0))) _ _ (fun k hk => (hterm k hk).2)
  rw [rsum_const] at u l
  have e : (boxCount (n + m0) : α) * (M * boxWidth a b (n + m0) * boxWidth a b (n + m0)) =
      M * (b - a) * boxWidth a b (n + m0) := by rw [← hc]; (first | constructive_ring | constructive_linarith)
  have hMba : 0 ≤ M * (b - a) := yield_product_keeps_sign_above_zero .weak hM (show (0 : α) ≤ b - a by (first | constructive_ring | constructive_linarith))
  have hmono : M * (b - a) * boxWidth a b (n + m0) ≤ M * (b - a) * boxWidth a b m0 :=
    yield_product_monotone_in_one_input .weak .second hwm hMba
  constructor <;> (first | constructive_ring | constructive_linarith)

/-! ## First checks -/

/-- x has slope at most 1 on [0, 1], in any ordered field (our fractions of page 9.2.5.7 below). -/
theorem slope_x_zero_one : SlopeBound (fun x : α => x) 0 1 1 := by
  intro x y _ hxy _; constructor <;> constructive_linarith

/-- x² has slope at most 2 on [0, 1], in any ordered field. -/
theorem slope_sq_zero_one : SlopeBound (fun x : α => x * x) 0 1 2 := by
  intro x y hx hxy hy
  have hd : (0 : α) ≤ y - x := by constructive_linarith
  have hs : x + y ≤ 2 := by constructive_linarith
  have m : (y - x) * (x + y) ≤ (y - x) * 2 := yield_product_monotone_in_one_input .weak .second hs hd
  have p : 0 ≤ (y - x) * (x + y) :=
    yield_product_keeps_sign_above_zero .weak hd (show (0 : α) ≤ x + y by constructive_linarith)
  have e : y * y - x * x = (y - x) * (x + y) := by constructive_ring
  have e2 : (y - x) * 2 = 2 * (y - x) := by constructive_ring
  show y * y - x * x ≤ 2 * (y - x) ∧ x * x - y * y ≤ 2 * (y - x)
  constructor <;> constructive_linarith

/-- **A staircase up the diagonal fills the unit square**: the boxes under it, as many beside it, and one small square per
    step. So twice the left sum of the curve x, plus one box width, is 1, exactly, at every step n. Read off
    `Layers.areas_beside_chainThroughCorners_fill_rectangle` (page 9.2.5.9.1). -/
theorem two_leftSum_x_add_boxWidth (n : Nat) :
    2 * leftSum (fun x : α => x) 0 1 n + boxWidth (0 : α) 1 n = 1 := by
  have hc := boxWidth_mul_count (0 : α) 1 n
  have f := Layers.areas_beside_chainThroughCorners_fill_rectangle
    (fun t (_ : Unit) => (t : α) * boxWidth (0 : α) 1 n) () () (boxCount n)
  have under : ∀ k, k < boxCount n → ((k : α) * boxWidth (0 : α) 1 n - ((0 : Nat) : α) * boxWidth 0 1 n)
      * (((k + 1 : Nat) : α) * boxWidth 0 1 n - (k : α) * boxWidth 0 1 n) = boxWidth 0 1 n * boxPoint 0 1 n k := fun k _ => by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one, Semiring.natCast_zero]; unfold boxPoint; constructive_ring
  have corner : ∀ k, k < boxCount n → (((k + 1 : Nat) : α) * boxWidth (0 : α) 1 n - (k : α) * boxWidth 0 1 n)
      * (((k + 1 : Nat) : α) * boxWidth 0 1 n - (k : α) * boxWidth 0 1 n) = boxWidth 0 1 n * boxWidth 0 1 n := fun k _ => by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring
  rw [rsum_congr _ under, rsum_congr _ corner, rsum_const, Semiring.natCast_zero] at f
  have s : leftSum (fun x : α => x) 0 1 n = rsum (fun k => boxWidth (0 : α) 1 n * boxPoint 0 1 n k) (boxCount n) := rfl
  rw [← s] at f
  generalize leftSum (fun x : α => x) 0 1 n = s at f ⊢
  generalize boxWidth (0 : α) 1 n = w at hc f ⊢
  generalize ((boxCount n : Nat) : α) = N at hc f ⊢
  calc 2 * s + w = s + s + N * (w * w) + w * (1 - w * N) := by constructive_ring
    _ = (w * N) * (w * N) + w * (1 - w * N) := by rw [f]; constructive_ring
    _ = 1 := by rw [hc]; constructive_ring

end Generic

/-- **The area under x from 0 to 1 is 1/2.** The staircase's boxes are half of the square, less half a box width, and the
    width halves away. No antiderivative is guessed. -/
theorem area_under_x_from_zero_to_one :
    areaUnder (fun x : Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) slope_x_zero_one ≈ ofRat (1 / 2 : Fraction) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨m, hm⟩ := halving_to_zero (boxWidth (0 : Fraction) 1) (fun j => by simp only [boxWidth]; constructive_linarith) ε hε
  have hw := boxWidth_anti (a := (0 : Fraction)) (b := 1) (by decide +kernel) (show m ≤ n + m from Nat.le_add_left m n)
  have h0 := boxWidth_nonneg (a := (0 : Fraction)) (b := 1) (by decide +kernel) (n + m)
  have f := two_leftSum_x_add_boxWidth (α := Fraction) (n + m)
  exact ⟨leftSum (fun x : Fraction => x) 0 1 (n + m), 1 / 2, leftSum_holds _ _ _ (Nat.le_add_right n m), ofRat_holds _ _,
    by constructive_linarith, by constructive_linarith⟩

/-- **The area under x² from 0 to 1 is 1/3.** -/
theorem area_under_sq_from_zero_to_one :
    areaUnder (fun x : Fraction => x * x) 0 1 2 (by decide +kernel) (by decide +kernel) slope_sq_zero_one ≈ ofRat (1 / 3 : Fraction) := by
  have h := yield_area_equal_by_antiderivative_of_fraction_curve (by decide +kernel) (by decide +kernel) (slope_sq_zero_one (α := Fraction)) (fun x => x * x * x / 3)
    (M := 1) (by decide +kernel) (by
      intro x y hx hxy hy
      have hd : (0 : Fraction) ≤ y - x := by constructive_linarith
      have hsq : 0 ≤ (y - x) * (y - x) := yield_product_keeps_sign_above_zero .weak hd hd
      have hr : y + 2 * x ≤ 3 := by constructive_linarith
      have m : (y - x) * (y - x) * (y + 2 * x) ≤ (y - x) * (y - x) * 3 :=
        yield_product_monotone_in_one_input .weak .second hr hsq
      have p : 0 ≤ (y - x) * (y - x) * (y + 2 * x) :=
        yield_product_keeps_sign_above_zero .weak hsq (show (0 : Fraction) ≤ y + 2 * x by constructive_linarith)
      have d : y * y * y / 3 - x * x * x / 3 - x * x * (y - x) - (y - x) * (y - x) * (y + 2 * x) / 3 =
          (3 * 3⁻¹ - 1) * (x * x * y - x * x * x) := by
        simp only [OrderedFieldFacts.div_def]; constructive_ring
      rw [OrderedFieldFacts.mul_inv_cancel (3 : Fraction) (by decide +kernel)] at d
      have z : (1 - 1 : Fraction) * (x * x * y - x * x * x) = 0 := by constructive_ring
      have hR : (y - x) * (y - x) * (y + 2 * x) / 3 * 3 = (y - x) * (y - x) * (y + 2 * x) :=
        OrderedFieldFacts.div_mul_cancel (by decide +kernel)
      have e1 : 1 * (y - x) * (y - x) = (y - x) * (y - x) := by constructive_ring
      have e3 : (y - x) * (y - x) * 3 = 3 * ((y - x) * (y - x)) := by constructive_ring
      show y * y * y / 3 - x * x * x / 3 - x * x * (y - x) ≤ 1 * (y - x) * (y - x) ∧
        -(1 * (y - x) * (y - x)) ≤ y * y * y / 3 - x * x * x / 3 - x * x * (y - x)
      constructor <;> constructive_linarith)
  exact equal_trans h (by
    have : (fun x : Fraction => x * x * x / 3) 1 - (fun x : Fraction => x * x * x / 3) 0 = 1 / 3 := by decide +kernel
    rw [this]; exact equal_refl _)

end Moves.Limits.Integral
