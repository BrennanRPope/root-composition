/-
  The zoom dial: a size for each piece, with dimension as the output
  ==================================================================

  Part of Fused Hyperoperation Algebra (1.0 checklist, item 2). Companion files:
  topics/1__dials/1_5_2__zoom-dial/ (README.md, checks.py, figures). Completes the
  fractal-dials page, which found the circle operation (called mult-add before 1.0) had every dial but zoom.
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports Base only.

  The dial: a piece shrunk by zoom r carries the weight r^s.
  * Pieces side by side add their weights: x(s) = Σ rᵢˢ.
  * Zooming in again and again is a word of pieces; all words of depth n weigh
    x(s)ⁿ in total (`words_weigh`), so all depths together are the
    "any number of times" element 1/(1 − x), the k = −1 end of the repetition
    dial (`word_series`: (1 − x)·Σ_{j<n} xʲ = 1 − xⁿ).
  * Dimension is where that element hits its wall, x(d) = 1 (Moran 1946): at the
    wall every depth weighs exactly 1 (`wall_every_depth`) and the wordPartial sums
    grow without end (`wall_partial`). The five half boxes of the fractal page
    are certified at d = 1/2 (`half_box_walls`).
  * A zoom is a twist: scaling dial values by the natural weight w = r^d turns
    the circle operation into the weighted rule at k = w (`zoom_is_twist`), and two zooms
    in a row multiply (`OrderedFieldFacts.mul_pow`), so zoom 1/2 at dimension β is the size
    dial's doubling weight 2^(−β).
  Complex dimensions (the wobble) are the complex s with x(s) = 1; they are
  computed in checks.py, not proved here.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace ZoomDial

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

section Words
variable {R : Type} [Lean.Grind.CommRing R]

/-- All words of depth n over the pieces (each letter is one piece's weight). -/
def words (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n + 1 => l.flatMap (fun r => (words l n).map (fun w => r :: w))

theorem sumL_flatMap_cons (l : List R) (G : List (List R)) :
    sumL ((l.flatMap (fun r => G.map (fun w => r :: w))).map prodL)
      = sumL l * sumL (G.map prodL) := by
  rw [Moves.list_sum_eq_aggregate (fun l => sumL ((l.flatMap fun r => G.map fun w => r :: w).map prodL)) (fun r => r * sumL (G.map prodL))
    rfl (fun a l => by rw [List.flatMap_cons, List.map_append, sumL_append, sumL_map_cons]) l, aggregate_zero_eq_sumL,
    Moves.sumL_map_mul_right (fun r => r), List.map_id']

/-- **Words weigh x(s)ⁿ.** The words of depth n, each weighing the product of
    its pieces, add up to (Σ pieces)ⁿ. -/
theorem words_weigh (l : List R) (n : Nat) :
    sumL ((words l n).map prodL) = sumL l ^ n := by
  induction n with
  | zero => simp only [words, List.map, sumL, prodL]; constructive_ring
  | succ n ih => simp only [words]; rw [sumL_flatMap_cons, ih, OrderedFieldFacts.pow_add (sumL l) n 1]; constructive_ring

/-- Partial sums of the word series: Σ_{j<n} xʲ. -/
def wordPartial (x : R) : Nat → R
  | 0 => 0
  | n + 1 => wordPartial x n + x ^ n

/-- `wordPartial` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem wordPartial_eq_aggregate (x : R) (n : Nat) : wordPartial x n = (CircleOp.chain 0 ((List.range n).map (fun i => x ^ i))).aggregate :=
  Moves.running_sum_eq_aggregate (wordPartial x) _ rfl (fun _ => rfl) n

/-- **All depths together are the k = −1 element:** (1 − x)·Σ_{j<n} xʲ = 1 − xⁿ. -/
theorem word_series (x : R) (n : Nat) : (1 - x) * wordPartial x n = 1 - x ^ n := by
  have t := Moves.running_sum_telescopes (1 - x) (wordPartial x) (fun n => x ^ n) (fun n => -x ^ n) rfl (fun _ => rfl)
    (fun n => by rw [Semiring.pow_succ]; constructive_ring) n
  rw [Semiring.pow_zero] at t
  calc _ = (1 - x) * wordPartial x n + -1 + 1 := by constructive_ring
    _ = _ := by rw [t]; constructive_ring

/-- **At the wall every depth weighs 1:** if the pieces' weights add to 1, so do
    the words of every depth. -/
theorem wall_every_depth (l : List R) (h : sumL l = 1) (n : Nat) :
    sumL ((words l n).map prodL) = 1 := by
  rw [words_weigh, h, OrderedFieldFacts.one_pow]

end Words

/-- At the wall the partial sums are n: the series never settles. -/
theorem wall_partial (n : Nat) : wordPartial (1 : Int) n = (n : Int) := by
  have t := Moves.running_sum_telescopes 1 (wordPartial (1 : Int)) (fun n => 1 ^ n) (fun n => (n : Int)) rfl (fun _ => rfl)
    (fun n => by rw [OrderedFieldFacts.one_pow, Int.natCast_succ]; constructive_ring) n
  simpa only [Int.one_mul, Int.natCast_zero, Int.add_zero] using t

/-! ## Dimension one half: the walls of the five half boxes -/

/-- The fractal page's sets A to E at s = 1/2: the natural weights √rᵢ add to 1,
    so x(1/2) = 1. (A: two at 1/4; B, C: three at 1/9; D: 9/100 and 49/100;
    E: four at 1/16.) -/
theorem half_box_walls :
    ((1/2 : Moves.Fraction) * (1/2) = 1/4 ∧ sumL [(1/2 : Moves.Fraction), 1/2] = 1) ∧
    ((1/3 : Moves.Fraction) * (1/3) = 1/9 ∧ sumL [(1/3 : Moves.Fraction), 1/3, 1/3] = 1) ∧
    ((3/10 : Moves.Fraction) * (3/10) = 9/100 ∧ (7/10 : Moves.Fraction) * (7/10) = 49/100 ∧ sumL [(3/10 : Moves.Fraction), 7/10] = 1) ∧
    ((1/4 : Moves.Fraction) * (1/4) = 1/16 ∧ sumL [(1/4 : Moves.Fraction), 1/4, 1/4, 1/4] = 1) := by
  decide +kernel

/-- Uneven set D at depth 3: the eight words still weigh exactly 1. -/
theorem uneven_depth_three : sumL ((words [(3/10 : Moves.Fraction), 7/10] 3).map prodL) = 1 := by
  decide +kernel

/-! ## A zoom is a twist -/

section Twist
variable {R : Type} [Lean.Grind.CommRing R]

/-- **Zoom is twist.** Shrinking two dial values by the natural weight w = r^d and
    combining by the circle operation is the twisted circle operation at k = w, scaled by w. -/
theorem zoom_is_twist (w t u : R) : circ (w * t) (w * u) = w * circK w t u :=
  (circK_scale w t u).symm

-- `zoom_compose` (zooms compose by multiplying: zoom r₁ then r₂ weighs (r₁r₂)ⁿ = r₁ⁿr₂ⁿ, n a whole-number exponent;
-- checks.py covers real s): same statement as `OrderedFieldFacts.mul_pow`, kept there (one proof per fact, Dec 26, 2026).

/-- Zoom 1/2 in dimension β (whole β) weighs (1/2)^β, the size dial's 2^(−β). -/
theorem halving_weight (β : Nat) : ((1 : Moves.Fraction) / 2) ^ β * 2 ^ β = 1 := by
  induction β with
  | zero => decide +kernel
  | succ b ih => rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]; constructive_linarith

end Twist

end ZoomDial
