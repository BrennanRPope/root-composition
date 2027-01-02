/-
# Area by substitution, and the angle area from 0 to 1 is π/4 (9.2.5.4.36)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_36__area-by-substitution/

  The route to Γ(1/2)² = π, step 2 of 5: the area under 1/(1 + s²) from 0 to 1
  is π/4.

  The picture: bend the s-line by a map g, so a short piece [u, u + w] lands on [g u, g(u + w)], about g'(u)·w long.
  The area over the bent pieces, height f(g u) times length g'(u)·w, adds up to the area under f(g u)·g'(u) over
  the straight line (the move yield equal area by substitution). For the angle rate 1/(1 + s²) and the turn
  g(u) = (u + c)/(1 − c·u) (adding the angle of 1 + ic), f(g u)·g'(u) is 1/(1 + u²) again, exactly: turning keeps
  the angle area. Three turns give Machin's identity on areas, A(1) + A(1/239) = 4·A(1/5), and with step 1
  (A(x) = Gregory's sum) that is π/4, Machin's own brackets for π.

  Known math: integration by substitution (Leibniz); arctan addition; Machin 1706. Mathlib:
  `intervalIntegral.integral_comp_mul_deriv`, `Real.arctan_add`. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_35__AngleArea
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas
import FusedAlgebra.Foundations.Lean_9_2_5_4_32__ExpOfLog

namespace Moves.Limits.AreaBySubstitution

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.ArctanAngle
open Moves.Limits.AngleArea PiCircle Moves Moves.Limits.PiNumber CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.BoxAreas Moves.Limits.GammaFractions

/-! ## Areas near a box sum over uneven boxes -/

section AreaGeneric
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast

/-- The area does not depend on how its ends are written. -/
theorem area_ends_congr {f : α → α} {a a' b b' L : α} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (hL : 0 ≤ L) (hf : SlopeBound f a b L) (hf' : SlopeBound f a' b' L) :
    areaUnder f a b L hab hL hf = areaUnder f a' b' L hab' hL hf' := by
  subst ha hb; rfl

/-- One box: the area over [x, y] is f(x)·(y − x) up to L(y − x)²/2, at every step. -/
theorem area_near_one_box {f : α → α} {x y L : α} (hxy : x ≤ y) (hL : 0 ≤ L) (hf : SlopeBound f x y L) :
    ofRat (f x * (y - x) - L * (y - x) * (y - x) / 2) ≤ areaUnder f x y L hxy hL hf ∧
      areaUnder f x y L hxy hL hf ≤ ofRat (f x * (y - x) + L * (y - x) * (y - x) / 2) := by
  have e0 : leftSum f x y 0 = f x * (y - x) := by
    simp only [leftSum, boxCount, boxPoint, boxWidth, rsum]
    rw [Lean.Grind.Semiring.natCast_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.add_zero]; constructive_ring
  have eb : errBar x y L 0 = L * (y - x) * (y - x) / 2 := rfl
  constructor
  · intro n
    have h1 := (areaUnder f x y L hxy hL hf).lo_mono (Nat.zero_le n)
    have h2 := (areaUnder f x y L hxy hL hf).lo_le_hi n
    simp only [areaUnder, ofRat] at h1 h2 ⊢
    rw [e0, eb] at h1; constructive_linarith
  · intro n
    have h1 := (areaUnder f x y L hxy hL hf).hi_anti (Nat.zero_le n)
    have h2 := (areaUnder f x y L hxy hL hf).lo_le_hi n
    simp only [areaUnder, ofRat] at h1 h2 ⊢
    rw [e0, eb] at h1; constructive_linarith

/-- The sum of heights times lengths over uneven boxes v₀ ≤ v₁ ≤ …. -/
def unevenSum (f : α → α) (v : Nat → α) (k : Nat) : α := rsum (fun j => f (v j) * (v (j + 1) - v j)) k

/-- Its error budget: L/2 times the sum of squared box lengths. -/
def unevenErr (L : α) (v : Nat → α) (k : Nat) : α := rsum (fun j => L * (v (j + 1) - v j) * (v (j + 1) - v j) / 2) k

theorem chain_le {v : Nat → α} {K : Nat} (hv : ∀ j, j < K → v j ≤ v (j + 1)) :
    ∀ k, k ≤ K → v 0 ≤ v k ∧ v k ≤ v K := by
  have up : ∀ k, k ≤ K → v 0 ≤ v k := by
    intro k; induction k with
    | zero => intro _; exact OrderedFieldFacts.le_refl
    | succ k ih => intro hk; exact OrderedFieldFacts.le_trans (ih (by constructive_linarith)) (hv k (by constructive_linarith))
  have down : ∀ d k, k + d = K → v k ≤ v K := by
    intro d; induction d with
    | zero => intro k hk; rw [show k = K by constructive_linarith]; exact OrderedFieldFacts.le_refl
    | succ d ih => intro k hk; exact OrderedFieldFacts.le_trans (hv k (by constructive_linarith)) (ih (k + 1) (by constructive_linarith))
  intro k hk; exact ⟨up k hk, down (K - k) k (by constructive_linarith)⟩

end AreaGeneric

section AreaGeneric2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- **Uneven boxes.** The area over [v₀, v_k] is the uneven box sum up to the error budget. -/
theorem area_near_uneven_sum {f : α → α} {v : Nat → α} {L : α} {K : Nat} (hL : 0 ≤ L)
    (hv : ∀ j, j < K → v j ≤ v (j + 1)) :
    ∀ k, k ≤ K → ∀ (hk : v 0 ≤ v k) (hf : SlopeBound f (v 0) (v k) L),
      ofRat (unevenSum f v k - unevenErr L v k) ≤ areaUnder f (v 0) (v k) L hk hL hf ∧
        areaUnder f (v 0) (v k) L hk hL hf ≤ ofRat (unevenSum f v k + unevenErr L v k) := by
  intro k
  induction k with
  | zero =>
    intro _ hk hf
    have := area_near_one_box (f := f) (x := v 0) (y := v 0) hk hL hf
    simp only [unevenSum, unevenErr, rsum]
    have e1 : f (v 0) * (v 0 - v 0) - L * (v 0 - v 0) * (v 0 - v 0) / 2 = 0 - 0 := by constructive_linarith
    have e2 : f (v 0) * (v 0 - v 0) + L * (v 0 - v 0) * (v 0 - v 0) / 2 = 0 + 0 := by constructive_linarith
    rw [e1, e2] at this; exact this
  | succ k ih =>
    intro hK hk hf
    have h0k := (chain_le hv k (by constructive_linarith)).1
    have hkk := hv k (by constructive_linarith)
    have split := yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve h0k hkk hL hf
    obtain ⟨i1, i2⟩ := ih (by constructive_linarith) h0k (slopeBound_left hf hkk)
    obtain ⟨b1, b2⟩ := area_near_one_box (f := f) hkk hL (slopeBound_right hf h0k)
    have eS : unevenSum f v (k + 1) = unevenSum f v k + f (v k) * (v (k + 1) - v k) := rfl
    have eE : unevenErr L v (k + 1) = unevenErr L v k + L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2 := rfl
    constructor
    · have s1 := add_le_add i1 b1
      have s0 := (add_ofRat (unevenSum f v k - unevenErr L v k)
        (f (v k) * (v (k + 1) - v k) - L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2)).2
      have := le_trans s0 s1
      have := le_of_equal_le (equal_refl _) (equal_symm split) this
      rw [eS, eE]
      have e : unevenSum f v k + f (v k) * (v (k + 1) - v k) - (unevenErr L v k + L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2) =
          unevenSum f v k - unevenErr L v k + (f (v k) * (v (k + 1) - v k) - L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2) := by constructive_linarith
      rw [e]; exact this
    · have s1 := add_le_add i2 b2
      have s0 := (add_ofRat (unevenSum f v k + unevenErr L v k)
        (f (v k) * (v (k + 1) - v k) + L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2)).1
      have := le_trans s1 s0
      have := le_of_equal_le (equal_symm split) (equal_refl _) this
      rw [eS, eE]
      have e : unevenSum f v k + f (v k) * (v (k + 1) - v k) + (unevenErr L v k + L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2) =
          unevenSum f v k + unevenErr L v k + (f (v k) * (v (k + 1) - v k) + L * (v (k + 1) - v k) * (v (k + 1) - v k) / 2) := by constructive_linarith
      rw [e]; exact this

end AreaGeneric2

/-! ## Area by substitution -/

-- `le_of_le_add_every_pos`: same statement as `Moves.Limits.ExpOfLog.le_of_le_add_every`, kept there (one proof per fact, Dec 17, 2026).

section Substitution
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast
variable {f g g' h : α → α} {a b L Lh B G M : α}

/-- One step of the substitution: at step m the area of f over [g a, g b] is h's left sum up to C·w. -/
theorem substitution_near (hab : a ≤ b) (hga : g a ≤ g b) (hL : 0 ≤ L)
    (hrise : ∀ x y, a ≤ x → x ≤ y → y ≤ b → 0 ≤ g y - g x ∧ g y - g x ≤ G * (y - x))
    (htaylor : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      g y - g x - g' x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ g y - g x - g' x * (y - x))
    (hbound : ∀ u, a ≤ u → u ≤ b → -B ≤ f (g u) ∧ f (g u) ≤ B)
    (hh : ∀ u, a ≤ u → u ≤ b → h u = f (g u) * g' u)
    (hf : SlopeBound f (g a) (g b) L) (m : Nat) :
    ofRat (leftSum h a b m - (B * M * (b - a) + L * G * (g b - g a) / 2) * boxWidth a b m) ≤
        areaUnder f (g a) (g b) L hga hL hf ∧
      areaUnder f (g a) (g b) L hga hL hf ≤
        ofRat (leftSum h a b m + (B * M * (b - a) + L * G * (g b - g a) / 2) * boxWidth a b m) := by
  let w := boxWidth a b m
  let K := boxCount m
  let v : Nat → α := fun j => g (boxPoint a b m j)
  have hw : 0 ≤ w := boxWidth_nonneg hab m
  have hKw : w * (K : α) = b - a := boxWidth_mul_count a b m
  have hin : ∀ j, j < K → a ≤ boxPoint a b m j ∧ boxPoint a b m j + w ≤ b := fun j hj => box_inside hab m hj
  have hstep : ∀ j, j < K → 0 ≤ v (j + 1) - v j ∧ v (j + 1) - v j ≤ G * w := by
    intro j hj
    obtain ⟨h1, h2⟩ := hin j hj
    have := hrise (boxPoint a b m j) (boxPoint a b m j + w) h1 (by constructive_linarith) h2
    simp only [v, boxPoint_succ]
    simp only [show ∀ u z : α, u + z - u = z from fun u z => by constructive_linarith] at this
    exact this
  have hv : ∀ j, j < K → v j ≤ v (j + 1) := fun j hj => by have := (hstep j hj).1; constructive_linarith
  have e0 : v 0 = g a := by
    show g (a + ((0 : Nat) : α) * boxWidth a b m) = g a
    rw [Lean.Grind.Semiring.natCast_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.add_zero]
  have eK : v K = g b := by simp only [v, K, boxPoint_count]
  have h0K : v 0 ≤ v K := by rw [e0, eK]; exact hga
  have hfv : SlopeBound f (v 0) (v K) L := by rw [e0, eK]; exact hf
  obtain ⟨s1, s2⟩ := area_near_uneven_sum (f := f) hL hv K (Nat.le_refl K) h0K hfv
  rw [area_ends_congr e0 eK h0K hga hL hfv hf] at s1 s2
  -- the uneven sum against h's left sum
  have hdiff : unevenSum f v K - leftSum h a b m =
      rsum (fun j => f (v j) * (v (j + 1) - v j) - w * h (boxPoint a b m j)) K := by
    unfold unevenSum leftSum; rw [rsum_sub]
  have hterm : ∀ j, j < K → f (v j) * (v (j + 1) - v j) - w * h (boxPoint a b m j) ≤ B * (M * w * w) ∧
      -(B * (M * w * w)) ≤ f (v j) * (v (j + 1) - v j) - w * h (boxPoint a b m j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hin j hj
    have ht := htaylor (boxPoint a b m j) (boxPoint a b m j + w) h1 (by constructive_linarith) h2
    simp only [show ∀ u z : α, u + z - u = z from fun u z => by constructive_linarith] at ht
    have hb := hbound (boxPoint a b m j) h1 (by constructive_linarith)
    have hhj := hh (boxPoint a b m j) h1 (by constructive_linarith)
    have e : f (v j) * (v (j + 1) - v j) - w * h (boxPoint a b m j) =
        f (g (boxPoint a b m j)) * (g (boxPoint a b m j + w) - g (boxPoint a b m j) - g' (boxPoint a b m j) * w) := by
      simp only [v, boxPoint_succ]; rw [hhj]; constructive_linarith
    rw [e]
    exact (fun hm => ⟨hm.2, hm.1⟩) (mul_within hb ⟨by constructive_linarith, by constructive_linarith⟩)
  have d := Moves.Layers.rsum_within_even_rise fun j hj => ⟨(hterm j hj).2, (hterm j hj).1⟩
  have eKB : (K : α) * (B * (M * w * w)) = B * M * (b - a) * w := by rw [← hKw]; constructive_linarith
  -- the error budget: every corner fits in one column, G·w wide and L/2·(rise) tall
  have herr := Moves.Layers.yield_corner_sum_within_widest_step_times_total_rise (c := fun j => L * (v (j + 1) - v j) * (v (j + 1) - v j) / 2)
    (x := v) (V := fun j => L / 2 * v j) (w := G * w) (m := K) (fun j hj => (hstep j hj).2)
    (fun j hj => OrderedFieldFacts.mul_le_mul_of_nonneg_left (hv j hj) (by constructive_linarith))
    (fun j hj => by
      have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hL (hstep j hj).1) (hstep j hj).1
      constructor <;> constructive_linarith)
  change _ ∧ unevenErr L v K ≤ _ at herr
  replace herr := herr.2
  rw [e0, eK] at herr
  rw [← hdiff] at d
  constructor
  · refine le_trans (ofRat_le_ofRat ?_) s1
    constructive_linarith
  · refine le_trans s2 (ofRat_le_ofRat ?_)
    constructive_linarith

/-- **Yield equal area by substitution.**

    Plain words: bend the line by a rising map g. A short piece of length w at u lands on a piece about g'(u)·w
    long at g(u), so the area under f over the bent pieces is the area under f(g u)·g'(u) over the straight ones.

    Formal: for g rising on [a, b] with |g y − g x| ≤ G (y − x) and |g y − g x − g'(x)(y − x)| ≤ M (y − x)², f with
    slope bound L on [g a, g b] and |f ∘ g| ≤ B on [a, b], and h = (f ∘ g)·g' on [a, b] with a slope bound,
    returns areaUnder f (g a) (g b) ≈ areaUnder h a b.

    Familiar name: integration by substitution, change of variables (Leibniz). Mathlib:
    `intervalIntegral.integral_comp_mul_deriv`.

    Standard terms: change of variables (mathematics), reparametrization (geometry, graphics: a curve traced at
    another speed), pullback of a 1-form (differential geometry), u-substitution (calculus teaching).

    Settings: f and g fraction maps with the bounds above (this theorem); rising-times-falling heights with the map
    u ↦ u^q (`GammaTForm.yield_equal_area_by_substitution_of_rising_falling_power_map`, page 9.2.5.4.28), and Γ's
    height there (`GammaTForm.yield_equal_area_by_substitution_of_gamma_height`). Merged Dec 14, 2026: one move with
    parameters, each setting keeping a single responsibility.
    Was (for the power-map setting): yield equal area by power substitution.

    Example: `angle_area_keeps_by_turning` (g a turn of the plane). -/
theorem yield_equal_area_by_substitution (hab : a ≤ b) (hga : g a ≤ g b) (hL : 0 ≤ L) (hLh : 0 ≤ Lh) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hrise : ∀ x y, a ≤ x → x ≤ y → y ≤ b → 0 ≤ g y - g x ∧ g y - g x ≤ G * (y - x))
    (htaylor : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      g y - g x - g' x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ g y - g x - g' x * (y - x))
    (hbound : ∀ u, a ≤ u → u ≤ b → -B ≤ f (g u) ∧ f (g u) ≤ B)
    (hh : ∀ u, a ≤ u → u ≤ b → h u = f (g u) * g' u)
    (hf : SlopeBound f (g a) (g b) L) (hhs : SlopeBound h a b Lh) :
    areaUnder f (g a) (g b) L hga hL hf ≈ areaUnder h a b Lh hab hLh hhs := by
  have hC : 0 ≤ B * M * (b - a) + L * G * (g b - g a) / 2 := by
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hB hM) (show 0 ≤ b - a by constructive_linarith)
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hL hG) (show 0 ≤ g b - g a by constructive_linarith)
    constructive_linarith
  have pick : ∀ (n : Nat) (ε : α), 0 < ε → ∃ m, n ≤ m ∧
      (B * M * (b - a) + L * G * (g b - g a) / 2) * boxWidth a b m ≤ ε := by
    intro n ε hε
    obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => (B * M * (b - a) + L * G * (g b - g a) / 2) * boxWidth a b j)
      (fun j => by simp only [boxWidth]; constructive_linarith) ε hε
    refine ⟨n + m0, by constructive_linarith, ?_⟩
    have := boxWidth_anti hab (show m0 ≤ n + m0 by constructive_linarith)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left this hC
    constructive_linarith
  constructor
  · intro n
    apply Moves.Limits.ExpOfLog.le_of_le_add_every; intro ε hε
    obtain ⟨m, hnm, hm⟩ := pick n ε hε
    have s := (substitution_near hab hga hL hrise htaylor hbound hh hf m).2 n
    have t := (leftSum_holds hab hLh hhs hnm).2
    simp only [ofRat] at s; constructive_linarith
  · intro n
    apply Moves.Limits.ExpOfLog.le_of_le_add_every; intro ε hε
    obtain ⟨m, hnm, hm⟩ := pick n ε hε
    have s := (substitution_near hab hga hL hrise htaylor hbound hh hf m).1 n
    have t := (leftSum_holds hab hLh hhs hnm).1
    simp only [ofRat] at s; constructive_linarith

end Substitution

/-! ## Turning keeps the angle area -/

section TurnGeneric
open Lean.Grind

/-- **The turned slope**: u ↦ (u + c)/(1 − c·u), the slope of the ray to (1, u) turned by the angle of (1, c)
    (what multiplying 1 + iu by 1 + ic does to the slope). Standard terms: tangent addition formula
    tan(α + β) = (tan α + tan β)/(1 − tan α tan β); a Möbius (linear fractional) map; in graphics, composing two
    rotations given by their slopes. In any field (Dec 18, 2026, docs/CHOICE-FREE.md). -/
def turnedSlope {α : Type} [Field α] (c u : α) : α := (u + c) * (1 - c * u)⁻¹

/-- Turning a slope is composing on dials 0 and 1 (page 0.1.9). -/
theorem turnedSlope_eq_composeOnTwoDials {α : Type} [Field α] (c u : α) : turnedSlope c u = CircleOp.composeOnTwoDials 0 1 u c := by
  rw [CircleOp.composeOnTwoDials_eq_div, OrderedFieldFacts.div_def, turnedSlope,
    show u + c + 0 * u * c = u + c by constructive_ring, show 1 - 1 * u * c = 1 - c * u by constructive_ring]

/-- Its rate: (1 + c²)/(1 − c·u)². -/
def turnedSlopeRate {α : Type} [Field α] (c u : α) : α := (1 + c * c) * ((1 - c * u) * (1 - c * u))⁻¹

/-- How far the turn can stretch a piece: (1 + c²)/(1 − c·b)². -/
def turnStretch {α : Type} [Field α] (c b : α) : α := (1 + c * c) * ((1 - c * b)⁻¹ * (1 - c * b)⁻¹)

/-- How far the turn can bend: c(1 + c²)/(1 − c·b)³. -/
def turnBend {α : Type} [Field α] (c b : α) : α := c * (1 + c * c) * ((1 - c * b)⁻¹ * (1 - c * b)⁻¹ * (1 - c * b)⁻¹)

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] OrderedFieldFacts.decEqOfDecLE

theorem inv_mul_self_pos {p : α} (hp : 0 < p) : p * p⁻¹ = 1 ∧ 0 < p⁻¹ :=
  ⟨yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hp),
    yield_inverse_keeps_sign_above_zero .strict hp⟩

-- `inv_le_of_le`: same statement as `OrderedFieldFacts.inv_le_inv_of_le`, kept there (one proof per fact, Dec 17, 2026).

theorem turn_rise {c x y : α} (hx : 0 < 1 - c * x) (hy : 0 < 1 - c * y) :
    turnedSlope c y - turnedSlope c x = (1 + c * c) * (y - x) * ((1 - c * x)⁻¹ * (1 - c * y)⁻¹) := by
  obtain ⟨ix, _⟩ := inv_mul_self_pos hx
  obtain ⟨iy, _⟩ := inv_mul_self_pos hy
  unfold turnedSlope
  -- (y + c)·q − (x + c)·p = (1 + c²)(y − x)·p·q once (1 − c x)·p = 1 and (1 − c y)·q = 1
  have kx : (y + c) * (1 - c * y)⁻¹ * ((1 - c * x) * (1 - c * x)⁻¹) = (y + c) * (1 - c * y)⁻¹ * 1 := by rw [ix]
  have ky : (x + c) * (1 - c * x)⁻¹ * ((1 - c * y) * (1 - c * y)⁻¹) = (x + c) * (1 - c * x)⁻¹ * 1 := by rw [iy]
  constructive_linarith

/-- **Second-order remainder of the turned slope**: the turned slope's rise from x to y, less its rate at x times
    (y − x), is exactly c(1 + c²)(y − x)²/((1 − c x)²(1 − c y)). Also called Taylor's remainder for the turned slope
    (the old name was `turn_taylor`). -/
theorem turned_slope_second_order {c x y : α} (hx : 0 < 1 - c * x) (hy : 0 < 1 - c * y) :
    turnedSlope c y - turnedSlope c x - turnedSlopeRate c x * (y - x) =
      c * (1 + c * c) * (y - x) * (y - x) * ((1 - c * x)⁻¹ * (1 - c * x)⁻¹ * (1 - c * y)⁻¹) := by
  obtain ⟨ix, _⟩ := inv_mul_self_pos hx
  obtain ⟨iy, _⟩ := inv_mul_self_pos hy
  rw [turn_rise hx hy]
  unfold turnedSlopeRate
  -- ((1 − c x)²)⁻¹ = ((1 − c x)⁻¹)², from the two inverse laws
  have hq : ((1 - c * x) * (1 - c * x))⁻¹ = (1 - c * x)⁻¹ * (1 - c * x)⁻¹ := by
    rw [OrderedFieldFacts.inv_mul_rev]
  rw [hq]
  -- K·p·q − K·p² − c(y − x)·K·p²·q = K·p·(q(1 − (1 − c x)p) − p(1 − (1 − c y)q)), K = (1 + c²)(y − x)
  have kx : (1 + c * c) * (y - x) * (1 - c * x)⁻¹ * (1 - c * y)⁻¹ * ((1 - c * x) * (1 - c * x)⁻¹) =
      (1 + c * c) * (y - x) * (1 - c * x)⁻¹ * (1 - c * y)⁻¹ * 1 := by rw [ix]
  have ky : (1 + c * c) * (y - x) * (1 - c * x)⁻¹ * (1 - c * x)⁻¹ * ((1 - c * y) * (1 - c * y)⁻¹) =
      (1 + c * c) * (y - x) * (1 - c * x)⁻¹ * (1 - c * x)⁻¹ * 1 := by rw [iy]
  constructive_linarith

theorem mul_le_mul_of_nonneg {p q P Q : α} (hp : 0 ≤ p) (hpP : p ≤ P) (hq : 0 ≤ q) (hqQ : q ≤ Q) : p * q ≤ P * Q := by
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hqQ hp
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_right hpP (OrderedFieldFacts.le_trans hq hqQ)
  constructive_linarith

section Turn

variable {c a b : α}

theorem turn_room (hc : 0 ≤ c) (hcb : c * b < 1) {x : α} (hx : x ≤ b) :
    1 - c * b ≤ 1 - c * x ∧ 0 < 1 - c * x := by
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hx hc
  constructor <;> constructive_linarith

theorem inv_room (hc : 0 ≤ c) (hcb : c * b < 1) {x : α} (hx : x ≤ b) :
    0 ≤ (1 - c * x)⁻¹ ∧ (1 - c * x)⁻¹ ≤ (1 - c * b)⁻¹ := by
  obtain ⟨h1, h2⟩ := turn_room hc hcb hx
  have hb : 0 < 1 - c * b := by constructive_linarith
  refine ⟨OrderedFieldFacts.le_of_lt (inv_mul_self_pos h2).2, ?_⟩
  have := OrderedFieldFacts.one_div_le_one_div hb h1
  rwa [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul,
    OrderedFieldFacts.one_mul] at this

theorem turn_rise_bound (hc : 0 ≤ c) (hcb : c * b < 1) {x y : α} (hxy : x ≤ y) (hy : y ≤ b) :
    0 ≤ turnedSlope c y - turnedSlope c x ∧ turnedSlope c y - turnedSlope c x ≤ turnStretch c b * (y - x) := by
  obtain ⟨_, px⟩ := turn_room hc hcb (OrderedFieldFacts.le_trans hxy hy)
  obtain ⟨_, py⟩ := turn_room hc hcb hy
  obtain ⟨ix0, ix1⟩ := inv_room hc hcb (OrderedFieldFacts.le_trans hxy hy)
  obtain ⟨iy0, iy1⟩ := inv_room hc hcb hy
  rw [turn_rise px py]
  have hR : 0 ≤ (1 + c * c) * (y - x) := OrderedFieldFacts.mul_nonneg
    (by have := OrderedFieldFacts.mul_nonneg hc hc; constructive_linarith) (by constructive_linarith)
  have hk := mul_le_mul_of_nonneg ix0 ix1 iy0 iy1
  have hk0 := OrderedFieldFacts.mul_nonneg ix0 iy0
  constructor
  · exact OrderedFieldFacts.mul_nonneg hR hk0
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk hR
    unfold turnStretch; constructive_linarith

/-- **Second-order remainder bound for the turned slope**: on x ≤ y ≤ b the remainder lies within the bend bound
    times (y − x)². Also called the Taylor bound for the turned slope (the old name was `turn_taylor_bound`). -/
theorem turned_slope_second_order_bound (hc : 0 ≤ c) (hcb : c * b < 1) {x y : α} (hxy : x ≤ y) (hy : y ≤ b) :
    turnedSlope c y - turnedSlope c x - turnedSlopeRate c x * (y - x) ≤ turnBend c b * (y - x) * (y - x) ∧
      -(turnBend c b * (y - x) * (y - x)) ≤ turnedSlope c y - turnedSlope c x - turnedSlopeRate c x * (y - x) := by
  obtain ⟨_, px⟩ := turn_room hc hcb (OrderedFieldFacts.le_trans hxy hy)
  obtain ⟨_, py⟩ := turn_room hc hcb hy
  obtain ⟨ix0, ix1⟩ := inv_room hc hcb (OrderedFieldFacts.le_trans hxy hy)
  obtain ⟨iy0, iy1⟩ := inv_room hc hcb hy
  rw [turned_slope_second_order px py]
  have hR : 0 ≤ c * (1 + c * c) * (y - x) * (y - x) :=
    OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hc
      (by have := OrderedFieldFacts.mul_nonneg hc hc; constructive_linarith)) (by constructive_linarith))
      (by constructive_linarith)
  have hk2 := mul_le_mul_of_nonneg ix0 ix1 ix0 ix1
  have hk := mul_le_mul_of_nonneg (OrderedFieldFacts.mul_nonneg ix0 ix0) hk2 iy0 iy1
  have hk0 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg ix0 ix0) iy0
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk hR
  have := OrderedFieldFacts.mul_nonneg hR hk0
  unfold turnBend; constructor <;> constructive_linarith

theorem turn_nonneg (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hcb : c * b < 1) : 0 ≤ turnedSlope c a := by
  obtain ⟨_, pa⟩ := turn_room hc hcb hab
  exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.le_of_lt (inv_mul_self_pos pa).2)

theorem turn_le (hc : 0 ≤ c) (hab : a ≤ b) (hcb : c * b < 1) : turnedSlope c a ≤ turnedSlope c b := by
  have := (turn_rise_bound hc hcb hab OrderedFieldFacts.le_refl).1; constructive_linarith

end Turn

end TurnGeneric

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- The angle rate taken through the turn, times the turn's rate, is the angle rate again. -/
theorem angleRate_turn_mul_turnedSlopeRate {c u : α} (hp : 0 < 1 - c * u) :
    angleRate (turnedSlope c u) * turnedSlopeRate c u = angleRate u := by
  obtain ⟨iP, pP⟩ := inv_mul_self_pos hp
  obtain ⟨_, _, iQ⟩ := inv_one_add_sq u
  obtain ⟨_, _, iX⟩ := inv_one_add_sq (turnedSlope c u)
  obtain ⟨_, _, iR⟩ := inv_one_add_sq c
  have e : (1 + turnedSlope c u * turnedSlope c u) * ((1 - c * u) * (1 - c * u)) = (1 + c * c) * (1 + u * u) := by
    unfold turnedSlope
    -- (u + c)²·p²·P² = (u + c)² once P·p = 1 (P = 1 − c u, p = P⁻¹)
    have h1 : (u + c) * (u + c) * (1 - c * u)⁻¹ * (1 - c * u) * ((1 - c * u) * (1 - c * u)⁻¹) =
        (u + c) * (u + c) * (1 - c * u)⁻¹ * (1 - c * u) * 1 := by rw [iP]
    have h2 : (u + c) * (u + c) * ((1 - c * u) * (1 - c * u)⁻¹) = (u + c) * (u + c) * 1 := by rw [iP]
    constructive_linarith
  unfold angleRate turnedSlopeRate
  obtain ⟨iPP, _⟩ := inv_mul_self_pos (OrderedFieldFacts.mul_pos hp hp)
  -- X·(1 + c²)·q = X·(1 + c²)·q·(1 + u²)·U = X·q·U·(1 + T²)·P² = U, with X, U, q the three inverses
  have hB : (1 + turnedSlope c u * turnedSlope c u)⁻¹ * (1 + c * c) * ((1 - c * u) * (1 - c * u))⁻¹ *
      ((1 + u * u) * (1 + u * u)⁻¹) = (1 + turnedSlope c u * turnedSlope c u)⁻¹ * (1 + c * c) *
      ((1 - c * u) * (1 - c * u))⁻¹ * 1 := by rw [iQ]
  have hC : (1 + turnedSlope c u * turnedSlope c u)⁻¹ * ((1 - c * u) * (1 - c * u))⁻¹ * (1 + u * u)⁻¹ *
      ((1 + turnedSlope c u * turnedSlope c u) * ((1 - c * u) * (1 - c * u))) =
      (1 + turnedSlope c u * turnedSlope c u)⁻¹ * ((1 - c * u) * (1 - c * u))⁻¹ * (1 + u * u)⁻¹ *
      ((1 + c * c) * (1 + u * u)) := by rw [e]
  have hAD : (1 + u * u)⁻¹ * ((1 + turnedSlope c u * turnedSlope c u) * (1 + turnedSlope c u * turnedSlope c u)⁻¹) *
      ((1 - c * u) * (1 - c * u) * ((1 - c * u) * (1 - c * u))⁻¹) = (1 + u * u)⁻¹ * 1 * 1 := by rw [iX, iPP]
  constructive_linarith

section Turn

variable {c a b : α}

/-- **Turning keeps the angle area.** The area under 1/(1 + s²) over [turnedSlope c a, turnedSlope c b] equals the area over
    [a, b]: the turn adds the same angle to both ends, so the angle between them stays. A setting of
    yield equal area by substitution, with g the turn and f(g u)·g'(u) = 1/(1 + u²) exactly. -/
theorem angle_area_keeps_by_turning (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hcb : c * b < 1) :
    areaUnder angleRate (turnedSlope c a) (turnedSlope c b) 1 (turn_le hc hab hcb) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
        (angleRate_slope (turn_nonneg hc ha hab hcb)) ≈
      areaUnder angleRate a b 1 hab (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (angleRate_slope ha) := by
  have hS : 0 ≤ turnStretch c b := by
    obtain ⟨i0, _⟩ := inv_room hc hcb (OrderedFieldFacts.le_refl (a := b))
    exact OrderedFieldFacts.mul_nonneg (by have := OrderedFieldFacts.mul_nonneg hc hc; constructive_linarith) (OrderedFieldFacts.mul_nonneg i0 i0)
  have hM : 0 ≤ turnBend c b := by
    obtain ⟨i0, _⟩ := inv_room hc hcb (OrderedFieldFacts.le_refl (a := b))
    exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hc (by have := OrderedFieldFacts.mul_nonneg hc hc; constructive_linarith))
      (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg i0 i0) i0)
  refine yield_equal_area_by_substitution (g' := turnedSlopeRate c) (B := 1) hab (turn_le hc hab hcb) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
    (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) hS hM
    (fun x y _ hxy hy => turn_rise_bound hc hcb hxy hy)
    (fun x y _ hxy hy => turned_slope_second_order_bound hc hcb hxy hy)
    (fun u _ _ => by obtain ⟨p, q, _⟩ := inv_one_add_sq (turnedSlope c u); unfold angleRate; constructor <;> constructive_linarith)
    (fun u _ hu => (angleRate_turn_mul_turnedSlopeRate (turn_room hc hcb hu).2).symm) _ _

end Turn

/-! ## Machin's identity on areas, and the angle area from 0 to 1 is π/4 -/

/-- The angle area from 0 to x. -/
abbrev angleArea (x : α) (hx : 0 ≤ x) : Bracket α := areaUnder angleRate 0 x 1 hx (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (angleRate_slope OrderedFieldFacts.le_refl)

omit [OrderedFieldFacts.WholeNumbersUnbounded α] in
theorem equal_sub_of_add_equal {X Y W : Bracket α} (h : add X Y ≈ W) : X ≈ sub W Y := by
  have h1 : sub W Y ≈ add (add X Y) (neg Y) := add_congr (equal_symm h) (equal_refl _)
  have h2 := add_assoc X Y (neg Y)
  have h3 : add X (add Y (neg Y)) ≈ add X (ofRat (0 : α)) := add_congr (equal_refl X) (sub_self Y)
  exact equal_symm (equal_trans h1 (equal_trans h2 (equal_trans h3 (add_zero X))))



/-- Doubling by a turn: if turning by c carries [0, x] onto [x, y], the area to y is twice the area to x. -/
theorem angle_area_doubles {c x y : α} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxc : c * x < 1) (h0 : turnedSlope c 0 = x)
    (h1 : turnedSlope c x = y) (hxy : x ≤ y) :
    angleArea y (OrderedFieldFacts.le_trans hx hxy) ≈ add (angleArea x hx) (angleArea x hx) := by
  have t := angle_area_keeps_by_turning hc OrderedFieldFacts.le_refl hx hxc
  rw [area_ends_congr h0 h1 _ hxy (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) _ (angleRate_slope hx)] at t
  exact equal_trans (yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve hx hxy (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
    (angleRate_slope OrderedFieldFacts.le_refl)) (add_congr (equal_refl _) t)

/-- Reads an identity between fractions, checked on the fractions of page 9.2.5.7, in the field. -/
private theorem fraction_value {q r : Moves.Fraction} (h : q = r) : Moves.Fraction.cast (α := α) q = Moves.Fraction.cast r :=
  congrArg _ h

theorem fifth_turn : turnedSlope (1 / 5 : α) 0 = 1 / 5 ∧ turnedSlope (1 / 5 : α) (1 / 5) = 5 / 12 := by
  unfold turnedSlope
  constructor
  · have := fraction_value (α := α) (q := (0 + 1 / 5) * (1 - 1 / 5 * 0)⁻¹) (r := 1 / 5) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this
  · have := fraction_value (α := α) (q := (1 / 5 + 1 / 5) * (1 - 1 / 5 * (1 / 5))⁻¹) (r := 5 / 12) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this

theorem twelfth_turn : turnedSlope (5 / 12 : α) 0 = 5 / 12 ∧ turnedSlope (5 / 12 : α) (5 / 12) = 120 / 119 := by
  unfold turnedSlope
  constructor
  · have := fraction_value (α := α) (q := (0 + 5 / 12) * (1 - 5 / 12 * 0)⁻¹) (r := 5 / 12) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this
  · have := fraction_value (α := α) (q := (5 / 12 + 5 / 12) * (1 - 5 / 12 * (5 / 12))⁻¹) (r := 120 / 119) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this

theorem eighth_turn : turnedSlope (1 : α) 0 = 1 ∧ turnedSlope (1 : α) (1 / 239) = 120 / 119 := by
  unfold turnedSlope
  constructor
  · have := fraction_value (α := α) (q := (0 + 1) * (1 - 1 * 0)⁻¹) (r := 1) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this
  · have := fraction_value (α := α) (q := (1 / 239 + 1) * (1 - 1 * (1 / 239))⁻¹) (r := 120 / 119) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this

/-- **Machin's identity on areas**: A(1) + A(1/239) = 4·A(1/5), by three turns. -/
theorem angle_area_machin :
    add (angleArea (1 : α) (by constructive_linarith)) (angleArea (1 / 239 : α) (by constructive_linarith)) ≈
      add (add (angleArea (1 / 5 : α) (by constructive_linarith)) (angleArea (1 / 5 : α) (by constructive_linarith)))
        (add (angleArea (1 / 5 : α) (by constructive_linarith)) (angleArea (1 / 5 : α) (by constructive_linarith))) := by
  have d1 := angle_area_doubles (c := (1 / 5 : α)) (x := (1 / 5 : α)) (y := 5 / 12) (by constructive_linarith) (by constructive_linarith) (by constructive_linarith)
    fifth_turn.1 fifth_turn.2 (by constructive_linarith)
  have d2 := angle_area_doubles (c := (5 / 12 : α)) (x := 5 / 12) (y := 120 / 119) (by constructive_linarith) (by constructive_linarith)
    (by constructive_linarith) twelfth_turn.1 twelfth_turn.2 (by constructive_linarith)
  -- the turn by 1 carries [0, 1/239] onto [1, 120/119]
  have t := angle_area_keeps_by_turning (c := (1 : α)) (a := 0) (b := 1 / 239) (by constructive_linarith) OrderedFieldFacts.le_refl (by constructive_linarith)
    (by constructive_linarith)
  rw [area_ends_congr eighth_turn.1 eighth_turn.2 _ (by constructive_linarith) (by constructive_linarith) _
    (angleRate_slope (show (0 : α) ≤ 1 by constructive_linarith))] at t
  have s := yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve (a := (0 : α)) (b := 1) (c := 120 / 119)
    (by constructive_linarith) (by constructive_linarith) (by constructive_linarith) (angleRate_slope OrderedFieldFacts.le_refl)
  have e1 : angleArea (120 / 119 : α) (by constructive_linarith) ≈ add (angleArea (1 : α) (by constructive_linarith)) (angleArea (1 / 239 : α) (by constructive_linarith)) :=
    equal_trans s (add_congr (equal_refl _) t)
  exact equal_trans (equal_symm e1) (equal_trans d2 (add_congr d1 d1))

/-- **The angle area from 0 to 1 is π/4.** Plain words: the area under 1/(1 + s²) from 0 to 1, the angle of the
    diagonal ray, is a quarter of π, with π the number built from Machin's brackets on page 9.2.5.4.7.
    Formal: areaUnder (1/(1 + s²)) 0 1 ≈ π/4 (Mathlib: `integral_one_div_one_add_sq`, `Real.arctan_one`). -/
theorem angle_area_to_one_equal_quarter_pi : angleArea (1 : α) (by constructive_linarith) ≈ scale (1 / 4) (pi (α := α)) := by
  have m := equal_sub_of_add_equal (angle_area_machin (α := α))
  have g5 := area_under_angle_rate_equal_gregory_sum (x := (1 / 5 : α)) (by constructive_linarith) (by constructive_linarith)
  have g239 := area_under_angle_rate_equal_gregory_sum (x := (1 / 239 : α)) (by constructive_linarith) (by constructive_linarith)
  refine equal_trans m (equal_trans (add_congr (add_congr (add_congr g5 g5) (add_congr g5 g5)) (neg_congr g239)) ?_)
  apply yield_equal_by_shared_point_at_every_step
  intro n
  refine ⟨4 * greg (1 / 5 : α) (2 * n) - greg (1 / 239 : α) (2 * n + 1), ?_, ?_⟩
  · have l5 := holds_lo (gregory (1 / 5 : α) (by constructive_linarith) (by constructive_linarith)) n
    have h239 : (gregory (1 / 239 : α) (by constructive_linarith) (by constructive_linarith)).Holds n (greg (1 / 239 : α) (2 * n + 1)) :=
      ⟨(gregory (1 / 239 : α) (by constructive_linarith) (by constructive_linarith)).lo_le_hi n, OrderedFieldFacts.le_refl⟩
    have := sub_holds (add_holds (add_holds l5 l5) (add_holds l5 l5)) h239
    simp only [gregory] at this
    rw [show 4 * greg (1 / 5 : α) (2 * n) - greg (1 / 239 : α) (2 * n + 1) =
      greg (1 / 5 : α) (2 * n) + greg (1 / 5 : α) (2 * n) + (greg (1 / 5 : α) (2 * n) + greg (1 / 5 : α) (2 * n)) -
        greg (1 / 239 : α) (2 * n + 1) by constructive_linarith]
    exact this
  · have := scale_holds (1 / 4) (holds_lo (pi (α := α)) n)
    simp only [pi, machinLo] at this
    rw [show 4 * greg (1 / 5 : α) (2 * n) - greg (1 / 239 : α) (2 * n + 1) =
      1 / 4 * (16 * greg (1 / 5 : α) (2 * n) - 4 * greg (1 / 239 : α) (2 * n + 1)) by constructive_linarith]
    exact this

end Generic

end Moves.Limits.AreaBySubstitution
