/-
  7.2.11 The Fourier transform from the operation
  ===============================================

  Companion: topics/7__pure-math/7_2_11__fourier-from-the-operation/README.md, checks.py and figures.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `grind` does the ring arithmetic; `decide` does the
  finite counts mod 7 and mod 13.

  Brennan (Dec 3, 2026), asking whether the repo covers the Fourier transform: "it's something fairly universal
  like this, we should and it's about shape and the view of things and perspectives. I definitely wanna include
  it." Then, on adding it: "Yes a derived page makes sense", and on the quantum version: "Add the section".

  The idea (known math: the Mellin transform, and Fourier analysis on a group). The lift 1 + k·(a ∘ₖ b) =
  (1 + k·a)(1 + k·b) (`CircleOp.slope_of_circK_equal_product_of_slopes`) turns the operation into multiplication, so any map that turns
  multiplication into multiplication gives a wave of the operation, and waves turn the operation's convolution
  into a plain product. What is proved here, over any commutative ring:

    1. Waves (`wave_op`, `wave_zero`, `wave_inverse`, `wave_pow`): for a map φ with φ(x·y) = φ(x)·φ(y) and
       φ(1) = 1, the wave χ(a) = φ(1 + k·a) satisfies χ(a ∘ₖ b) = χ(a)·χ(b), is 1 at 0, undoes itself on an
       element's undo, and turns n steps of a into the n-th power.
    2. The even weighting (`step_stretches`, `weight_kept`): sliding by a stretches every short length h by the
       slope 1 + k·a, and the weighted length h/(1 + k·x) comes out the same. That is the measure da/(1 + k·a)
       the continuous transform integrates against, written without division.
    3. The convolution rule (`transform_conv`): for weighted points (lists of (point, weight)), the
       operation's convolution pairs every point with every point by ∘ₖ and multiplies the weights; the
       transform against any wave of the operation turns that convolution into the product of the two
       transforms. A point of weight 1 at 0 transforms to 1 (`transform_delta`).
    4. The finite cousin (`lift_mod13`, `wall_mod7`, `wall_mod13`, `cycle_mod7`, `cycle_mod13`): at k = 1 on
       whole numbers mod a prime p, adding 1 turns the operation into multiplication mod p, p − 1 is the wall
       (it absorbs everything), and one element's powers run through all p − 1 other elements before coming
       back to 0: a cycle of p − 1 steps, checked for p = 7 and p = 13.

  What is not proved here (core Lean has no real or complex numbers, logarithms or integrals): the log change
  τ = ln(1 + k·a)/k, the integral transform, its inversion, the Mellin identity, the existence of a full cycle
  for every prime (primitive roots) and anything about quantum amplitudes. Those are checked in checks.py, or are
  known theorems cited on the page.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace FourierBridge

open Lean.Grind
open CircleOp

set_option linter.unusedSectionVars false

section Ring
variable {R S : Type} [CommRing R] [CommRing S]

/-! ## 1. Waves of the operation -/

/-- The wave built from a map φ: χ(a) = φ(1 + k·a), φ read on the slope. -/
def wave (φ : R → S) (k a : R) : S := φ (1 + k * a)

/-- A wave turns the operation into multiplication: χ(a ∘ₖ b) = χ(a)·χ(b). -/
theorem wave_op (φ : R → S) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (k a b : R) :
    wave φ k (circK k a b) = wave φ k a * wave φ k b := by
  unfold wave
  rw [slope_of_circK_equal_product_of_slopes, hφ]

/-- A wave is 1 at the element that does nothing. -/
theorem wave_zero (φ : R → S) (h1 : φ 1 = 1) (k : R) : wave φ k 0 = 1 := by
  unfold wave
  have e : (1 : R) + k * 0 = 1 := by constructive_ring
  rw [e, h1]

/-- A wave undoes itself on an element's undo: if a ∘ₖ b = 0 then χ(a)·χ(b) = 1. -/
theorem wave_inverse (φ : R → S) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (h1 : φ 1 = 1)
    (k a b : R) (hab : circK k a b = 0) : wave φ k a * wave φ k b = 1 := by
  rw [← wave_op φ hφ k a b, hab, wave_zero φ h1 k]

/-- n steps of a give the n-th power of the wave. -/
theorem wave_pow (φ : R → S) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (h1 : φ 1 = 1)
    (k a : R) (n : Nat) : wave φ k (wpow k a n) = (wave φ k a) ^ n := by
  unfold wave; rw [slope_of_circK_power_equal_power_of_slope]; exact Moves.map_pow φ h1 hφ _ n

/-! ## 2. The even weighting -/

/-- Sliding by a stretches every length h by the slope 1 + k·a. -/
theorem step_stretches (k a x h : R) : circK k a (x + h) - circK k a x = (1 + k * a) * h := by
  unfold circK; constructive_ring

/-- The weighted length h/(1 + k·x) is kept by sliding, written without division:
    (new length)·(1 + k·x) = h·(1 + k·(a ∘ₖ x)). -/
theorem weight_kept (k a x h : R) :
    (circK k a (x + h) - circK k a x) * (1 + k * x) = h * (1 + k * circK k a x) := by
  rw [step_stretches, slope_of_circK_equal_product_of_slopes]; constructive_ring

end Ring

/-! ## 3. The convolution rule for weighted points -/

section Transform
variable {R S : Type} [CommRing R] [CommRing S]

/-- The transform of weighted points against χ: the sum of weight·χ(point). -/
def transform (χ : R → S) : List (R × S) → S
  | [] => 0
  | (a, w) :: f => w * χ a + transform χ f

/-- One point (a, w) combined by ∘ₖ with every point of g, weights multiplied. -/
def shiftBy (k a : R) (w : S) : List (R × S) → List (R × S)
  | [] => []
  | (b, v) :: g => (circK k a b, w * v) :: shiftBy k a w g

/-- The operation's convolution: every point with every point, by ∘ₖ, weights multiplied. -/
def conv (k : R) : List (R × S) → List (R × S) → List (R × S)
  | [], _ => []
  | (a, w) :: f, g => shiftBy k a w g ++ conv k f g

omit [CommRing R] in
theorem transform_append (χ : R → S) (f g : List (R × S)) :
    transform χ (f ++ g) = transform χ f + transform χ g := by
  induction f with
  | nil => simp only [List.nil_append, transform]; constructive_ring
  | cons p f ih =>
    obtain ⟨a, w⟩ := p
    simp only [List.cons_append, transform, ih]; constructive_ring

theorem transform_shiftBy (χ : R → S) (k : R) (hχ : ∀ a b, χ (circK k a b) = χ a * χ b)
    (a : R) (w : S) (g : List (R × S)) :
    transform χ (shiftBy k a w g) = w * χ a * transform χ g := by
  induction g with
  | nil => simp only [shiftBy, transform]; constructive_ring
  | cons q g ih =>
    obtain ⟨b, v⟩ := q
    simp only [shiftBy, transform, ih, hχ]; constructive_ring

/-- The convolution rule: against any wave of the operation, the transform of the operation's
    convolution is the product of the transforms. -/
theorem transform_conv (χ : R → S) (k : R) (hχ : ∀ a b, χ (circK k a b) = χ a * χ b)
    (f g : List (R × S)) : transform χ (conv k f g) = transform χ f * transform χ g := by
  induction f with
  | nil => simp only [conv, transform]; constructive_ring
  | cons p f ih =>
    obtain ⟨a, w⟩ := p
    simp only [conv, transform]
    rw [transform_append, transform_shiftBy χ k hχ, ih]; constructive_ring

/-- The waves built from a multiplicative φ qualify: the rule holds for χ = wave φ k. -/
theorem transform_conv_wave (φ : R → S) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (k : R)
    (f g : List (R × S)) :
    transform (wave φ k) (conv k f g) = transform (wave φ k) f * transform (wave φ k) g :=
  transform_conv (wave φ k) k (wave_op φ hφ k) f g

/-- A point of weight 1 at 0 (the element that does nothing) transforms to 1. -/
theorem transform_delta (φ : R → S) (h1 : φ 1 = 1) (k : R) :
    transform (wave φ k) [((0 : R), (1 : S))] = 1 := by
  simp only [transform]
  rw [wave_zero φ h1 k]; constructive_ring

end Transform

/-! ## 4. The finite cousin: k = 1 on whole numbers mod a prime -/

/-- The operation at k = 1 on whole numbers mod p. -/
def opMod (p a b : Nat) : Nat := (a + b + a * b) % p

/-- n steps of a under the operation mod p. -/
def powMod (p a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => opMod p (powMod p a n) a

/-- Adding 1 turns the operation into multiplication mod 13 (every pair checked). -/
theorem lift_mod13 : ∀ a, a < 13 → ∀ b, b < 13 → (1 + opMod 13 a b) % 13 = (1 + a) * (1 + b) % 13 := by
  decide

/-- p − 1 is the wall: it absorbs every element (mod 7). -/
theorem wall_mod7 : ∀ b, b < 7 → opMod 7 6 b = 6 := by decide

/-- p − 1 is the wall: it absorbs every element (mod 13). -/
theorem wall_mod13 : ∀ b, b < 13 → opMod 13 12 b = 12 := by decide

/-- Mod 7, the steps of 2 visit all six elements off the wall and come back to 0 after six:
    a cycle of p − 1 = 6 steps (adding 1, they are the powers of 3, a primitive root mod 7). -/
theorem cycle_mod7 : (List.range 7).map (powMod 7 2) = [0, 2, 1, 5, 3, 4, 0] := by decide

/-- Mod 13, the steps of 1 visit all twelve elements off the wall and come back to 0 after twelve
    (adding 1, they are the powers of 2, a primitive root mod 13). -/
theorem cycle_mod13 :
    (List.range 13).map (powMod 13 1) = [0, 1, 3, 7, 2, 5, 11, 10, 8, 4, 9, 6, 0] := by decide

end FourierBridge
