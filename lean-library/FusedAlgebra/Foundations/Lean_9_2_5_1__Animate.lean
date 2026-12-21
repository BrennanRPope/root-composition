/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__Animate: slide, zoom, unwrap and morph, built as moves (tree 9.2.5.1)
  ============================================================================================================

  The top four of the Three.js round on page 9.2.5.1 (Dec 10, 2026). Morph is useful in two versions, a continuous
  one and a finite one. This file builds the finite one; the continuous one needs real numbers (core Lean has none)
  and is written out on the page as the finite one plus fine sampling.

  | Three.js name | move | kind | what it says |
  |---|---|---|---|
  | `MathUtils.lerp` | **slide** | camera (keeps the value) | a ∘ b is b slid toward the wall −1/k, a fraction −k·a of the way |
  | `PerspectiveCamera.zoom` | **zoom** | camera (keeps the shape) | scaling every value by s moves the dial from k to k/s |
  | `MathUtils.euclideanModulo` | **unwrap** | camera (keeps the climb) | readings on a circle of p steps, plus a promise of short steps, give back the climb up the helix |
  | `KeyframeTrack`, `crossFadeTo` | **morph** | query | a closed shape blended frame by frame, each point moving less than a quarter turn, keeps its turn count |

  How morph reads. A point of a shape enters through its angle, read on a circle of p equal steps (its helix
  reading, page 9.2.5's default proof model). A closed shape of n points is a list P 0, …, P (n−1) of such
  readings; its **turn sum** adds the short way round from each point to the next, closing back to P 0, and is p
  times the number of turns (`turnSum_whole`). Zero is where an angle cannot be read; a blend between two points less
  than a quarter turn apart never passes through zero, so "every point moves less than a quarter turn" is the finite
  form of "the blend stays off zero". Turning a point of the plane into its reading is not built in core Lean yet.

  Known math: the finite morph is the discrete form of the dog-on-a-leash lemma (Poincaré–Bohl, a case of Rouché's
  theorem), used in certified winding-number computations. Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Animate

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## slide (Three.js `MathUtils.lerp`) -/

section Slide
variable {R : Type} [CommSemiring R]

/-- **slide**: a ∘ b is b moved by a, scaled by b's stretch 1 + k·b.
    Not an RCL move: the move slide was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `compose_apply` rearranged. -/
theorem slide_by_stretch (k a b : R) : circK k a b = b + a * (1 + k * b) := by
  unfold circK; constructive_ring

/-- **view as scaled** (candidate; was **zoom**, renamed in review, Dec 12, 2026, and made per direction the same day:
    one scale for each direction, as parameters, not just one value). Values are vectors over any index type ι (any number of directions, as Mathlib writes `ι → R`),
    each part on its own dial; the scale is a vector s over the same ι, so a scale with the wrong number of directions
    doesn't type-check. Scaling part i by s i and its dial by 1/(s i) scales that part of the result by s i. One move, same action,
    different settings:
    * **uniform scaling** is the constant vector, every s i = c (`view_as_scaled_uniform`);
    * **zoom**, the Three.js camera zoom (`PerspectiveCamera.zoom`, `Object3D.scale`), is one number on one part
      (`view_as_scaled_one_number`, the earlier statement); zooming by s is `view_as_scaled_one_number k (k / s) s`.
    The same fact as `dial_rescale` (5.5.2) and `zoom_num` (2.2.8), restated here as a move.
    Plain words: Stretch each direction by its own amount while shrinking that direction's dial to match, and the result stretches the same way.
    Formal: for s, k, k' : ι → R with k' i·s i = k i: s i·(a i ∘ on dial k i, b i) = (s i·a i) ∘ on dial k' i, (s i·b i), for every direction i.
    Mathlib: the per-direction scale is `Matrix.diagonal s` acting by `Matrix.mulVec_diagonal`, which is the
    part-by-part product `Pi.mul_apply`; uniform scaling is `Pi.smul_apply`. -/
theorem view_as_scaled {ι : Type} (k k' s a b : ι → R) (h : ∀ i, k' i * s i = k i) :
    (fun i => s i * circK (k i) (a i) (b i)) = fun i => circK (k' i) (s i * a i) (s i * b i) := by
  funext i; unfold circK; rw [← h i]; constructive_ring

/-- **view as scaled**, uniform setting: the same number c in every direction. -/
theorem view_as_scaled_uniform {ι : Type} (k k' a b : ι → R) (c : R) (h : ∀ i, k' i * c = k i) :
    (fun i => c * circK (k i) (a i) (b i)) = fun i => circK (k' i) (c * a i) (c * b i) :=
  view_as_scaled k k' (fun _ => c) a b h

/-- **view as scaled**, zoom setting (the earlier one-number statement): one part, scale s, dial k to k′ with k′·s = k. -/
theorem view_as_scaled_one_number (k k' s a b : R) (h : k' * s = k) : s * circK k a b = circK k' (s * a) (s * b) :=
  congrFun (view_as_scaled (ι := Unit) (fun _ => k) (fun _ => k') (fun _ => s) (fun _ => a) (fun _ => b) (fun _ => h)) ()

end Slide

section SlideWall
variable {K : Type} [Field K]

/-- **slide**, lerp form: a ∘ b is the lerp from b toward the wall −1/k with weight −k·a. -/
theorem slide_to_wall (k a b : K) (hk : k ≠ 0) : circK k a b = b + (-(k * a)) * (-k⁻¹ - b) := by
  unfold circK
  have h : k * k⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hk
  calc a + b + k * a * b = b + a * 1 + k * a * b := by constructive_ring
    _ = b + a * (k * k⁻¹) + k * a * b := by rw [h]
    _ = b + (-(k * a)) * (-k⁻¹ - b) := by constructive_ring

end SlideWall

/-! ## unwrap (Three.js `MathUtils.euclideanModulo`) -/

/-- The short way round: a step d read on a circle of p steps, as a step between −⌊p/2⌋ and p − ⌊p/2⌋. -/
def shortStep (p d : Int) : Int := (d + p / 2) % p - p / 2

theorem shortStep_eq (p d : Int) : shortStep p d = d - p * ((d + p / 2) / p) := by
  unfold shortStep; rw [Int.emod_def]; constructive_linarith

/-- The short way round only sees d on the circle. -/
theorem shortStep_add_mul (p d m : Int) : shortStep p (d + p * m) = shortStep p d := by
  unfold shortStep
  rw [show d + p * m + p / 2 = d + p / 2 + p * m by constructive_linarith, Int.add_mul_emod_self_left]

/-- A step that is already short is read as itself. -/
theorem unwrap_step {p d : Int} (h1 : -(p / 2) ≤ d) (h2 : d < p - p / 2) : shortStep p d = d := by
  unfold shortStep; rw [Int.emod_eq_of_lt (by constructive_linarith) (by constructive_linarith)]; constructive_linarith

/-- **unwrap**: reading two climbs a, b only on the circle (a % p, b % p) and taking the short way round gives
    back the true climb b − a, whenever that climb is short.
    Not an RCL move: the move unwrap was dropped Dec 12, 2026 as a copy (set 2.0 dropped the moves that copy Lean or Mathlib). Mathlib: `toIcoMod`. -/
theorem unwrap {p a b : Int} (h1 : -(p / 2) ≤ b - a) (h2 : b - a < p - p / 2) :
    shortStep p (b % p - a % p) = b - a := by
  have e : b % p - a % p = (b - a) + p * (a / p - b / p) := by
    rw [Int.emod_def, Int.emod_def, Int.mul_sub]; constructive_linarith
  rw [e, shortStep_add_mul]; exact unwrap_step h1 h2

/-- A running sum of the first n terms. -/
def stepSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => stepSum f n + f n

theorem stepSum_congr {f g : Nat → Int} : ∀ n, (∀ i < n, f i = g i) → stepSum f n = stepSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [stepSum]; rw [stepSum_congr n (fun i hi => h i (by constructive_linarith)), h n (by constructive_linarith)]

theorem stepSum_add (f g : Nat → Int) : ∀ n, stepSum (fun i => f i + g i) n = stepSum f n + stepSum g n
  | 0 => rfl
  | n + 1 => by simp only [stepSum]; rw [stepSum_add f g n]; constructive_linarith

theorem stepSum_telescope (f : Nat → Int) : ∀ n, stepSum (fun i => f (i + 1) - f i) n = f n - f 0
  | 0 => by simp [stepSum]
  | n + 1 => by simp only [stepSum]; rw [stepSum_telescope f n]; constructive_linarith

/-- **unwrap** along a walk: the wrapped readings of a walk of short steps give back how far it climbed. -/
theorem unwrap_walk {p : Int} (c : Nat → Int) (m : Nat)
    (h : ∀ i < m, -(p / 2) ≤ c (i + 1) - c i ∧ c (i + 1) - c i < p - p / 2) :
    stepSum (fun i => shortStep p (c (i + 1) % p - c i % p)) m = c m - c 0 := by
  rw [stepSum_congr m (g := fun i => c (i + 1) - c i) (fun i hi => unwrap (h i hi).1 (h i hi).2)]
  exact stepSum_telescope c m

/-! ## morph, finite form (Three.js `KeyframeTrack`, `AnimationAction.crossFadeTo`) -/

/-- Less than a quarter turn on a circle of p steps. -/
def Small (p x : Int) : Prop := -p < 4 * x ∧ 4 * x < p

instance (p x : Int) : Decidable (Small p x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The turn sum of a closed shape of n readings: the short way round from each point to the next, closing back. -/
def turnSum (p : Int) (n : Nat) (P : Nat → Int) : Int :=
  stepSum (fun i => shortStep p (P ((i + 1) % n) - P (i % n))) n

/-- A fine shape: each step to the next point is less than a quarter turn. -/
def Fine (p : Int) (n : Nat) (P : Nat → Int) : Prop := ∀ i < n, Small p (shortStep p (P ((i + 1) % n) - P (i % n)))

/-- A short leash: each point of Q is less than a quarter turn from the same point of P.
    Was: Leash (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
-/
def CloseWithinQuarterTurn (p : Int) (n : Nat) (P Q : Nat → Int) : Prop := ∀ i < n, Small p (shortStep p (Q i - P i))

instance (p : Int) (n : Nat) (P : Nat → Int) : Decidable (Fine p n P) := by unfold Fine; infer_instance
instance (p : Int) (n : Nat) (P Q : Nat → Int) : Decidable (CloseWithinQuarterTurn p n P Q) := by unfold CloseWithinQuarterTurn; infer_instance

theorem mul_small {p M : Int} (hp : 0 < p) (h1 : -p < p * M) (h2 : p * M < p) : M = 0 := by
  rcases Int.lt_trichotomy M 0 with h | h | h
  · have hM : M + 1 ≤ 0 := h
    have := Int.mul_le_mul_of_nonneg_left (show M ≤ -1 by constructive_linarith) (Int.le_of_lt hp)
    rw [Int.mul_neg, Int.mul_one] at this; constructive_linarith
  · exact h
  · have hM : 0 + 1 ≤ M := h
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ M by constructive_linarith) (Int.le_of_lt hp)
    rw [Int.mul_one] at this; constructive_linarith

/-- One step of the leash: with all four short ways round less than a quarter turn, Q's step is P's step plus the
    change in the leash. -/
theorem leash_step {p P P' Q Q' : Int} (hp : 0 < p) (hs : Small p (shortStep p (P' - P)))
    (ht : Small p (shortStep p (Q' - Q))) (hr : Small p (shortStep p (Q - P))) (hr' : Small p (shortStep p (Q' - P'))) :
    shortStep p (Q' - Q) = shortStep p (P' - P) + (shortStep p (Q' - P') - shortStep p (Q - P)) := by
  have e : shortStep p (Q' - Q) - (shortStep p (P' - P) + (shortStep p (Q' - P') - shortStep p (Q - P))) =
      p * ((P' - P + p / 2) / p + (Q' - P' + p / 2) / p - (Q' - Q + p / 2) / p - (Q - P + p / 2) / p) := by
    rw [shortStep_eq, shortStep_eq, shortStep_eq, shortStep_eq, Int.mul_sub, Int.mul_sub, Int.mul_add]; constructive_linarith
  unfold Small at hs ht hr hr'
  generalize (P' - P + p / 2) / p + (Q' - P' + p / 2) / p - (Q' - Q + p / 2) / p - (Q - P + p / 2) / p = M at e
  generalize shortStep p (Q' - Q) = s1 at e ht ⊢
  generalize shortStep p (P' - P) = s2 at e hs ⊢
  generalize shortStep p (Q' - P') = s3 at e hr' ⊢
  generalize shortStep p (Q - P) = s4 at e hr ⊢
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hr'1, hr'2⟩ := hr'
  have := mul_small (M := M) hp (by constructive_linarith) (by constructive_linarith)
  rw [this, Int.mul_zero] at e; constructive_linarith

/-- **yield equal winding numbers by pointwise closeness within quarter turn** (was morph), one frame: blending a fine closed shape P to a fine closed shape Q, every point moving less than a
    quarter turn, keeps the turn sum.
    Plain words: Blend one closed shape into another; if no point moves too far, the number of times the shape winds round does not change.
    Formal: for fine closed point lists P, Q on a circle of p steps tied by `CloseWithinQuarterTurn p n P Q` (every point moves less than a quarter turn), turnSum p n Q = turnSum p n P.
    Was: morph (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: winding number and its stability under small change (dog-on-a-leash lemma, mathematics); nonzero winding rule (graphics, SVG fill-rule); Nyquist encirclement count (control engineering); topological charge (physics).
    Was: yield equal turn counts by pointwise closeness within quarter turn (naming pass, Dec 14, 2026).
-/
theorem yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn {p : Int} {n : Nat} {P Q : Nat → Int} (hp : 0 < p) (hP : Fine p n P) (hQ : Fine p n Q)
    (hL : CloseWithinQuarterTurn p n P Q) : turnSum p n Q = turnSum p n P := by
  let r : Nat → Int := fun j => shortStep p (Q (j % n) - P (j % n))
  have step : ∀ i < n, shortStep p (Q ((i + 1) % n) - Q (i % n)) =
      shortStep p (P ((i + 1) % n) - P (i % n)) + (r (i + 1) - r i) := by
    intro i hi
    have hm : (i + 1) % n < n := Nat.mod_lt _ (by constructive_linarith)
    have hi' : i % n = i := Nat.mod_eq_of_lt hi
    exact leash_step hp (hP i hi) (hQ i hi) (by simp only [hi']; exact hL i hi) (hL _ hm)
  unfold turnSum
  rw [stepSum_congr n step, stepSum_add, stepSum_telescope r n]
  have : r n = r 0 := by
    show shortStep p (Q (n % n) - P (n % n)) = shortStep p (Q (0 % n) - P (0 % n))
    rw [Nat.mod_self, Nat.zero_mod]
  constructive_linarith

/-- **morph** through keyframes: frames F 0, …, F N, each fine, each frame a short leash from the one before, keep
    the turn sum from the first frame to the last. -/
theorem equal_winding_numbers_across_frames {p : Int} {n : Nat} (F : Nat → Nat → Int) (hp : 0 < p) :
    ∀ N, (∀ j ≤ N, Fine p n (F j)) → (∀ j < N, CloseWithinQuarterTurn p n (F j) (F (j + 1))) → turnSum p n (F N) = turnSum p n (F 0)
  | 0, _, _ => rfl
  | N + 1, hF, hL => by
    rw [yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn hp (hF N (by constructive_linarith)) (hF (N + 1) (by constructive_linarith)) (hL N (by constructive_linarith)),
      equal_winding_numbers_across_frames F hp N (fun j hj => hF j (by constructive_linarith)) (fun j hj => hL j (by constructive_linarith))]

/-- The turn sum is a whole number of turns: p times an integer. -/
theorem turnSum_whole (p : Int) (n : Nat) (P : Nat → Int) : p ∣ turnSum p n P := by
  let q : Nat → Int := fun i => (P ((i + 1) % n) - P (i % n) + p / 2) / p
  have h1 : ∀ i < n, shortStep p (P ((i + 1) % n) - P (i % n)) =
      (P ((i + 1) % n) - P (i % n)) + (-(p * q i)) := by
    intro i _; rw [shortStep_eq]; simp only [q]; constructive_linarith
  have h2 : stepSum (fun i => P ((i + 1) % n) - P (i % n)) n = 0 := by
    have := stepSum_telescope (fun j => P (j % n)) n
    simp only [Nat.mod_self, Nat.zero_mod, Int.sub_self] at this; exact this
  unfold turnSum
  rw [stepSum_congr n h1, stepSum_add, h2, Int.zero_add]
  have neg : ∀ m, stepSum (fun i => -(p * q i)) m = p * (-(stepSum q m)) := by
    intro m; induction m with
    | zero => simp [stepSum]
    | succ m ih => simp only [stepSum]; rw [ih, Int.neg_add, Int.mul_add]; simp [Int.mul_neg]
  rw [neg]; exact Int.dvd_mul_right p _

/-- Turning every point by the same amount c keeps the turn sum exactly, however far it turns. -/
theorem morph_turn (p : Int) (n : Nat) (P : Nat → Int) (c : Int) :
    turnSum p n (fun i => P i + c) = turnSum p n P := by
  unfold turnSum; congr 1; funext i; congr 1; dsimp only; constructive_linarith

section Examples

-- A loop once round zero, read on a circle of 16 steps: six points, steps 3, 2, 3, 3, 2, 3. Its turn sum is 16:
-- one turn.
example : turnSum 16 6 (fun i => [0, 3, 5, 8, 11, 13].getD i 0) = 16 := by decide

-- The same loop pushed out of shape (two points moved by 1 step, a sixteenth of a turn) still turns once.
example : turnSum 16 6 (fun i => [0, 3, 6, 8, 10, 13].getD i 0) = 16 := by
  rw [yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn (P := fun i => [0, 3, 5, 8, 11, 13].getD i 0) (by decide) (by decide) (by decide) (by decide)]; decide

end Examples

end Moves.Animate
