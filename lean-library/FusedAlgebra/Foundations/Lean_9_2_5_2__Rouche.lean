/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche: Rouché's theorem (dog-on-a-leash form) in moves (tree 9.2.5.2)
  ===========================================================================================================

  Brennan, Dec 10, 2026 (call): step two of the showcase, proofs mostly covered by our moves, "so that we can start
  maybe finding stuff that might be helpful with Li Yang"; "if you can find a proof, it's mostly ours, and then has
  something you think might be helpful for Li Yang, that would be a great one to start on." Rouché first.

  The chain: **read octant** (new) turns a point of the plane into one of eight directions, exactly over the
  rationals, by four sign tests; **yield octants at most one apart by closeness within eighth turn** (new; was yield near octant) says two points within 45° of each other read octants
  at most one step apart; **yield within 45** (round 3) turns the leash 2·|f − g|² < |g|² into "within 45°";
  **morph** (built on 9.2.5.1) keeps the turn count. So two fine closed sampled curves on a short leash turn the same
  number of times (`rouche`), and a long leash taken in short hops does too (`rouche_frames`).

  The reader is the missing move round 3 named (the "angle reader"): the fundamental theorem's leash needed it too.
  Turning by 45° is exact over the rationals as (x, y) ↦ (x − y, x + y) (a turn plus a stretch by √2), so the eight
  octants are one octant turned seven times (`oct_rot`), and the 45° fact needs proving only from octant 0.

  Known math: Rouché's theorem (1862) and the dog-on-a-leash lemma (Poincaré–Bohl); the discrete form with a
  quarter-turn bound on each step is the standard one behind certified winding-number computations. This is the
  45° form (|f − g| < |g|/√2) in `rouche`; Rouché's own bound, |f − g| < |g| (90°), is `rouche_through_linear_interpolation`, which builds
  the in-between frames as a straight-line interpolation (the definition **interpolate linearly** and the move
  **yield neighbouring interpolation steps within eighth turn**, split from blend in Brennan's move review, Dec 14, 2026) and proves neighbouring frames within 45°; that each
  interpolated frame is itself a fine curve stays a hypothesis (the discrete form of continuity). The step from turn
  count to zero count (the argument principle) is not built.
  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Rouche

open Lean.Grind Moves.Shortcuts Moves.Roots Moves.Animate

/-! ## 1. The reader: one of eight directions, read exactly -/

/-- The wedge part of two points (the cross term of z·conj(w), up to sign): how far w turns from u. -/
def wedge (u z : Rat × Rat) : Rat := u.1 * z.2 - u.2 * z.1

/-- **read octant**: the octant of a point, 0 to 7 counterclockwise from the positive x-axis, each octant
    half-open (it holds its first edge). The origin reads 7; every statement below keeps away from it. -/
def oct (z : Rat × Rat) : Int :=
  if 0 < z.1 ∧ 0 ≤ z.2 ∧ z.2 < z.1 then 0
  else if 0 < z.1 ∧ z.1 ≤ z.2 then 1
  else if z.1 ≤ 0 ∧ 0 < z.2 ∧ -z.1 < z.2 then 2
  else if 0 < z.2 ∧ z.2 ≤ -z.1 then 3
  else if z.1 < 0 ∧ z.1 < z.2 ∧ z.2 ≤ 0 then 4
  else if z.2 < 0 ∧ z.2 ≤ z.1 ∧ z.1 < 0 then 5
  else if 0 ≤ z.1 ∧ z.2 < 0 ∧ z.1 < -z.2 then 6
  else 7

/-- Turning by 45° and stretching by √2, exact over the rationals. -/
def rot (z : Rat × Rat) : Rat × Rat := (z.1 - z.2, z.1 + z.2)

theorem oct_range (z : Rat × Rat) : 0 ≤ oct z ∧ oct z ≤ 7 := by
  unfold oct; repeat' split
  all_goals omega

theorem oct_rot (z : Rat × Rat) (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : oct (rot z) = (oct z + 1) % 8 := by
  unfold oct rot; dsimp only
  repeat' split
  all_goals first | rfl | constructive_linarith | grind

/-! ## 2. Within 45° reads as at most one octant apart -/

/-- Within 45°: the dot part beats the wedge part both ways.
    Was: Near (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
-/
def CloseWithinEighthTurn (P Q : Rat × Rat) : Prop := wedge P Q < dot P Q ∧ -wedge P Q < dot P Q

theorem rot_near {P Q : Rat × Rat} (h : CloseWithinEighthTurn P Q) : CloseWithinEighthTurn (rot P) (rot Q) := by
  unfold CloseWithinEighthTurn wedge dot rot at *; dsimp only at *; grind

theorem rot_ne {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ¬((rot z).1 = 0 ∧ (rot z).2 = 0) := by
  unfold rot; dsimp only; grind

/-- Turning by 45°, m times. -/
def rotN : Nat → Rat × Rat → Rat × Rat
  | 0, z => z
  | m + 1, z => rot (rotN m z)

theorem rotN_ne {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m, ¬((rotN m z).1 = 0 ∧ (rotN m z).2 = 0)
  | 0 => hz
  | m + 1 => rot_ne (rotN_ne hz m)

theorem rotN_near {P Q : Rat × Rat} (h : CloseWithinEighthTurn P Q) : ∀ m, CloseWithinEighthTurn (rotN m P) (rotN m Q)
  | 0 => h
  | m + 1 => rot_near (rotN_near h m)

theorem oct_rotN {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m : Nat, oct (rotN m z) = (oct z + m) % 8
  | 0 => by have := oct_range z; simp only [rotN]; omega
  | m + 1 => by
    simp only [rotN]; rw [oct_rot _ (rotN_ne hz m), oct_rotN hz m]; omega

/-- From octant 0, a point within 45° lies in octant 7, 0 or 1. -/
theorem near_from_zero {P Q : Rat × Rat} (hP : oct P = 0) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : CloseWithinEighthTurn P Q) :
    oct Q = 7 ∨ oct Q = 0 ∨ oct Q = 1 := by
  obtain ⟨a, b⟩ := P; obtain ⟨x, y⟩ := Q
  have hab : 0 < a ∧ 0 ≤ b ∧ b < a := by
    unfold oct at hP; dsimp only at hP; repeat' split at hP
    all_goals first | assumption | constructive_linarith
  obtain ⟨ha, hb, hba⟩ := hab
  unfold CloseWithinEighthTurn wedge dot at h; dsimp only at h hQ; obtain ⟨h1, h2⟩ := h
  have hu : 0 < a + b := by constructive_linarith
  have hv : 0 < a - b := by constructive_linarith
  have e1 : (a - b) * y < (a + b) * x := by constructive_linarith
  have e2 : 0 < (a - b) * x + (a + b) * y := by constructive_linarith
  have m1 := yield_product_monotone_in_one_input .strict .second e1 hu
  have m2 := yield_product_monotone_in_one_input .strict .second e2 hv
  have hx : 0 < x := by
    have s : 0 < ((a + b) * (a + b) + (a - b) * (a - b)) * x := by grind
    have hs : 0 ≤ (a + b) * (a + b) + (a - b) * (a - b) := by
      have := yield_product_keeps_sign_above_zero .strict hu hu; have := yield_product_keeps_sign_above_zero .strict hv hv; grind
    rcases Classical.em (0 < x) with hx | hx
    · exact hx
    · have := yield_product_monotone_in_one_input .weak .second (show x ≤ 0 by constructive_linarith) hs; grind
  have hy : -x ≤ y := by
    rcases Classical.em (y < -x) with hy | hy
    · have m3 := yield_product_monotone_in_one_input .strict .second hy hu
      have m4 : 0 ≤ b * x := yield_product_keeps_sign_above_zero .weak hb (yield_weak_bound_from_strict_bound hx)
      grind
    · constructive_linarith
  unfold oct; dsimp only
  repeat' split
  all_goals first | constructive_linarith | grind

/-- **yield octants at most one apart by closeness within eighth turn**: two points within 45° of each other read octants at most one step apart.
    Plain words: Two points within 45 degrees of each other fall in the same or neighbouring eighths of the circle.
    Formal: for nonzero P, Q with CloseWithinEighthTurn P Q, the short step from oct P to oct Q is small: Small 8 (shortStep 8 (oct Q − oct P)).
    Was: yield near octant (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_octants_at_most_one_apart_by_closeness_within_eighth_turn {P Q : Rat × Rat} (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0))
    (h : CloseWithinEighthTurn P Q) : Small 8 (shortStep 8 (oct Q - oct P)) := by
  have rP := oct_range P; have rQ := oct_range Q
  have k := near_from_zero (P := rotN (8 - oct P).toNat P) (Q := rotN (8 - oct P).toNat Q)
    (by rw [oct_rotN hP]; omega) (rotN_ne hQ _) (rotN_near h _)
  rw [oct_rotN hQ] at k
  unfold Small shortStep; omega

/-! ## 3. Rouché -/

/-- Lagrange's identity for pairs: squared sizes multiply into the dot part squared plus the wedge part squared. -/
theorem lagrange (P Q : Rat × Rat) : size2 P * size2 Q = dot P Q * dot P Q + wedge P Q * wedge P Q := by
  unfold size2 dot wedge; constructive_ring

/-- The size form of "within 45°" (what `within_eighth_turn_of_squared_gap` hands back) is `CloseWithinEighthTurn`. -/
theorem near_of_within {P Q : Rat × Rat} (hd : 0 < dot P Q) (h : size2 P * size2 Q < 2 * (dot P Q * dot P Q)) :
    CloseWithinEighthTurn P Q := by
  rw [lagrange] at h
  have hw : wedge P Q * wedge P Q < dot P Q * dot P Q := by constructive_linarith
  constructor
  · rcases Classical.em (wedge P Q < dot P Q) with h1 | h1
    · exact h1
    · have := yield_product_monotone_in_one_input .weak .second (show dot P Q ≤ wedge P Q by constructive_linarith) (yield_weak_bound_from_strict_bound hd)
      have := yield_product_monotone_in_one_input .weak .second (show dot P Q ≤ wedge P Q by constructive_linarith)
        (show 0 ≤ wedge P Q by constructive_linarith)
      grind
  · rcases Classical.em (-wedge P Q < dot P Q) with h1 | h1
    · exact h1
    · have := yield_product_monotone_in_one_input .weak .second (show dot P Q ≤ -wedge P Q by constructive_linarith) (yield_weak_bound_from_strict_bound hd)
      have := yield_product_monotone_in_one_input .weak .second (show dot P Q ≤ -wedge P Q by constructive_linarith)
        (show 0 ≤ -wedge P Q by constructive_linarith)
      grind

/-- **TurnFraction**, a setting: how close in angle, a quarter turn (90°) or an eighth turn (45°). -/
inductive TurnFraction
  | quarter
  | eighth

/-- The gap bound for each setting: |Q − P|² < |P|² for a quarter turn, 2·|Q − P|² < |P|² for an eighth. -/
@[reducible] def TurnFraction.gapBound : TurnFraction → Rat × Rat → Rat × Rat → Prop
  | .quarter, P, Q => size2 (csub Q P) < size2 P
  | .eighth, P, Q => 2 * size2 (csub Q P) < size2 P

/-- What each setting hands back: Q's reading along P is positive (within a quarter turn), or `CloseWithinEighthTurn`. -/
@[reducible] def TurnFraction.close : TurnFraction → Rat × Rat → Rat × Rat → Prop
  | .quarter, P, Q => 0 < dot P Q
  | .eighth, P, Q => CloseWithinEighthTurn P Q

/-- **yield closeness within turn fraction by squared gap bound** (merges yield within 45 and dot_pos_of_leash,
    Brennan's move review, Dec 14, 2026: "Merge the gap rules").
    Plain words: If a point is close enough to a reference point, it points within a quarter turn, or with a
    tighter bound within an eighth of a turn, of it.
    Formal: for a setting t, t.gapBound P Q → t.close P Q. Settings: quarter turn, |Q − P|² < |P|² gives 0 < P·Q
    (was dot_pos_of_leash); eighth turn, 2·|Q − P|² < |P|² gives `CloseWithinEighthTurn P Q`, the size form of
    within 45° (was yield within 45; `near_of_within` is its internal step). Familiar names: the Cauchy–Schwarz
    inequality on the gap; the leash of Rouché's theorem.
    Mathlib: `inner_mul_le_norm_mul_norm`, `real_inner_self_eq_norm_sq` (on inner product spaces).
    Was: yield within 45 and dot_pos_of_leash. -/
theorem yield_closeness_within_turn_fraction_by_squared_gap_bound (t : TurnFraction) {P Q : Rat × Rat}
    (h : t.gapBound P Q) : t.close P Q := by
  cases t with
  | quarter =>
    have := size2_nonneg Q
    simp only [TurnFraction.gapBound] at h
    show 0 < dot P Q
    unfold size2 csub dot at *; dsimp only at *; constructive_linarith
  | eighth =>
    simp only [TurnFraction.gapBound] at h
    have hp : 0 < size2 P := by have := size2_nonneg (csub Q P); constructive_linarith
    have w := within_eighth_turn_of_squared_gap hp h
    exact near_of_within w.1 w.2

theorem ne_of_pos {z : Rat × Rat} (h : 0 < size2 z) : ¬(z.1 = 0 ∧ z.2 = 0) := by
  intro ⟨h1, h2⟩; unfold size2 at h; rw [h1, h2] at h; constructive_linarith

/-- The octant reading of a sampled closed curve. -/
def reading (f : Nat → Rat × Rat) : Nat → Int := fun i => oct (f i)

/-- A closed sampled curve is fine when each sample is within 45° of the next (closing back to the first). -/
def FineCurve (n : Nat) (f : Nat → Rat × Rat) : Prop :=
  ∀ i < n, ¬((f i).1 = 0 ∧ (f i).2 = 0) ∧ CloseWithinEighthTurn (f i) (f ((i + 1) % n))

theorem fine_reading {n : Nat} {f : Nat → Rat × Rat} (h : FineCurve n f) : Fine 8 n (reading f) := by
  intro i hi
  have hm : (i + 1) % n < n := Nat.mod_lt _ (by constructive_linarith)
  have hi' : i % n = i := Nat.mod_eq_of_lt hi
  unfold reading; rw [hi']
  exact yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (h i hi).1 (h _ hm).1 (h i hi).2

/-- **Rouché, dog-on-a-leash form, in moves**: two fine closed sampled curves, each sample of f within 45° of the
    same sample of g, turn the same number of times. -/
theorem rouche_near {n : Nat} {f g : Nat → Rat × Rat} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, CloseWithinEighthTurn (g i) (f i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) :=
  yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn (by decide) (fine_reading hg) (fine_reading hf)
    (fun i hi => yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (hg i hi).1 (hf i hi).1 (hL i hi))

/-- **Rouché, size form**: the leash 2·|f − g|² < |g|² at every sample (f within 45° of g, shown by
    `yield_closeness_within_turn_fraction_by_squared_gap_bound`) keeps the turn count. -/
theorem rouche {n : Nat} {f g : Nat → Rat × Rat} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, 2 * size2 (csub (f i) (g i)) < size2 (g i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) := by
  apply rouche_near hf hg
  intro i hi
  exact yield_closeness_within_turn_fraction_by_squared_gap_bound .eighth (hL i hi)

/-- **Rouché through frames** (the leash taken in short hops): frames 0, …, N, each a fine closed curve, each
    frame within 45° of the one before at every sample, keep the turn count from the first frame to the last. -/
theorem rouche_frames {n : Nat} (F : Nat → Nat → Rat × Rat) :
    ∀ N, (∀ j ≤ N, FineCurve n (F j)) → (∀ j < N, ∀ i < n, CloseWithinEighthTurn (F j i) (F (j + 1) i)) →
      turnSum 8 n (reading (F N)) = turnSum 8 n (reading (F 0)) := by
  intro N hF hL
  exact equal_winding_numbers_across_frames (fun j => reading (F j)) (by decide) N (fun j hj => fine_reading (hF j hj))
    (fun j hj i hi => yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (hF j (by constructive_linarith) i hi).1 (hF (j + 1) (by constructive_linarith) i hi).1 (hL j hj i hi))
/-! ## 4. A worked check: z + (1/2, 1/3) around a square turns once, read off z by the leash -/

/-- Sixteen points round the square of side 4 about the origin. -/
def sq16 : List (Rat × Rat) := [(2,0),(2,1),(2,2),(1,2),(0,2),(-1,2),(-2,2),(-2,1),(-2,0),(-2,-1),(-2,-2),(-1,-2),(0,-2),(1,-2),(2,-2),(2,-1)]
def sqLoop (i : Nat) : Rat × Rat := sq16.getD i (0,0)
/-- The square turns once: eight octant steps. -/
example : turnSum 8 16 (reading sqLoop) = 8 := by decide
instance (P Q : Rat × Rat) : Decidable (CloseWithinEighthTurn P Q) := inferInstanceAs (Decidable (_ ∧ _))
instance (n : Nat) (f : Nat → Rat × Rat) : Decidable (FineCurve n f) := by unfold FineCurve; infer_instance
example : FineCurve 16 sqLoop := by decide +kernel
/-- The square shifted by (1/2, 1/3): its own samples, read through Rouché. -/
def shifted (i : Nat) : Rat × Rat := cadd (sqLoop i) (1/2, 1/3)
example : turnSum 8 16 (reading shifted) = 8 := by
  rw [rouche (g := sqLoop) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide
/-! ## 5. Rouché's own bound (90°), through linear interpolation

A leash up to 90° is taken as a run of 45° hops along the straight-line interpolation from g to f (`interpolate_linearly`, the scaled lerp
(N − j)·g + j·f). With dot g f > 0 and enough frames (`Room`), neighbouring frames are within 45° (`yield_neighbouring_interpolation_steps_within_eighth_turn`),
whatever the sizes; zoom keeps the reading (`oct_smul`), so the end frames N·g and N·f read as g and f. -/

theorem mul_lt_iff {c x y : Rat} (hc : 0 < c) : c * x < c * y ↔ x < y := by
  constructor
  · intro h; rcases Classical.em (x < y) with h1 | h1
    · exact h1
    · have := yield_product_monotone_in_one_input .weak .second (show y ≤ x by constructive_linarith) (yield_weak_bound_from_strict_bound hc); grind
  · intro h; exact yield_product_monotone_in_one_input .strict .second h hc

theorem mul_le_iff {c x y : Rat} (hc : 0 < c) : c * x ≤ c * y ↔ x ≤ y := by
  constructor
  · intro h; rcases Classical.em (x ≤ y) with h1 | h1
    · exact h1
    · have := yield_product_monotone_in_one_input .strict .second (show y < x by constructive_linarith) hc; grind
  · intro h; exact yield_product_monotone_in_one_input .weak .second h (yield_weak_bound_from_strict_bound hc)

/-- **zoom keeps the reading**: scaling a point by c > 0 keeps its octant. -/
theorem oct_smul {c : Rat} (hc : 0 < c) (z : Rat × Rat) : oct (smul c z) = oct z := by
  have l1 : ∀ x y : Rat, (c * x < c * y) = (x < y) := fun x y => propext (mul_lt_iff hc)
  have l2 : ∀ x y : Rat, (c * x ≤ c * y) = (x ≤ y) := fun x y => propext (mul_le_iff hc)
  have z0 : (0 : Rat) = c * 0 := by constructive_ring
  have l3 : ∀ x : Rat, (0 < c * x) = (0 < x) := fun x => by rw [z0]; simp only [l1]; grind
  have l4 : ∀ x : Rat, (0 ≤ c * x) = (0 ≤ x) := fun x => by rw [z0]; simp only [l2]; grind
  have l5 : ∀ x : Rat, (c * x < 0) = (x < 0) := fun x => by rw [z0]; simp only [l1]; grind
  have l6 : ∀ x : Rat, (c * x ≤ 0) = (x ≤ 0) := fun x => by rw [z0]; simp only [l2]; grind
  have en : ∀ x : Rat, -(c * x) = c * (-x) := fun _ => by constructive_ring
  unfold oct smul; dsimp only
  simp only [en, l1, l2, l3, l4, l5, l6]

/-- **interpolate linearly** (a definition; split from the move blend, Brennan's move review, Dec 14, 2026: "Split and
    rename"). Frame j of N on the straight line from A to B: (N − j)·A + j·B (a scaled lerp, so it stays in the fractions).
    Plain words: Slide from one point to another in N even steps, staying in fractions.
    Formal: interpolate_linearly N j A B = (N − j)·A + j·B, the scaled straight-line interpolation; frame 0 is N·A and frame N is N·B.
  -/
def interpolate_linearly (N j : Nat) (A B : Rat × Rat) : Rat × Rat := cadd (smul ((N : Rat) - j) A) (smul (j : Rat) B)

/-- Enough frames: the interpolation's frames are fine enough when 2N·|wedge A B| < (N² − 1)·min(|A|², |B|²). -/
def Room (N : Nat) (A B : Rat × Rat) : Prop :=
  2 * (N : Rat) * wedge A B < ((N : Rat) * N - 1) * size2 A ∧ -(2 * (N : Rat) * wedge A B) < ((N : Rat) * N - 1) * size2 A ∧
  2 * (N : Rat) * wedge A B < ((N : Rat) * N - 1) * size2 B ∧ -(2 * (N : Rat) * wedge A B) < ((N : Rat) * N - 1) * size2 B

theorem interpolation_steps_core {x y a b d w : Rat} (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (h1 : 2 * (x + y) * w < ((x + y) * (x + y) - 1) * a) (h2 : -(2 * (x + y) * w) < ((x + y) * (x + y) - 1) * a)
    (h3 : 2 * (x + y) * w < ((x + y) * (x + y) - 1) * b) (h4 : -(2 * (x + y) * w) < ((x + y) * (x + y) - 1) * b) :
    (x + y) * w < x * (x - 1) * a + y * (y + 1) * b + (2 * x * y + x - y) * d ∧
    -((x + y) * w) < x * (x - 1) * a + y * (y + 1) * b + (2 * x * y + x - y) * d := by
  have hc : 0 ≤ (2 * x * y + x - y) * d := by
    have : 0 ≤ y * (2 * x - 1) := yield_product_keeps_sign_above_zero .weak hy (by constructive_linarith)
    exact yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (yield_weak_bound_from_strict_bound hd)
  have sq : 0 ≤ (x - y - 1) * (x - y - 1) := Moves.Missing.sq_nonneg _
  have hyy : 0 ≤ y * (y + 1) := yield_product_keeps_sign_above_zero .weak hy (by constructive_linarith)
  have hxx : 0 ≤ x * (x - 1) := yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (by constructive_linarith)
  rcases Classical.em (a ≤ b) with hab | hab
  · have m1 := yield_product_monotone_in_one_input .weak .second hab hyy
    have m2 := yield_product_keeps_sign_above_zero .weak ha sq
    constructor <;> grind
  · have m1 := yield_product_monotone_in_one_input .weak .second (show b ≤ a by constructive_linarith) hxx
    have m2 := yield_product_keeps_sign_above_zero .weak hb sq
    constructor <;> grind

/-- **yield neighbouring interpolation steps within eighth turn** (split from blend, Brennan's move review, Dec 14,
    2026: "Split and rename"; was blend_near).
    Plain words: Walk in a straight line from A to B in N even steps; if A and B point less than a quarter turn apart
    and the steps are fine enough, each step points within an eighth of a turn of the one before.
    Formal: for j < N, dot A B > 0 and Room N A B, CloseWithinEighthTurn (interpolate_linearly N j A B)
    (interpolate_linearly N (j + 1) A B). Familiar names: linear interpolation (lerp), a straight-line homotopy.
    Mathlib: `AffineMap.lineMap`. -/
theorem yield_neighbouring_interpolation_steps_within_eighth_turn {N j : Nat} {A B : Rat × Rat} (hj : j < N) (hd : 0 < dot A B) (hR : Room N A B) :
    CloseWithinEighthTurn (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) := by
  have hx : (1 : Rat) ≤ (N : Rat) - j := by
    have : j + 1 ≤ N := hj
    have : ((j + 1 : Nat) : Rat) ≤ (N : Rat) := by exact_mod_cast this
    grind
  have hy : (0 : Rat) ≤ (j : Rat) := by exact_mod_cast Nat.zero_le j
  have hN : (N : Rat) = ((N : Rat) - j) + j := by constructive_ring
  obtain ⟨r1, r2, r3, r4⟩ := hR
  rw [hN] at r1 r2 r3 r4
  have k := interpolation_steps_core hx hy (size2_nonneg A) (size2_nonneg B) hd r1 r2 r3 r4
  have ew : wedge (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) = ((N : Rat) - j + j) * wedge A B := by
    unfold wedge interpolate_linearly cadd smul; dsimp only; push_cast; constructive_ring
  have ed : dot (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) = ((N : Rat) - j) * ((N : Rat) - j - 1) * size2 A +
      (j : Rat) * (j + 1) * size2 B + (2 * ((N : Rat) - j) * j + ((N : Rat) - j) - j) * dot A B := by
    unfold dot interpolate_linearly cadd smul size2; dsimp only; push_cast; constructive_ring
  unfold CloseWithinEighthTurn; rw [ew, ed]; exact k

theorem interpolate_linearly_first_step (N : Nat) (A B : Rat × Rat) : interpolate_linearly N 0 A B = smul (N : Rat) A := by
  unfold interpolate_linearly cadd smul; ext <;> simp <;> constructive_ring

theorem interpolate_linearly_last_step (N : Nat) (A B : Rat × Rat) : interpolate_linearly N N A B = smul (N : Rat) B := by
  unfold interpolate_linearly cadd smul; ext <;> simp <;> constructive_ring

theorem reading_zoom {c : Rat} (hc : 0 < c) (f : Nat → Rat × Rat) : reading (fun i => smul c (f i)) = reading f := by
  funext i; unfold reading; exact oct_smul hc (f i)

/-- **Rouché, Rouché's own bound, through linear interpolation**: f within 90° of g at every sample (dot g f > 0, which
    |f − g| < |g| gives), with enough frames and every frame of the straight-line interpolation a fine curve, turns as g does. -/
theorem rouche_through_linear_interpolation {n N : Nat} {f g : Nat → Rat × Rat} (hN : 0 < N)
    (hF : ∀ j ≤ N, FineCurve n (fun i => interpolate_linearly N j (g i) (f i)))
    (hd : ∀ i < n, 0 < dot (g i) (f i)) (hR : ∀ i < n, Room N (g i) (f i)) :
    turnSum 8 n (reading f) = turnSum 8 n (reading g) := by
  have k := rouche_frames (fun j i => interpolate_linearly N j (g i) (f i)) N hF (fun j hj i hi => yield_neighbouring_interpolation_steps_within_eighth_turn hj (hd i hi) (hR i hi))
  have hc : (0 : Rat) < N := by exact_mod_cast hN
  have e1 : reading (fun i => interpolate_linearly N N (g i) (f i)) = reading f := by
    simp only [interpolate_linearly_last_step]; exact reading_zoom hc f
  have e0 : reading (fun i => interpolate_linearly N 0 (g i) (f i)) = reading g := by
    simp only [interpolate_linearly_first_step]; exact reading_zoom hc g
  rw [e1, e0] at k; exact k

/-- **yield winding number of constant loop equal zero**: a curve standing still turns zero times.
    Plain words: A curve that stands still does not turn at all.
    Formal: turnSum p n (fun _ => k) = 0 for any constant point k.
    Was: yield no turns (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: winding number of a null-homotopic loop is zero (topology); winding number zero means outside (graphics, point-in-polygon); topological charge (physics).
    Was: yield turn count of constant loop equal zero (naming pass, Dec 14, 2026: "All of them").
-/
theorem yield_winding_number_of_constant_loop_equal_zero {p : Int} (hp : 0 < p) (n : Nat) (k : Int) : turnSum p n (fun _ => k) = 0 := by
  unfold turnSum
  have z : shortStep p 0 = 0 := unwrap_step (by omega) (by omega)
  have : ∀ m, stepSum (fun i => shortStep p ((fun _ => k) ((i + 1) % n) - (fun _ => k) (i % n))) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [stepSum, Int.sub_self, z] at *; rw [ih]; rfl
  exact this n

/-! ## 6. A worked check of Rouché's own bound -/

/-- 64 points round the square of side 4, a quarter apart. -/
def sq64 (i : Nat) : Rat × Rat :=
  let k : Int := (i % 64 : Nat)
  let s : Rat := (k % 16 : Int) / 4
  if k < 16 then (2, -2 + s) else if k < 32 then (2 - s, 2) else if k < 48 then (-2, 2 - s) else (-2 + s, -2)
def far (i : Nat) : Rat × Rat := cadd (sq64 i) (3/2, 0)
instance (N : Nat) (A B : Rat × Rat) : Decidable (Room N A B) := by unfold Room; infer_instance
/-! Cached values (docs/CACHED-VALUES.md): each computed once here, by the kernel, and cited by name after. -/
/-- Cached: the 64-point square turns once (eight eighth-turns). -/
theorem cached_sq64_turns_once : turnSum 8 64 (reading sq64) = 8 := by decide +kernel
/-- Cached: at every sample the square and its shift by (3/2, 0) point less than 90° apart.
Name: 90 is the angle in degrees; the statement says it as a positive dot product. -/
theorem cached_sq64_and_far_point_within_90 : ∀ i < 64, 0 < dot (sq64 i) (far i) := by decide +kernel
/-- Cached: eight frames give room enough between the square and its shift at every sample. -/
theorem cached_sq64_and_far_have_room_in_8_frames : ∀ i < 64, Room 8 (sq64 i) (far i) := by decide +kernel
/-- Cached: every one of the nine frames from the square to its shift is sampled finely enough. -/
theorem cached_sq64_to_far_frames_sampled_finely : ∀ j ≤ 8, FineCurve 64 (fun i => interpolate_linearly 8 j (sq64 i) (far i)) := by
  decide +kernel
/-- The square shifted by (3/2, 0) turns once, read off the square through Rouché's own bound. Here the 45° form
    does not apply: at (−2, 0) the leash's size², 9/4, is more than half the square's, 4. -/
example : turnSum 8 64 (reading far) = 8 := by
  rw [rouche_through_linear_interpolation (N := 8) (g := sq64) (by decide) cached_sq64_to_far_frames_sampled_finely
    cached_sq64_and_far_point_within_90 cached_sq64_and_far_have_room_in_8_frames]
  exact cached_sq64_turns_once
end Moves.Rouche
