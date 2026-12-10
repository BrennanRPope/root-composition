/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche: Rouché's theorem (dog-on-a-leash form) in moves (tree 9.2.5.2)
  ===========================================================================================================

  Brennan, Dec 10, 2026 (call): step two of the showcase, proofs mostly covered by our moves, "so that we can start
  maybe finding stuff that might be helpful with Li Yang"; "if you can find a proof, it's mostly ours, and then has
  something you think might be helpful for Li Yang, that would be a great one to start on." Rouché first.

  The chain: **read octant** (new) turns a point of the plane into one of eight directions, exactly over the
  rationals, by four sign tests; **yield near octant** (new) says two points within 45° of each other read octants
  at most one step apart; **yield within 45** (round 3) turns the leash 2·|f − g|² < |g|² into "within 45°";
  **morph** (built on 9.2.5.1) keeps the turn count. So two fine closed sampled curves on a short leash turn the same
  number of times (`rouche`), and a long leash taken in short hops does too (`rouche_frames`).

  The reader is the missing move round 3 named (the "angle reader"): the fundamental theorem's leash needed it too.
  Turning by 45° is exact over the rationals as (x, y) ↦ (x − y, x + y) (a turn plus a stretch by √2), so the eight
  octants are one octant turned seven times (`oct_rot`), and the 45° fact needs proving only from octant 0.

  Known math: Rouché's theorem (1862) and the dog-on-a-leash lemma (Poincaré–Bohl); the discrete form with a
  quarter-turn bound on each step is the standard one behind certified winding-number computations. This is the
  45° form (|f − g| < |g|/√2). Rouché's own bound is |f − g| < |g|; `rouche_frames` takes a longer leash as short
  hops, but the in-between frames, and their fineness, are its hypotheses, not built. The step from turn count to
  zero count (the argument principle) is not built either.
  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate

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
  all_goals first | rfl | omega | grind

/-! ## 2. Within 45° reads as at most one octant apart -/

/-- Within 45°: the dot part beats the wedge part both ways. -/
def Near (P Q : Rat × Rat) : Prop := wedge P Q < dot P Q ∧ -wedge P Q < dot P Q

theorem rot_near {P Q : Rat × Rat} (h : Near P Q) : Near (rot P) (rot Q) := by
  unfold Near wedge dot rot at *; dsimp only at *; grind

theorem rot_ne {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ¬((rot z).1 = 0 ∧ (rot z).2 = 0) := by
  unfold rot; dsimp only; grind

/-- Turning by 45°, m times. -/
def rotN : Nat → Rat × Rat → Rat × Rat
  | 0, z => z
  | m + 1, z => rot (rotN m z)

theorem rotN_ne {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m, ¬((rotN m z).1 = 0 ∧ (rotN m z).2 = 0)
  | 0 => hz
  | m + 1 => rot_ne (rotN_ne hz m)

theorem rotN_near {P Q : Rat × Rat} (h : Near P Q) : ∀ m, Near (rotN m P) (rotN m Q)
  | 0 => h
  | m + 1 => rot_near (rotN_near h m)

theorem oct_rotN {z : Rat × Rat} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m : Nat, oct (rotN m z) = (oct z + m) % 8
  | 0 => by have := oct_range z; simp only [rotN]; omega
  | m + 1 => by
    simp only [rotN]; rw [oct_rot _ (rotN_ne hz m), oct_rotN hz m]; omega

/-- From octant 0, a point within 45° lies in octant 7, 0 or 1. -/
theorem near_from_zero {P Q : Rat × Rat} (hP : oct P = 0) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : Near P Q) :
    oct Q = 7 ∨ oct Q = 0 ∨ oct Q = 1 := by
  obtain ⟨a, b⟩ := P; obtain ⟨x, y⟩ := Q
  have hab : 0 < a ∧ 0 ≤ b ∧ b < a := by
    unfold oct at hP; dsimp only at hP; repeat' split at hP
    all_goals first | assumption | omega
  obtain ⟨ha, hb, hba⟩ := hab
  unfold Near wedge dot at h; dsimp only at h hQ; obtain ⟨h1, h2⟩ := h
  have hu : 0 < a + b := by grind
  have hv : 0 < a - b := by grind
  have e1 : (a - b) * y < (a + b) * x := by grind
  have e2 : 0 < (a - b) * x + (a + b) * y := by grind
  have m1 := Rat.mul_lt_mul_of_pos_left e1 hu
  have m2 := Rat.mul_lt_mul_of_pos_left e2 hv
  have hx : 0 < x := by
    have s : 0 < ((a + b) * (a + b) + (a - b) * (a - b)) * x := by grind
    have hs : 0 ≤ (a + b) * (a + b) + (a - b) * (a - b) := by
      have := Rat.mul_pos hu hu; have := Rat.mul_pos hv hv; grind
    rcases Classical.em (0 < x) with hx | hx
    · exact hx
    · have := Rat.mul_le_mul_of_nonneg_left (show x ≤ 0 by grind) hs; grind
  have hy : -x ≤ y := by
    rcases Classical.em (y < -x) with hy | hy
    · have m3 := Rat.mul_lt_mul_of_pos_left hy hu
      have m4 : 0 ≤ b * x := Rat.mul_nonneg hb (Rat.le_of_lt hx)
      grind
    · grind
  unfold oct; dsimp only
  repeat' split
  all_goals first | omega | grind

/-- **yield near octant**: two points within 45° of each other read octants at most one step apart. -/
theorem yield_near_octant {P Q : Rat × Rat} (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0))
    (h : Near P Q) : Small 8 (shortStep 8 (oct Q - oct P)) := by
  have rP := oct_range P; have rQ := oct_range Q
  have k := near_from_zero (P := rotN (8 - oct P).toNat P) (Q := rotN (8 - oct P).toNat Q)
    (by rw [oct_rotN hP]; omega) (rotN_ne hQ _) (rotN_near h _)
  rw [oct_rotN hQ] at k
  unfold Small shortStep; omega

/-! ## 3. Rouché -/

/-- Lagrange's identity for pairs: squared sizes multiply into the dot part squared plus the wedge part squared. -/
theorem lagrange (P Q : Rat × Rat) : size2 P * size2 Q = dot P Q * dot P Q + wedge P Q * wedge P Q := by
  unfold size2 dot wedge; grind

/-- The size form of "within 45°" (what `yield_within_45` hands back) is `Near`. -/
theorem near_of_within {P Q : Rat × Rat} (hd : 0 < dot P Q) (h : size2 P * size2 Q < 2 * (dot P Q * dot P Q)) :
    Near P Q := by
  rw [lagrange] at h
  have hw : wedge P Q * wedge P Q < dot P Q * dot P Q := by grind
  constructor
  · rcases Classical.em (wedge P Q < dot P Q) with h1 | h1
    · exact h1
    · have := Rat.mul_le_mul_of_nonneg_left (show dot P Q ≤ wedge P Q by grind) (Rat.le_of_lt hd)
      have := Rat.mul_le_mul_of_nonneg_left (show dot P Q ≤ wedge P Q by grind)
        (show 0 ≤ wedge P Q by grind)
      grind
  · rcases Classical.em (-wedge P Q < dot P Q) with h1 | h1
    · exact h1
    · have := Rat.mul_le_mul_of_nonneg_left (show dot P Q ≤ -wedge P Q by grind) (Rat.le_of_lt hd)
      have := Rat.mul_le_mul_of_nonneg_left (show dot P Q ≤ -wedge P Q by grind)
        (show 0 ≤ -wedge P Q by grind)
      grind

theorem ne_of_pos {z : Rat × Rat} (h : 0 < size2 z) : ¬(z.1 = 0 ∧ z.2 = 0) := by
  intro ⟨h1, h2⟩; unfold size2 at h; rw [h1, h2] at h; grind

/-- The octant reading of a sampled closed curve. -/
def reading (f : Nat → Rat × Rat) : Nat → Int := fun i => oct (f i)

/-- A closed sampled curve is fine when each sample is within 45° of the next (closing back to the first). -/
def FineCurve (n : Nat) (f : Nat → Rat × Rat) : Prop :=
  ∀ i < n, ¬((f i).1 = 0 ∧ (f i).2 = 0) ∧ Near (f i) (f ((i + 1) % n))

theorem fine_reading {n : Nat} {f : Nat → Rat × Rat} (h : FineCurve n f) : Fine 8 n (reading f) := by
  intro i hi
  have hm : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  have hi' : i % n = i := Nat.mod_eq_of_lt hi
  unfold reading; rw [hi']
  exact yield_near_octant (h i hi).1 (h _ hm).1 (h i hi).2

/-- **Rouché, dog-on-a-leash form, in moves**: two fine closed sampled curves, each sample of f within 45° of the
    same sample of g, turn the same number of times. -/
theorem rouche_near {n : Nat} {f g : Nat → Rat × Rat} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, Near (g i) (f i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) :=
  morph (by decide) (fine_reading hg) (fine_reading hf)
    (fun i hi => yield_near_octant (hg i hi).1 (hf i hi).1 (hL i hi))

/-- **Rouché, size form**: the leash 2·|f − g|² < |g|² at every sample (f within 45° of g, shown by
    `yield_within_45`) keeps the turn count. -/
theorem rouche {n : Nat} {f g : Nat → Rat × Rat} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, 2 * size2 (csub (f i) (g i)) < size2 (g i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) := by
  apply rouche_near hf hg
  intro i hi
  have hp : 0 < size2 (g i) := by have := size2_nonneg (csub (f i) (g i)); have := hL i hi; grind
  have w := yield_within_45 hp (hL i hi)
  exact near_of_within w.1 w.2

/-- **Rouché through frames** (the leash taken in short hops): frames 0, …, N, each a fine closed curve, each
    frame within 45° of the one before at every sample, keep the turn count from the first frame to the last. -/
theorem rouche_frames {n : Nat} (F : Nat → Nat → Rat × Rat) :
    ∀ N, (∀ j ≤ N, FineCurve n (F j)) → (∀ j < N, ∀ i < n, Near (F j i) (F (j + 1) i)) →
      turnSum 8 n (reading (F N)) = turnSum 8 n (reading (F 0)) := by
  intro N hF hL
  exact morph_frames (fun j => reading (F j)) (by decide) N (fun j hj => fine_reading (hF j hj))
    (fun j hj i hi => yield_near_octant (hF j (by omega) i hi).1 (hF (j + 1) (by omega) i hi).1 (hL j hj i hi))
/-! ## 4. A worked check: z + (1/2, 1/3) around a square turns once, read off z by the leash -/

/-- Sixteen points round the square of side 4 about the origin. -/
def sq16 : List (Rat × Rat) := [(2,0),(2,1),(2,2),(1,2),(0,2),(-1,2),(-2,2),(-2,1),(-2,0),(-2,-1),(-2,-2),(-1,-2),(0,-2),(1,-2),(2,-2),(2,-1)]
def sqLoop (i : Nat) : Rat × Rat := sq16.getD i (0,0)
/-- The square turns once: eight octant steps. -/
example : turnSum 8 16 (reading sqLoop) = 8 := by decide
instance (P Q : Rat × Rat) : Decidable (Near P Q) := inferInstanceAs (Decidable (_ ∧ _))
instance (n : Nat) (f : Nat → Rat × Rat) : Decidable (FineCurve n f) := by unfold FineCurve; infer_instance
example : FineCurve 16 sqLoop := by decide +kernel
/-- The square shifted by (1/2, 1/3): its own samples, read through Rouché. -/
def shifted (i : Nat) : Rat × Rat := cadd (sqLoop i) (1/2, 1/3)
example : turnSum 8 16 (reading shifted) = 8 := by
  rw [rouche (g := sqLoop) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide
end Moves.Rouche
