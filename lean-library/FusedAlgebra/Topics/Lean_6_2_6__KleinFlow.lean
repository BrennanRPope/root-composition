/-
  FusedAlgebra.Topics.Lean_6_2_6__KleinFlow: what a twist does to the bookkeeping of a flow (tree 6.2.6)
  =======================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Pages:
  topics/6__big-problems/6_2_6__klein-flow/README.md and its 6_2_6_1__periodic-box/README.md.

  The Klein bottle is a torus folded by a glide: slide half way along x and flip y. Spin seen in this mirror turns the
  other way. Everything here follows from that one minus sign, and nothing needs real numbers:
  - on a grid the glide only reshuffles the points, so the total of anything that flips sign equals minus itself, and is 0
    (the sign-reversing recipe of `yield_aggregate_zero_by_undoing_permutation`); so are the totals of its odd powers (`sum_comp_eq_zero_of_odd`);
  - the only steady sweeping flow that survives runs along the glide (`uniform_flow_iff`);
  - a steady flow's rule from streamfunction to spin is odd (`relation_odd`);
  - the round lone vortex is the square case of (A² + B²)² = 4A²B² + (A² − B²)² (`lone_vortex`);
  - in the box, gliding twice is one plain slide (`glide_glide`), and a glide reverses the turning axis of every pair of
    arrows except its own flipped direction (`cross3_glideArrow`), so a vortex tube's partner across the twist spins the other way.

  **What replaced what.** The Mathlib files in the pages' folders check the tubes one direction at a time with a 3×3
  matrix and its determinant. Here the flip is read off the cross product itself, for all arrows at once.

  Known: every fact is standard (pseudo-scalars on a non-orientable surface, axial vectors). Ours: the reading for flows on the
  Klein bottle, and the statements over any ring.
-/
import FusedAlgebra.Topics.Lean_0_4_4_4__Monopole
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets

namespace KleinFlow

open CircleOp Lean.Grind Monopole Moves.Borrowed

section Ring
variable {R : Type} [CommRing R]

/-- **The total spin on the grid is zero, and so is every odd moment of it**: with F(a) = a the total,
     Σ F(f) = 0 for any F with F(−a) = −F(a), such as a cube. -/
theorem sum_comp_eq_zero_of_odd (double : ∀ r : R, r + r = 0 → r = 0) {α : Type} (xs : List α) (σ : α → α)
    (hσ : (xs.map σ).Perm xs) (f : α → R) (h : ∀ x, f (σ x) = -f x) (F : R → R) (hF : ∀ a, F (-a) = -F a) :
    sumL (xs.map fun x => F (f x)) = 0 := by
  -- the sign-reversing recipe of yield aggregate zero by undoing permutation, on dial 0
  rw [← Moves.LevelSets.aggregate_zero_eq_sumL]
  exact Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation 0 xs σ hσ (fun x => F (f x))
    (fun x _ => by show circK 0 (F (f x)) (F (f (σ x))) = 0; rw [circK_weight_zero, h, hF]; constructive_ring)
    (fun hr => double _ (by rwa [circK_weight_zero] at hr))

/-- **A sweeping flow (U, V) survives the flip of y exactly when V = 0**: one steady sweep on the Klein bottle, against two
    on a torus. -/
theorem uniform_flow_iff (double : ∀ r : R, r + r = 0 → r = 0) (U V : R) : (U, -V) = (U, V) ↔ V = 0 := by
  constructor
  · intro h
    have h2 : -V = V := congrArg Prod.snd h
    refine double V ?_
    calc V + V = V + -V := by rw [h2]
      _ = 0 := by constructive_ring
  · intro h; rw [h, show -(0 : R) = 0 by constructive_ring]

/-- **On the Klein bottle a steady flow's rule from streamfunction to spin is odd** on the values the streamfunction takes: if
    ω = F(ψ) and both flip sign under the glide, then F(−ψ) = −F(ψ). -/
theorem relation_odd {α : Type} (σ : α → α) (ψ ω : α → R) (F : R → R) (hψ : ∀ x, ψ (σ x) = -ψ x)
    (hω : ∀ x, ω (σ x) = -ω x) (hF : ∀ x, ω x = F (ψ x)) (x : α) : F (-ψ x) = -F (ψ x) := by
  rw [← hψ, ← hF, hω, hF]

/-! ## The glide in the box -/

/-- The glide with half period h: slide by h along x, flip y, keep z. -/
def glide (h : R) (p : V3 R) : V3 R := (p.1 + h, -p.2.1, p.2.2)

/-- What the glide does to an arrow: flip its y part. -/
def glideArrow (v : V3 R) : V3 R := (v.1, -v.2.1, v.2.2)

/-- **Gliding twice is one plain slide** by the whole period 2h, so the Klein box unfolds into the periodic box. -/
theorem glide_glide (h : R) (p : V3 R) : glide h (glide h p) = (p.1 + 2 * h, p.2.1, p.2.2) := by
  obtain ⟨x, y, z⟩ := p
  show (x + h + h, - -y, z) = _
  rw [show x + h + h = x + 2 * h by constructive_ring, show - -y = y by constructive_ring]

/-- The glide carries the step from p to q to the flipped step. -/
theorem sub3_glide (h : R) (p q : V3 R) : sub3 (glide h q) (glide h p) = glideArrow (sub3 q p) := by
  show (q.1 + h - (p.1 + h), -q.2.1 - -p.2.1, q.2.2 - p.2.2) = (q.1 - p.1, -(q.2.1 - p.2.1), q.2.2 - p.2.2)
  rw [show q.1 + h - (p.1 + h) = q.1 - p.1 by constructive_ring,
    show -q.2.1 - -p.2.1 = -(q.2.1 - p.2.1) by constructive_ring]

/-- **Through the twist a turning axis comes back reversed, apart from its y part.** The axis of a turn is the cross product of
    two arrows in its plane; flip both arrows and the axis (a, b, c) becomes (−a, b, −c).
    Plain words: a whirlpool's partner in the mirror spins the other way. Tubes along x and z flip; a tube along y keeps
    its sense.
    Formal: (Du) × (Dv) = (det D)·D(u × v) with D = diag(1, −1, 1), det D = −1, for all u and v. -/
theorem cross3_glideArrow (u v : V3 R) :
    cross3 (glideArrow u) (glideArrow v) = (-(cross3 u v).1, (cross3 u v).2.1, -(cross3 u v).2.2) := by
  unfold cross3 glideArrow; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> constructive_ring

/-- The fourth-power average of A·cos + B·sin, out of the averages ⟨cos⁴⟩ = ⟨sin⁴⟩ = 3e and ⟨cos²·sin²⟩ = 2e with e = 1/8:
    3e·(A² + B²)² + 6e·A²B². -/
theorem quartic_moment (e A B : R) : 3 * e * A ^ 4 + 6 * (2 * e) * (A ^ 2 * B ^ 2) + 3 * e * B ^ 4 =
    3 * e * (A ^ 2 + B ^ 2) ^ 2 + 6 * e * (A ^ 2 * B ^ 2) := by constructive_ring

end Ring

/-- **The round lone vortex is the extreme case**: at a fixed A² + B², the mixed part A²B² is at most a quarter of (A² + B²)²,
    and reaches it exactly when A² = B².
    Shape: (A² + B²)² is four A² × B² rectangles around a square of side A² − B²; the square vanishes when they are equal. -/
theorem lone_vortex {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableEq K] [DecidableLE K] (A B : K) : 4 * (A ^ 2 * B ^ 2) ≤ (A ^ 2 + B ^ 2) ^ 2 ∧
      (4 * (A ^ 2 * B ^ 2) = (A ^ 2 + B ^ 2) ^ 2 ↔ A ^ 2 = B ^ 2) := by
  have pic : (A ^ 2 + B ^ 2) ^ 2 = 4 * (A ^ 2 * B ^ 2) + (A ^ 2 - B ^ 2) * (A ^ 2 - B ^ 2) := by constructive_ring
  have sq := OrderedFieldFacts.mul_self_nonneg (A ^ 2 - B ^ 2)
  refine ⟨by rw [pic]; constructive_linarith, fun h => ?_, fun h => by rw [h]; constructive_ring⟩
  rw [pic] at h
  have z : (A ^ 2 - B ^ 2) * (A ^ 2 - B ^ 2) = 0 := by
    calc _ = 4 * (A ^ 2 * B ^ 2) + (A ^ 2 - B ^ 2) * (A ^ 2 - B ^ 2) - 4 * (A ^ 2 * B ^ 2) := by constructive_ring
      _ = 0 := by rw [← h]; constructive_ring
  have d := (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z).elim (fun x => x) (fun x => x)
  calc A ^ 2 = A ^ 2 - B ^ 2 + B ^ 2 := by constructive_ring
    _ = _ := by rw [d]; constructive_ring

end KleinFlow
