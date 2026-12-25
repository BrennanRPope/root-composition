/-
DRAFT (Nov 26, 2026). Does the theory predict an unknown force? The algebra behind
topics/5__fields/5_1_2__force-reach/5_1_2_2__new-force/README.md, compiled in the shared library on Nov 26 as CausalComposition.Topics.Lean_5_1_2_2__NewForce.

The session that wrote this stated it against Mathlib over ℝ (topics/5__fields/5_1_2__force-reach/5_1_2_2__new-force/lean/NewForce.lean,
fourteen statements; twenty from Nov 27; thirty-five with parts J and K). Here all but one are proved in core Lean over any field of characteristic 0 or, for the two
flavour bounds and γ from the scalar strength, any ordered field. Statements and hypotheses are as written, except that parts J and K state π as any c (see that section).
-/
import FusedAlgebra.Lean_0_1__Base

open Lean.Grind

namespace CircleOp.NewForce

section Field
variable {K : Type} [Field K] [IsCharP K 0]

theorem tower_sum (q : K) (hq : q ≠ 1) :
    1 + 2 * q / (1 - q) = (1 + q) / (1 - q) := by
  have h : (1 - q) ≠ 0 := by intro h; apply hq; constructive_arith
  constructive_arith

theorem tower_leading_yukawa (q : K) (hq : q ≠ 1) :
    (1 + q) / (1 - q) - 1 - 2 * q = 2 * q ^ 2 / (1 - q) := by
  have h : (1 - q) ≠ 0 := by intro h; apply hq; constructive_arith
  constructive_arith

theorem dual_exponent_mond : (3 / 2 : K) / (3 / 2 - 1) = 3 := by constructive_arith
theorem holder_pair : (1 : K) / (3 / 2) + 1 / 3 = 1 := by constructive_arith
theorem vector_over_tensor : (2 : K) / (1 / 2) = 4 := by constructive_arith
theorem scalar_over_tensor : (3 / 2 : K) / (1 / 2) = 3 := by constructive_arith
theorem like_charges_cancel : (1 / 2 : K) + 3 / 2 - 2 = 0 := by constructive_arith
theorem opposite_charges_add : (1 / 2 : K) + 3 / 2 + 2 = 4 := by constructive_arith
theorem klein_strength (α : K) (hα : α ≠ 0) : 4 / (4 / α) = α := by constructive_arith
theorem one_circle_third : (1 : K) / (1 + 2) = 1 / 3 := by constructive_arith
theorem one_circle_gamma : (1 : K) / (1 + 1) - 1 = -1 / 2 := by constructive_arith
end Field

section Ordered
variable {K : Type} [LE K] [LT K] [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem su3_flavour_bound :
    (0 : K) < 11 * 3 / 3 - 2 * 16 / 3 ∧ 11 * 3 / 3 - 2 * 17 / 3 < (0 : K) := by
  constructor <;> constructive_arith

theorem su2_flavour_bound :
    (0 : K) < 11 * 2 / 3 - 2 * 10 / 3 ∧ 11 * 2 / 3 - 2 * 11 / 3 = (0 : K) := by
  constructor <;> constructive_arith

theorem gamma_from_strength (n : K) (hn : 0 ≤ n) :
    (1 - n / (n + 2)) / (1 + n / (n + 2)) = 1 / (n + 1) := by
  have h2 : n + 2 ≠ 0 := by constructive_arith
  have h1 : n + 1 ≠ 0 := by constructive_arith
  have h3 : 2 * n + 2 ≠ 0 := by constructive_arith
  constructive_arith
end Ordered

section Hold
variable {K : Type} [Field K] [IsCharP K 0]

/-! ### Part H: holding the circle (vacuum energy plus a 5D vacuum energy); added Nov 27 with sections 7 and 8 -/

/-- With V = a/R + C R*²/R⁶ and a = −6C/R*³, R* is a turning point: V′(R*) = 0. -/
theorem hold_turning_point (C R : K) (hR : R ≠ 0) :
    -(-6 * C / R ^ 3) / R ^ 2 - 6 * C * R ^ 2 / R ^ 7 = 0 := by
  constructive_arith

/-- Its curvature there: V″(R*) = 30C/R*⁶ (a minimum when C > 0). -/
theorem hold_curvature (C R : K) (hR : R ≠ 0) :
    2 * (-6 * C / R ^ 3) / R ^ 3 + 42 * C * R ^ 2 / R ^ 8 = 30 * C / R ^ 6 := by
  constructive_arith

/-- The vacuum energy left over: V(R*) = −5C/R*⁴. -/
theorem hold_leftover (C R : K) (hR : R ≠ 0) :
    (-6 * C / R ^ 3) / R + C * R ^ 2 / R ^ 6 = -5 * C / R ^ 4 := by
  constructive_arith

/-- Radion mass: (2/3)·30 = 20, so m² = 20C/(M̄²R⁴). -/
theorem hold_mass_factor : (2 / 3 : K) * 30 = 20 := by constructive_arith

/-! ### Part S: strength from shape and material -/

/-- Sphere: ⟨|K|²⟩ = 2R²/3, so the shape factor 4R²/⟨|K|²⟩ is 6 (a circle gives 4). -/
theorem sphere_shape_factor : (4 : K) / (2 / 3) = 6 := by constructive_arith

omit [IsCharP K 0] in
/-- Strong force with 5 flavours: b₀ = 11·3/3 − 2·5/3 = 23/3. -/
theorem strong_b0_five : (11 * 3 / 3 : K) - 2 * 5 / 3 = 23 / 3 := by constructive_arith
end Hold

/-! ### Part I: the new force up close (added Nov 27 from the topic file's Part I; same
statements over any field of characteristic 0, proved by constructive_arith in place of norm_num) -/
section PartI
variable {K : Type} [Field K] [IsCharP K 0]

/-- Each rung between static masses: 5D weight 2/3 over 4D weight 1/2 is 4/3. -/
theorem every_rung_four_thirds : (2 / 3 : K) / (1 / 2) = 4 / 3 := by constructive_arith

/-- The zero rung's 4/3 is gravity (1) plus the new force (1/3). -/
theorem zero_rung_split : (1 : K) + 1 / 3 = 4 / 3 := by constructive_arith

omit [IsCharP K 0] in
/-- Copies sit on the extreme-black-hole line: charge²/(G mass²) = 1 + a² = 1 + 3 = 4. -/
theorem copies_extreme : (1 : K) + 3 = 4 := by constructive_arith

/-- Near a static mass the circle swells: h₅₅/h₀₀ = (1/3)/(2/3) = 1/2. -/
theorem circle_swell_ratio : (1 / 3 : K) / (2 / 3) = 1 / 2 := by constructive_arith

omit [IsCharP K 0] in
/-- Electric strength dips twice as much: −2 · (2/3) = −4/3. -/
theorem alpha_dip : (-2 : K) * (2 / 3) = -4 / 3 := by constructive_arith

/-- The circle's potential tail e^{−√(2/3) σ} has slope parameter (1/2)(2/3) = 1/3. -/
theorem inflaton_tail_eps : (1 / 2 : K) * (2 / 3) = 1 / 3 := by constructive_arith
end PartI

/-! ### Parts J and K: the inverse, passing for gravity, and the other unknown forces (added Nov 27
from the topic file; over any field of characteristic 0, proved by constructive_arith in place of norm_num and
field_simp; where the topic file has Real.pi, the statement here holds for any nonzero c, π included.
`square_torus_no_mixing` (cos(π/2) = 0) needs the real cosine, so it stays in the topic file only,
built by CI's report-only Mathlib step) -/
section PartJK
variable {K : Type} [Field K] [IsCharP K 0]

omit [IsCharP K 0] in
/-- Beyond the size-carrier's range two like copies feel gravity (+1) and the vector (−4): a push of 3. -/
theorem like_copies_far_repel : (1 : K) + 0 - 4 = -3 := by constructive_arith

/-- Matter (size charge² 1/3) and a copy (size charge² 3): the cross weight is (1/3)·3 = 1. -/
theorem matter_copy_size : (1 / 3 : K) * 3 = 1 := by constructive_arith

/-- At the cap R₂ = R₁³/(4c²) the first circle equals the 6D fundamental length: 4c²R₁R₂ = R₁⁴
    (c = π in the write-up). -/
theorem second_circle_cap (c R₁ : K) (hc : c ≠ 0) :
    4 * c ^ 2 * R₁ * (R₁ ^ 3 / (4 * c ^ 2)) = R₁ ^ 4 := by constructive_arith

/-- The cap as a ratio of the two circles: (R₁³/(4c²))/R₁ = R₁²/(4c²) (c = π in the write-up). -/
theorem cap_ratio (c R₁ : K) (hR : R₁ ≠ 0) :
    (R₁ ^ 3 / (4 * c ^ 2)) / R₁ = R₁ ^ 2 / (4 * c ^ 2) := by constructive_arith

/-- A 1/3 force on matter but not light: light bends by (1 + γ)/2 = 3/4 of the expected amount. -/
theorem light_bends_three_quarters :
    (1 / 2 : K) * (1 + (1 - 1 / 3) / (1 + 1 / 3)) = 3 / 4 := by constructive_arith

omit [IsCharP K 0] in
/-- SU(3) with 16 flavours: b₀ = 11 − 32/3 = 1/3, still asymptotically free. -/
theorem bz_b0_sixteen : (11 * 3 / 3 : K) - 2 * 16 / 3 = 1 / 3 := by constructive_arith

/-- SU(3) with 16 flavours: b₁ = 102 − 38·16/3 = −302/3 < 0, so a fixed point exists. -/
theorem bz_b1_sixteen : (102 : K) - 38 * 16 / 3 = -302 / 3 := by constructive_arith

/-- The frozen strength: α* = −4c b₀/b₁ = 4c/302 at 16 flavours (c = π in the write-up). -/
theorem bz_alpha_sixteen (c : K) : -4 * c * (1 / 3) / (-302 / 3 : K) = 4 * c / 302 := by constructive_arith
end PartJK

/-! ### Parts H, N, O, P and R: one hold for every shape

Each of the write-up's holds is a pull and a push that are both powers of 1/R: U = −A·xᵐ + B·xⁿ with x = 1/R and m < n. Read on
a log ruler, where a step is a change of scale, the slope of a power is the power times its exponent, so all of the
write-up's rest points, curvatures and leftovers are one statement (`two_power_hold`). The holds it covers:

| hold | A, m | push, n | leftover, curvature |
|---|---|---|---|
| the circle (part H) | 6C/R*³ at m = 1 | 6 | −5, 30 (times C) |
| the sphere with vacuum energy (part N) | 2, 4 | 9 | −10/9, 40 |
| the wound sphere (parts O, P) | 2/a, 4 | 6 | |
| the 10-sphere with vacuum energy, with flux (part R) | 90, 12 | 24, 30 | |
-/

section TwoPowers
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- **A pull and a push with different powers hold any shape at one size, stably.** For U = −A·xᵐ + B·xⁿ, divide by xᵐ and
    write y = x^(n−m). On a log ruler the slope is −m·A + n·B·y and the curvature −m²·A + n²·B·y. At rest (slope 0):
    n·(leftover) = −(n − m)·A, curvature = m·(n − m)·A, and the curvature is above 0, a minimum.
    Plain words: the steeper push wins up close, the gentler pull wins far away, and in between is one resting size.
    Shape: the push's line crosses the pull's from below, once. -/
theorem two_power_hold {m n A B y : K} (hm : 0 < m) (hmn : m < n) (hA : 0 < A) (rest : -(m * A) + n * (B * y) = 0) :
    n * (-A + B * y) = -((n - m) * A) ∧ -(m * m * A) + n * n * (B * y) = m * (n - m) * A ∧
      0 < -(m * m * A) + n * n * (B * y) := by
  have r : n * (B * y) = m * A := by
    calc n * (B * y) = -(m * A) + n * (B * y) + m * A := by constructive_ring
      _ = m * A := by rw [rest]; constructive_ring
  have c : -(m * m * A) + n * n * (B * y) = m * (n - m) * A := by
    calc _ = -(m * m * A) + n * (n * (B * y)) := by constructive_ring
      _ = _ := by rw [r]; constructive_ring
  refine ⟨?_, c, ?_⟩
  · calc n * (-A + B * y) = n * (B * y) - n * A := by constructive_ring
      _ = _ := by rw [r]; constructive_ring
  · rw [c]
    exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hm (by constructive_linarith)) hA

/-- The sphere's hold −2/ρ⁴ + K/ρ⁹ (part N): it rests where 9·K/ρ⁵ = 8, with leftover −10/9 and curvature 40. -/
example [DecidableLE K] (y : K) (rest : -(4 * 2) + 9 * (1 * y) = 0) :
    9 * (-2 + 1 * y) = -10 ∧ -(4 * 4 * 2) + 9 * 9 * (1 * y) = 40 := by
  obtain ⟨a, b, _⟩ := two_power_hold (m := 4) (n := 9) (A := 2) (B := 1) (y := y) (by constructive_linarith)
    (by constructive_linarith) (by constructive_linarith) rest
  constructor <;> constructive_linarith

end TwoPowers

/-! ### Parts O to R: the wound sphere's arrows and its weak angle -/

section Wound
variable {R : Type} [CommRing R]

/-- **The weak angle of the wound sphere depends only on the size u = 8ρ²/W.** The sphere's lifted arrows average
    2ρ²/3 + W/12 and the electric arrow W/4 more, so with ρ² = u·W/8 the two averages are (u + 1) and (u + 4) times W/12:
    sin²θ = (u + 1)/(u + 4). Stated times 24, with e = W/24 and ρ² = 3u·e; the winding W cancels.
    Shape: two sticks laid end to end with a common part, compared by length. -/
theorem weak_angle_of_size (u e : R) :
    24 * e * (u + 1) = 8 * (3 * u * e) + 24 * e ∧ 24 * e * (u + 4) = 8 * (3 * u * e) + 24 * e + 3 * (24 * e) := by
  constructor <;> constructive_ring

/-- **At the winding's own rest the angle is 7/19 for every winding.** The hold −2/(aρ⁴) + W/(8aρ⁶) rests where 64ρ² = 6W, that
    is u = 3/4, and there (u + 1)·19 = (u + 4)·7. The round 3-sphere is u = 2, with (u + 1)·2 = u + 4 (sin² = 1/2); 3/8 is
    u = 4/5. -/
theorem weak_angle_at_rest (u : R) (hu : 4 * u = 3) : 4 * ((u + 1) * 19) = 4 * ((u + 4) * 7) := by
  calc 4 * ((u + 1) * 19) = 4 * ((u + 4) * 7) + 12 * (4 * u) - 36 := by constructive_ring
    _ = _ := by rw [hu]; constructive_ring

end Wound

/-- **A square is 0 or 1 more than a multiple of 4, so two squares never add to 3 more than one.** The write-up's case N = 3 (part P)
    is the first: two square circles can't reach it, three equal circles or a hexagonal pair can. -/
theorem two_squares_ne_three_mod_four (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have sq : ∀ a : Nat, a * a % 4 = 0 ∨ a * a % 4 = 1 := by
    intro a
    rw [Nat.mul_mod]
    have : ∀ r, r < 4 → r * r % 4 = 0 ∨ r * r % 4 = 1 := by decide
    exact this _ (Nat.mod_lt _ (by decide))
  rw [Nat.add_mod]
  rcases sq a with h | h <;> rcases sq b with h' | h' <;> rw [h, h'] <;> decide

end CircleOp.NewForce
