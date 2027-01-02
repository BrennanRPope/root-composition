import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

/-
  0.4.4.5 Gain and lose: one knob that builds and breaks number shapes
  ====================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_5__gain-lose/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Over any commutative ring R, or any ordered field where an
  order is needed (the fractions, core or choice-free), unless a theorem names `Rat` or `Int`.

  The conjecture (Dec 8, 2026): number systems emerge from shapes, and shapes emerge and degrade through one common process,
  perhaps something like radioactivity. If a mechanism has whatever numbers it needs and can lose a dimension or gain one,
  the number system is a derived property. The first decay test (lowering k) was dismissed too quickly and is looked at
  again here.

  The knob: a new unit u joins the values already there, with u² = p·u + q (or, at a doubling step, ℓ² = s). A
  dimension can be LOST exactly when some reading sends the new unit to an old value and still multiplies: a
  "decay channel". What this file shows:
    A. One new unit. The reading u ↦ r multiplies (and so keeps the operation) iff r is a root of u's own
       equation (`down_mul_iff`, `down_circ`). Over fractions: complex has no channel (`complex_no_channel`),
       the root-2 field has none (`root2_no_channel`), dual has exactly one (`dual_one_channel`), split has
       exactly two (`split_two_channels`).
    B. A doubling step with dial s, on the complex numbers: forgetting the new half multiplies iff s = 0
       (`forget_mul_iff`); any reading of the form a + bℓ ↦ a + b·r that multiplies forces r = 0 and s = 0
       (`reading_forces_zero`). At s = 0 the new half is a ghost: it squares to nothing and is an ideal
       (`ghost_ideal`). Sizes multiply at every s (`norm_mul`); the unit shell is bounded for s < 0
       (`shell_bounded`) and contains a whole line at s = 0 (`shell_line`).
    C. Two cells (axiom 7's joint). Two complex cells have exactly two readings onto one cell, j ↦ i and j ↦ −i
       (`sync_reading`, `antisync_reading`, `pair_readings`): read B's turn as A's turn, a sync. Two quaternion
       cells have none (`quaternion_pair_no_reading`).
    D. Picking a direction: the quaternions that commute with i are exactly the complex plane span(1, i)
       (`commutes_with_i_iff`).
    E. Averages: over independent mirror choices, the average of the operation is the operation on the averages,
       which are plain (`independent_circ`, `mirror_plain`); correlated choices keep the hidden part's trace
       (`correlated_circ`). Quaternions averaged over turns by 1, i, j, k give 4 × their plain part
       (`quat_average`), and a correlated pair keeps the dot product (`quat_correlated`).
    F. The tick (axiom 6, C121): a frame's tick λ has λ² = t·λ − 1 with t = 2 − w, w the pull. (λ − 1)² = (t − 2)·λ
       (`tick_ghost`), so the step direction is a ghost exactly at t = 2 (no pull). A whole-number reading of the
       tick exists iff t = 2 or t = −2 (`tick_channel_int`), also over fractions (`tick_channel_rat`).
    G. Lowering the strength along one direction only: multiplying the new part by e carries the knob (e·p, e²·q)
       to (p, q) (`scale_unit`) and the dial e²·s to s (`scale_half`); at e = 0 the direction is a ghost.

  Known vs new: ring maps ℚ[x]/(f) → ℚ are roots of f (standard); Cayley–Dickson with a parameter (Albert 1942);
  contraction of a structure as a parameter goes to 0 (İnönü and Wigner 1953); ℂ ⊗ ℂ ≅ ℂ × ℂ and ℍ ⊗ ℍ ≅ M₄(ℝ)
  (standard); averaging over a finite group onto its fixed part (Reynolds operator, standard). Ours: reading these
  as one knob for gaining and losing dimensions under the operation, the tick's channels at no pull and at the wall
  mode, and the sync reading of a complex pair (novelty unsure).
-/

namespace GainLose

open Lean.Grind

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Defs
variable {R : Type} [CommRing R]

/-- Product on x + y·u with u² = p·u + q, stored as (x, y): the numbers of dials p and −q (page 0.1.9). -/
def umul (p q : R) (a b : R × R) : R × R :=
  (CircleOp.QuadraticNumber.ofPair a * .ofPair b : CircleOp.QuadraticNumber p (-q)).toPair

/-- The product, part by part. -/
theorem umul_eq_mk (p q : R) (a b : R × R) :
    umul p q a b = (a.1 * b.1 + q * (a.2 * b.2), a.1 * b.2 + a.2 * b.1 + p * (a.2 * b.2)) := by
  rw [umul, CircleOp.QuadraticNumber.toPair_ofPair_mul_ofPair, Prod.mk.injEq]; constructor <;> constructive_ring

/-- Sum on x + y·u. -/
def uadd (a b : R × R) : R × R := (a.1 + b.1, a.2 + b.2)

/-- The operation on the new level: a ∘ₖ b = a + b + k·ab. -/
def ucirc (p q k : R) : R × R → R × R → R × R :=
  @CircleOp.composeWithCrossTerm _ ⟨uadd⟩ fun a b => (k * (umul p q a b).1, k * (umul p q a b).2)

/-- The operation in the named pieces of this page. -/
theorem ucirc_eq_uadd_uadd_mk (p q k : R) (a b : R × R) :
    ucirc p q k a b = uadd (uadd a b) (k * (umul p q a b).1, k * (umul p q a b).2) := rfl

/-- The reading down to the old values that sends u to r. -/
def down (r : R) (a : R × R) : R := a.1 + a.2 * r

/-- Complex numbers x + y·i as pairs. -/
def cmul (a b : R × R) : R × R := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cconj (a : R × R) : R × R := (a.1, -a.2)

/-- Doubling with dial s: (a, b)(c, d) = (ac + s·d̄b, da + bc̄), the new unit ℓ = (0, 1) squaring to s.
    At s = −1 this is Hamilton's quaternions in the repo's convention (ac − d̄b). -/
def dmul (s : R) (x y : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (((cmul x.1 y.1).1 + s * (cmul (cconj y.2) x.2).1, (cmul x.1 y.1).2 + s * (cmul (cconj y.2) x.2).2),
   ((cmul y.2 x.1).1 + (cmul x.2 (cconj y.1)).1, (cmul y.2 x.1).2 + (cmul x.2 (cconj y.1)).2))

/-- The new unit ℓ. -/
def ell : (R × R) × (R × R) := ((0, 0), (1, 0))

/-- The reading a + b·ℓ ↦ a + b·r (r complex). -/
def dread (r : R × R) (x : (R × R) × (R × R)) : R × R :=
  (x.1.1 + (cmul x.2 r).1, x.1.2 + (cmul x.2 r).2)

/-- The size |a|² − s·|b|². -/
def dnorm (s : R) (x : (R × R) × (R × R)) : R :=
  x.1.1 * x.1.1 + x.1.2 * x.1.2 - s * (x.2.1 * x.2.1 + x.2.2 * x.2.2)

/-- The operation on complex values. -/
def ccirc (k : R) : R × R → R × R → R × R :=
  @CircleOp.composeWithCrossTerm _ ⟨uadd⟩ fun a b => (k * (cmul a b).1, k * (cmul a b).2)

/-- The operation on complex values, part by part. -/
theorem ccirc_eq_mk (k : R) (a b : R × R) :
    ccirc k a b = (a.1 + b.1 + k * (cmul a b).1, a.2 + b.2 + k * (cmul a b).2) := rfl

/-- Two complex cells: a + b·i + c·j + d·ij with i, j commuting, i² = j² = −1. -/
def pmul (x y : R × R × R × R) : R × R × R × R :=
  let (a, b, c, d) := x
  let (e, f, g, h) := y
  (a * e - b * f - c * g + d * h,
   a * f + b * e - c * h - d * g,
   a * g + c * e - b * h - d * f,
   a * h + d * e + b * g + c * f)

/-- Read cell B's turn as cell A's (j ↦ i): a sync. -/
def syncRead (x : R × R × R × R) : R × R := let (a, b, c, d) := x; (a - d, b + c)
/-- Read cell B's turn as A's turn backwards (j ↦ −i). -/
def antiRead (x : R × R × R × R) : R × R := let (a, b, c, d) := x; (a + d, b - c)

/-- Hamilton's quaternions (a, b, c, d) = a + b·i + c·j + d·k. -/
def qmul (x y : R × R × R × R) : R × R × R × R :=
  let (a, b, c, d) := x
  let (e, f, g, h) := y
  (a * e - b * f - c * g - d * h,
   a * f + b * e + c * h - d * g,
   a * g - b * h + c * e + d * f,
   a * h + b * g - c * f + d * e)

def qi : R × R × R × R := (0, 1, 0, 0)
def qj : R × R × R × R := (0, 0, 1, 0)

end Defs

set_option hygiene false in
/-- Unfold this file's products, split pairs into parts, and let `constructive_ring` do each part (no choice). -/
macro "gparts" : tactic =>
  `(tactic| (simp only [GainLose.umul_eq_mk, GainLose.uadd, GainLose.ucirc_eq_uadd_uadd_mk, GainLose.down, GainLose.cmul,
      GainLose.cconj, GainLose.dmul, GainLose.ell, GainLose.dread, GainLose.dnorm, GainLose.ccirc_eq_mk,
      GainLose.pmul, GainLose.syncRead, GainLose.antiRead, GainLose.qmul, GainLose.qi, GainLose.qj,
      Prod.mk.injEq] at *
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))


section Ring
variable {R : Type} [CommRing R]

/-! ## A. One new unit u, u² = p·u + q -/

/-- Every reading that adds, scales by old values and keeps them is a `down`. -/
theorem reading_is_down (φ : R × R → R) (hφ : ∀ x y : R, φ (x, y) = x * φ (1, 0) + y * φ (0, 1))
    (h1 : φ (1, 0) = 1) (a : R × R) : φ a = down (φ (0, 1)) a := by
  have := hφ a.1 a.2
  simp only [down]; rw [this, h1]; constructive_ring

/-- A reading adds. -/
theorem down_add (r : R) (a b : R × R) : down r (uadd a b) = down r a + down r b := by
  simp only [down, uadd]; constructive_ring

/-- The reading u ↦ r multiplies exactly when r is a root of u's own equation. -/
theorem down_mul_iff (p q r : R) :
    (∀ a b : R × R, down r (umul p q a b) = down r a * down r b) ↔ r * r = p * r + q := by
  have same : p * r - -q = p * r + q := by constructive_ring
  rw [← same, ← CircleOp.QuadraticNumber.evaluation_keeps_products_exactly_when_number_squares_as_unit_does]
  exact ⟨fun keeps x y => keeps x.toPair y.toPair, fun keeps a b => keeps (.ofPair a) (.ofPair b)⟩

/-- Such a reading keeps the operation. -/
theorem down_circ (p q k r : R) (h : r * r = p * r + q) (a b : R × R) :
    down r (ucirc p q k a b) = down r a + down r b + k * (down r a * down r b) := by
  have hm := (down_mul_iff p q r).2 h a b
  simp only [down] at hm
  simp only [down, ucirc_eq_uadd_uadd_mk, uadd]
  calc a.1 + b.1 + k * (umul p q a b).1 + (a.2 + b.2 + k * (umul p q a b).2) * r
      = a.1 + a.2 * r + (b.1 + b.2 * r) + k * ((umul p q a b).1 + (umul p q a b).2 * r) := by constructive_ring
    _ = a.1 + a.2 * r + (b.1 + b.2 * r) + k * ((a.1 + a.2 * r) * (b.1 + b.2 * r)) := by rw [hm]

/-! ## B. A doubling step with dial s, on the complex numbers -/

/-- ℓ² = s. -/
theorem ell_sq (s : R) : dmul s ell ell = ((s, 0), (0, 0)) := by
  gparts

/-- Forgetting the new half multiplies exactly at s = 0. -/
theorem forget_mul_iff (s : R) :
    (∀ x y : (R × R) × (R × R), (dmul s x y).1 = cmul x.1 y.1) ↔ s = 0 := by
  constructor
  · intro h
    have e := h ell ell
    rw [ell_sq] at e
    simp only [ell, cmul, Prod.mk.injEq] at e
    rw [e.1]; constructive_ring
  · intro h x y
    subst h
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
    obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := y
    gparts

/-- At s = 0 the new half is a ghost: it squares to nothing, and anything times it stays in it. -/
theorem ghost_ideal (a b c d : R × R) :
    dmul 0 ((0, 0), b) ((0, 0), d) = ((0, 0), (0, 0)) ∧
    (dmul 0 (a, b) ((0, 0), d)).1 = (0, 0) ∧ (dmul 0 ((0, 0), b) (c, d)).1 = (0, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> gparts

/-- A reading that multiplies forces r = 0 and s = 0, when doubling a value never gives 0
    (true over fractions and whole numbers). So past the first step a dimension is lost only at s = 0. -/
theorem reading_forces_zero (s : R) (r : R × R) (h2 : ∀ z : R, z + z = 0 → z = 0)
    (h : ∀ x y : (R × R) × (R × R), dread r (dmul s x y) = cmul (dread r x) (dread r y)) :
    r = (0, 0) ∧ s = 0 := by
  obtain ⟨u, v⟩ := r
  have e2 := h ell ((0, 1), (0, 0))
  have e3 := h ell ell
  have kv : v = -v := by
    calc v = (dread (u, v) (dmul s ell ((0, 1), (0, 0)))).1 := by
          simp only [dread, dmul, ell, cmul, cconj]; constructive_ring
      _ = (cmul (dread (u, v) ell) (dread (u, v) ((0, 1), (0, 0)))).1 := congrArg Prod.fst e2
      _ = -v := by simp only [dread, ell, cmul]; constructive_ring
  have ku : u = -u := by
    calc u = (cmul (dread (u, v) ell) (dread (u, v) ((0, 1), (0, 0)))).2 := by
          simp only [dread, ell, cmul]; constructive_ring
      _ = (dread (u, v) (dmul s ell ((0, 1), (0, 0)))).2 := (congrArg Prod.snd e2).symm
      _ = -u := by simp only [dread, dmul, ell, cmul, cconj]; constructive_ring
  have hv : v = 0 := h2 v (by
    calc v + v = v + -v := by rw [← kv]
      _ = 0 := OrderedFieldFacts.add_neg_cancel v)
  have hu : u = 0 := h2 u (by
    calc u + u = u + -u := by rw [← ku]
      _ = 0 := OrderedFieldFacts.add_neg_cancel u)
  refine ⟨by rw [hu, hv], ?_⟩
  calc s = (dread (u, v) (dmul s ell ell)).1 := by simp only [dread, dmul, ell, cmul, cconj]; constructive_ring
    _ = (cmul (dread (u, v) ell) (dread (u, v) ell)).1 := congrArg Prod.fst e3
    _ = u * u - v * v := by simp only [dread, ell, cmul]; constructive_ring
    _ = 0 := by rw [hu, hv]; constructive_ring

/-- Sizes multiply at every dial s, so the unit shell is closed under the product (and the operation, through the
    lift) for every s. -/
theorem norm_mul (s : R) (x y : (R × R) × (R × R)) :
    dnorm s (dmul s x y) = dnorm s x * dnorm s y := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := y
  simp only [dnorm, dmul, cmul, cconj]
  constructive_ring

/-- At s = 0 the unit shell contains the whole line (1, t·ℓ): it is no longer a sphere. -/
theorem shell_line (t : R) : dnorm 0 ((1, 0), (t, 0)) = 1 := by
  simp only [dnorm]; constructive_ring

/-- The ghost half moves nothing a size can see: at s = 0 the size forgets b. -/
theorem shell_forgets (a b : R × R) : dnorm 0 (a, b) = dnorm 0 (a, (0, 0)) := by
  simp only [dnorm]; constructive_ring

/-! ## E. Averages over mirror choices (complex) -/

/-- A value plus its mirror is plain. -/
theorem mirror_plain (z : R × R) : (z.1 + (cconj z).1, z.2 + (cconj z).2) = (z.1 + z.1, 0) := by
  gparts

/-- Independent mirror choices: the sum of the operation over the four choices is 4 × the operation on the plain
    parts. The aggregate composes on the level below. -/
theorem independent_circ (k : R) (z w : R × R) :
    let S := fun (a b : R × R) => (a.1 + b.1, a.2 + b.2)
    S (S (ccirc k z w) (ccirc k z (cconj w))) (S (ccirc k (cconj z) w) (ccirc k (cconj z) (cconj w))) =
      (4 * (z.1 + w.1 + k * (z.1 * w.1)), 0) := by
  intro S; simp only [S]; gparts

/-- Correlated mirror choices (the same choice for both) keep a trace of the hidden part: −2k·y·y′. -/
theorem correlated_circ (k : R) (z w : R × R) :
    ((ccirc k z w).1 + (ccirc k (cconj z) (cconj w)).1, (ccirc k z w).2 + (ccirc k (cconj z) (cconj w)).2) =
      (2 * (z.1 + w.1 + k * (z.1 * w.1)) - 2 * k * (z.2 * w.2), 0) := by
  gparts

/-! ## G. Lowering the strength along the new direction only -/

/-- Writing the new unit as e·u (multiply the new part by e) carries the system with u² = (e·p)·u + e²·q into the
    one with u² = p·u + q, products to products. So for e ≠ 0 these are one system seen at another scale, and at
    e = 0 the new unit is the dual ghost (u² = 0): turning the strength down along one direction is the knob going
    to zero. -/
theorem scale_unit (e p q : R) (a b : R × R) :
    umul p q (a.1, e * a.2) (b.1, e * b.2)
      = ((umul (e * p) (e * e * q) a b).1, e * (umul (e * p) (e * e * q) a b).2) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [umul_eq_mk, Prod.mk.injEq]; constructor <;> constructive_ring

/-- The same at a doubling step: multiplying the new half by e carries the system with dial e²·s into the one with
    dial s. Lowering the strength along the new half alone is s going to 0, where the half becomes a ghost
    (`ghost_ideal`). -/
theorem scale_half (e s : R) (x y : (R × R) × (R × R)) :
    dmul s (x.1, (e * x.2.1, e * x.2.2)) (y.1, (e * y.2.1, e * y.2.2))
      = ((dmul (e * e * s) x y).1, (e * (dmul (e * e * s) x y).2.1, e * (dmul (e * e * s) x y).2.2)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := y
  simp only [dmul, cmul, cconj, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> constructive_ring

/-! ## C. Two cells (axiom 7's joint), and the quaternions' plain part -/

theorem sync_reading (x y : R × R × R × R) :
    syncRead (pmul x y) = cmul (syncRead x) (syncRead y) := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, h⟩ := y
  gparts

theorem antisync_reading (x y : R × R × R × R) :
    antiRead (pmul x y) = cmul (antiRead x) (antiRead y) := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, h⟩ := y
  gparts

/-- Both keep cell A's values and send a pure turn of B to the same (or opposite) turn of A. -/
theorem readings_keep_A (a b : R) :
    syncRead (a, b, 0, 0) = (a, b) ∧ antiRead (a, b, 0, 0) = (a, b) ∧
    syncRead (a, 0, b, 0) = (a, b) ∧ antiRead (a, 0, b, 0) = (a, -b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> gparts

/-- Quaternions averaged over turns by 1, i, j, k (g·q·ḡ) give 4 × their plain part. -/
theorem quat_average (q : R × R × R × R) :
    let cj := fun (x : R × R × R × R) => (x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
    let add := fun (x y : R × R × R × R) => (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
    add (add q (qmul (qmul qi q) (cj qi))) (add (qmul (qmul qj q) (cj qj)) (qmul (qmul (0, 0, 0, 1) q) (cj (0, 0, 0, 1))))
      = (4 * q.1, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := q
  gparts

/-- The plain part of a product keeps the dot product of the hidden parts: what a correlated pair carries. -/
theorem quat_correlated (q p : R × R × R × R) :
    (qmul q p).1 = q.1 * p.1 - (q.2.1 * p.2.1 + q.2.2.1 * p.2.2.1 + q.2.2.2 * p.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := q; obtain ⟨e, f, g, h⟩ := p
  gparts

end Ring

/-! ## On an ordered line (the fractions, say): the shell, counting decay channels, the quaternion pair -/

section OrderedField
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] OrderedFieldFacts.decEqOfDecLE

/-- For s < 0 the unit shell is bounded: every part of a unit-size value has square at most 1 (scaled by −s on the
    new half). A sphere. -/
theorem shell_bounded (s : α) (hs : s < 0) (x : (α × α) × (α × α)) (h : dnorm s x = 1) :
    x.1.1 * x.1.1 ≤ 1 ∧ x.1.2 * x.1.2 ≤ 1 ∧ (-s) * (x.2.1 * x.2.1) ≤ 1 ∧ (-s) * (x.2.2 * x.2.2) ≤ 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  simp only [dnorm] at h ⊢
  have e1 := OrderedFieldFacts.mul_self_nonneg a1
  have e2 := OrderedFieldFacts.mul_self_nonneg a2
  have ns : (0 : α) ≤ -s := by constructive_linarith
  have e3 : (0 : α) ≤ (-s) * (b1 * b1) := OrderedFieldFacts.mul_nonneg ns (OrderedFieldFacts.mul_self_nonneg b1)
  have e4 : (0 : α) ≤ (-s) * (b2 * b2) := OrderedFieldFacts.mul_nonneg ns (OrderedFieldFacts.mul_self_nonneg b2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_linarith


/-! ## A over fractions: counting decay channels -/

/-- Complex (u² = −1): no reading down to fractions. -/
theorem complex_no_channel (r : α) : ¬ (r * r = 0 * r + -1) := by
  have := OrderedFieldFacts.mul_self_nonneg r; constructive_linarith

/-- Dual (u² = 0): exactly one reading, u ↦ 0. -/
theorem dual_one_channel (r : α) : r * r = 0 * r + 0 ↔ r = 0 := by
  constructor
  · intro h
    have : r * r = 0 := by constructive_linarith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h <;> exact h
  · intro h; subst h; constructive_ring

/-- Split (u² = 1): exactly two readings, u ↦ 1 and u ↦ −1. -/
theorem split_two_channels (r : α) : r * r = 0 * r + 1 ↔ r = 1 ∨ r = -1 := by
  constructor
  · intro h
    have : (r - 1) * (r + 1) = 0 := by constructive_linarith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · left; constructive_linarith
    · right; constructive_linarith
  · intro h; rcases h with h | h <;> subst h <;> constructive_ring

/-- A reading that keeps cell A and sends j to r (complex) multiplies only if r = i or r = −i:
    j·j = −1 must read as r·r = −1. -/
theorem pair_readings (r : α × α) (h : cmul r r = (-1, 0)) : r = (0, 1) ∨ r = (0, -1) := by
  obtain ⟨u, v⟩ := r
  simp only [cmul] at h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only at h1 h2
  have huv : u * v = 0 := by constructive_linarith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero huv with hu | hv
  · subst hu
    have : (v - 1) * (v + 1) = 0 := by constructive_linarith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · left; congr 1; constructive_linarith
    · right; congr 1; constructive_linarith
  · subst hv; have := OrderedFieldFacts.mul_self_nonneg u; exfalso; constructive_linarith

/-! ## D. Picking a direction, and the quaternion pair -/

/-- The quaternions that commute with i are exactly span(1, i): picking a direction leaves a complex plane. -/
theorem commutes_with_i_iff (x : α × α × α × α) :
    qmul x qi = qmul qi x ↔ x.2.2.1 = 0 ∧ x.2.2.2 = 0 := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [qmul, qi]
  constructor
  · intro h
    have h3 := congrArg (fun t => t.2.2.1) h; have h4 := congrArg (fun t => t.2.2.2) h
    simp only at h3 h4
    exact ⟨by constructive_linarith, by constructive_linarith⟩
  · intro ⟨h3, h4⟩; subst h3; subst h4; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- Two quaternion cells: a reading that keeps cell A must send B's i to a value r that commutes with A's i and j
    (in the joint, B's units commute with A's) and squares to −1. No quaternion does that. -/
theorem quaternion_pair_no_reading :
    ¬ ∃ r : α × α × α × α, qmul r qi = qmul qi r ∧ qmul r qj = qmul qj r ∧ qmul r r = (-1, 0, 0, 0) := by
  intro ⟨r, hi, hj, hsq⟩
  obtain ⟨a, b, c, d⟩ := r
  simp only [qmul, qi, qj] at hi hj hsq
  have i3 := congrArg (fun t => t.2.2.1) hi; have i4 := congrArg (fun t => t.2.2.2) hi
  have j2 := congrArg (fun t => t.2.1) hj
  have s1 := congrArg (fun t => t.1) hsq
  simp only at i3 i4 j2 s1
  have hc : c = 0 := by constructive_linarith
  have hd : d = 0 := by constructive_linarith
  have j4 := congrArg (fun t => t.2.2.2) hj
  simp only at j4
  have hb : b = 0 := Std.le_antisymm (by constructive_linarith) (by constructive_linarith)
  subst hb; subst hc; subst hd
  have := OrderedFieldFacts.mul_self_nonneg a; constructive_linarith

end OrderedField

/-! ## The root-2 field over the fractions -/

/-- The root-2 field (u² = 2): no reading down to fractions. -/
theorem root2_no_channel (r : Moves.Fraction) : ¬ (r * r = 0 * r + 2) := fun h =>
  FractionCore.no_fraction_root2 r (by rw [h]; constructive_ring)

/-! ## F. The tick: λ² = t·λ − 1, t = 2 − w with w the pull -/

/-- (λ − 1)² = (t − 2)·λ: the step direction is a ghost exactly at t = 2, no pull. -/
theorem tick_ghost {R : Type} [CommRing R] (t : R) : umul t (-1) (-1, 1) (-1, 1) = (0, t - 2) := by
  simp only [umul_eq_mk, Prod.mk.injEq]; constructor <;> constructive_ring

/-- With no pull (t = 2) the tick's ghost squares to zero. -/
theorem tick_ghost_no_pull {R : Type} [CommRing R] : umul (2 : R) (-1) (-1, 1) (-1, 1) = (0, 0) := by
  rw [tick_ghost]; simp only [Prod.mk.injEq]; constructor <;> first | trivial | constructive_ring

/-- A whole-number reading of a whole-number tick exists iff t = 2 (no pull) or t = −2 (the wall mode). -/
theorem tick_channel_int (t : Int) : (∃ r : Int, r * r = t * r + -1) ↔ t = 2 ∨ t = -2 := by
  constructor
  · intro ⟨r, h⟩
    have hu : r * (t - r) = 1 := by
      calc r * (t - r) = t * r - r * r := by constructive_ring
        _ = t * r - (t * r + -1) := by rw [h]
        _ = 1 := by constructive_ring
    have ha : r.natAbs * (t - r).natAbs = 1 := by
      have := congrArg Int.natAbs hu; rw [Int.natAbs_mul] at this; simpa using this
    have hr : r.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right ha
    rcases Int.natAbs_eq_iff.1 hr with h1 | h1
    · left; subst h1; simp only [Int.natCast_one] at h
      exact Int.le_antisymm (by constructive_linarith) (by constructive_linarith)
    · right; subst h1; simp only [Int.natCast_one] at h
      exact Int.le_antisymm (by constructive_linarith) (by constructive_linarith)
  · intro h; rcases h with h | h
    · exact ⟨1, by subst h; constructive_ring⟩
    · exact ⟨-1, by subst h; constructive_ring⟩

/-- Over fractions too: a whole-number tick has a fraction reading iff t = 2 or t = −2. (Fractions are the repo's own
`Moves.Fraction`, pairs of whole numbers; lowest terms are taken by dividing by the gcd, no choice needed.) -/
theorem tick_channel_rat (t : Int) :
    (∃ r : Moves.Fraction, r * r = (t : Moves.Fraction) * r + -1) ↔ t = 2 ∨ t = -2 := by
  constructor
  · intro ⟨r, h⟩
    -- r = n / d; n² + d² = t·n·d; divide n and d by their gcd g, then d' ∣ n'² and gcd(d', n') = 1 give d' = 1.
    obtain ⟨⟨n, d, hd⟩, rfl⟩ := Moves.Fraction.exists_mk r
    have hnd := Moves.Fraction.mk_mul_den ⟨n, d, hd⟩
    simp only at hnd
    have keyF : ((n * n + d * d : Int) : Moves.Fraction) = ((t * n * d : Int) : Moves.Fraction) := by
      rw [OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul,
        OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul, ← hnd]
      calc _ = Moves.Fraction.mk ⟨n, d, hd⟩ * Moves.Fraction.mk ⟨n, d, hd⟩ * ((d : Moves.Fraction) * d)
            + (d : Moves.Fraction) * d := by constructive_ring
        _ = ((t : Moves.Fraction) * Moves.Fraction.mk ⟨n, d, hd⟩ + -1) * ((d : Moves.Fraction) * d)
            + (d : Moves.Fraction) * d := by rw [h]
        _ = _ := by constructive_ring
    have key : n * n + d * d = t * n * d := Moves.Fraction.intCast_inj keyF
    have hd0 : d ≠ 0 := Int.ne_of_gt hd
    have hg0 : n.gcd d ≠ 0 := WholeNumberFacts.Int.gcd_ne_zero_right hd0
    have hgpos : 0 < n.gcd d := Nat.pos_of_ne_zero hg0
    have hgI : (0 : Int) < (n.gcd d : Int) := Int.ofNat_lt.mpr hgpos
    generalize hg : ((n.gcd d : Nat) : Int) = g at hgI
    have en : g * (n / g) = n := by rw [← hg]; exact Int.mul_ediv_cancel' (WholeNumberFacts.Int.gcd_dvd_left n d)
    have ed : g * (d / g) = d := by rw [← hg]; exact Int.mul_ediv_cancel' (WholeNumberFacts.Int.gcd_dvd_right n d)
    have cop : (n / g).gcd (d / g) = 1 := by rw [← hg]; exact WholeNumberFacts.Int.gcd_ediv_gcd_ediv_gcd hgpos
    generalize n / g = n' at en cop
    generalize d / g = d' at ed cop
    -- the reduced pair satisfies the same equation
    have key' : n' * n' + d' * d' = t * n' * d' := by
      have e : g * g * (n' * n' + d' * d' - t * n' * d') = 0 := by
        have : g * g * (n' * n' + d' * d' - t * n' * d') = n * n + d * d - t * n * d := by
          rw [← en, ← ed]; constructive_ring
        rw [this, key]; constructive_ring
      have hgg : g * g ≠ 0 := Int.ne_of_gt (Int.mul_pos hgI hgI)
      have := (Int.mul_eq_zero.1 e).resolve_left hgg
      constructive_linarith
    -- d' divides n'², so d' divides n', so d' divides gcd(d', n') = 1
    have dvd1 : d' ∣ n' * n' := ⟨t * n' - d', by
      have : n' * n' = t * n' * d' - d' * d' := by constructive_linarith
      rw [this]; constructive_ring⟩
    have cop' : d'.gcd n' = 1 := by rw [WholeNumberFacts.Int.gcd_comm]; exact cop
    have dvd2 : d' ∣ n' := WholeNumberFacts.Int.dvd_of_dvd_mul_of_gcd_eq_one cop' (Int.dvd_refl d') dvd1
    have dvd3 : d' ∣ 1 := WholeNumberFacts.Int.gcd_eq_one_iff.mp cop' d' (Int.dvd_refl d') dvd2
    have hd' : 0 ≤ d' := by
      apply Decidable.byContradiction; intro hneg
      have : g * d' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hgI)
        (Int.le_of_lt (Int.lt_of_not_ge hneg))
      rw [ed] at this
      exact absurd (Int.lt_of_lt_of_le hd this) (Int.lt_irrefl 0)
    have d1 : d' = 1 := Int.eq_one_of_dvd_one hd' dvd3
    subst d1
    exact (tick_channel_int t).1 ⟨n', by constructive_linarith⟩
  · intro h; rcases h with h | h
    · exact ⟨1, by subst h; decide⟩
    · exact ⟨-1, by subst h; decide⟩

end GainLose
