import FusedAlgebra.Topics.Lean_0_4_4_5__GainLose
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.4.4.5.1 Pull by position: a number system whose new unit's square varies from grain to grain
  ===============================================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_5__gain-lose/0_4_4_5_1__pull-by-position/README.md.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  Brennan, Dec 8, 2026 (math channel, on a voice call): "Build an algebra where the pull varies by position."

  The build: each grain i carries its own copy of a + b·u with u² = pᵢ·u + qᵢ (0.4.4.5's knob, now a function of
  position); values multiply grain by grain. Pulled grains are complex (u² = −w, w > 0), unpulled grains dual (u² = 0).
    A. The whole. A reading of two grains that keeps products and 1 is a reading of one grain at one of its own
       channels (`grain_readings`): the channels of the whole are the union of the local ones. A complex grain beside
       a dual grain has exactly one reading, the dual grain's plain part (`complex_dual_reading`), and the values that
       square to nothing are exactly those that vanish on the complex grain and are pure u on the dual one
       (`ghost_where_unpulled`). Side by side holds, and each region keeps its own number system.
    B. The boundary. A map from one grain to its neighbour, a + b·u ↦ a + b·r, keeps products exactly when r obeys the
       first grain's square inside the second (`transport_mul`). Complex to dual: none (`no_complex_to_dual`). Dual to
       complex: only by dropping the ghost (`dual_to_complex_drops`). Between pulled grains of pulls w and w′: only
       when w/w′ is the square of a fraction (`transport_pulls`); pulls 1 and 2 can't pass a turn
       (`no_transport_1_2`). The boundary is a one-way valve, and between unequal pulls usually a wall.
    C. Coupled grains (axiom 6's tick, pull = a meeting with neighbours). A meeting pull sees only differences, so it
       keeps a frame's own zero (`meet4_zero`) and every cluster's common motion is a ghost it can't pull
       (`common_ghost`); an on-site pull keeps the own zero only if it is zero (`onsite_zero_iff`). On a connected
       ring of four grains the common motion is the only ghost (`connected_only_common`); with two cuts the ring
       falls into two clusters and each keeps its own ghost (`two_clusters`). So under axiom 2's own zero, a pulled
       region turns only in its relative motions, its common motion stays dual, and a single meeting across a boundary
       merges two regions' ghosts into one.

  Known vs new: products of algebras and their maps to a field (standard: a map from a product picks one factor);
  roots as ring maps (standard); maps ℚ(√−w) → ℚ(√−w′) exist iff w/w′ is a rational square (standard field theory);
  the zero modes of a graph Laplacian are one per connected component (standard spectral graph theory). Ours: reading
  these as a number system whose knob varies by position, the boundary as a valve, and the own-zero rule forcing the
  dual common motion (novelty unsure).
-/

namespace PullByPosition

open Lean.Grind
open GainLose

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## A. Two grains, each with its own knob -/

/-- Two grains side by side: values multiply grain by grain. -/
def gmul (p1 q1 p2 q2 : Rat) (x y : (Rat × Rat) × (Rat × Rat)) : (Rat × Rat) × (Rat × Rat) :=
  (umul p1 q1 x.1 y.1, umul p2 q2 x.2 y.2)

/-- A linear reading of the two grains onto the fractions. -/
def lread (c : Rat × Rat × Rat × Rat) (x : (Rat × Rat) × (Rat × Rat)) : Rat :=
  c.1 * x.1.1 + c.2.1 * x.1.2 + c.2.2.1 * x.2.1 + c.2.2.2 * x.2.2

def one2 : (Rat × Rat) × (Rat × Rat) := ((1, 0), (1, 0))

theorem sqz {a : Rat} (h : a * a = 0) : a = 0 := (Rat.mul_eq_zero.1 h).elim id id

theorem idem_rat (c : Rat) (h : c * c = c) : c = 0 ∨ c = 1 := by
  have : c * (c - 1) = 0 := by constructive_linarith
  rcases Rat.mul_eq_zero.1 this with h | h
  · left; exact h
  · right; constructive_linarith

/-- The readings of two grains that keep products and 1 are exactly the readings of one grain at one of its own
    channels: the channels of the whole are the union of the local ones. -/
theorem grain_readings (p1 q1 p2 q2 : Rat) (c : Rat × Rat × Rat × Rat) :
    ((∀ x y, lread c (gmul p1 q1 p2 q2 x y) = lread c x * lread c y) ∧ lread c one2 = 1) ↔
      ((c.1 = 1 ∧ c.2.1 * c.2.1 = p1 * c.2.1 + q1 ∧ c.2.2.1 = 0 ∧ c.2.2.2 = 0) ∨
       (c.1 = 0 ∧ c.2.1 = 0 ∧ c.2.2.1 = 1 ∧ c.2.2.2 * c.2.2.2 = p2 * c.2.2.2 + q2)) := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  simp only [lread, gmul, umul, one2]
  constructor
  · intro ⟨h, h1⟩
    have e1 := h ((1, 0), (0, 0)) ((1, 0), (0, 0))
    have e3 := h ((0, 0), (1, 0)) ((0, 0), (1, 0))
    have e13 := h ((1, 0), (0, 0)) ((0, 0), (1, 0))
    have u1 := h ((0, 1), (0, 0)) ((0, 1), (0, 0))
    have u13 := h ((0, 1), (0, 0)) ((0, 0), (1, 0))
    have u2 := h ((0, 0), (0, 1)) ((0, 0), (0, 1))
    have u21 := h ((0, 0), (0, 1)) ((1, 0), (0, 0))
    simp only at e1 e3 e13 u1 u13 u2 u21 h1
    have hc1 : c1 * c1 = c1 := by constructive_linarith
    rcases idem_rat c1 hc1 with h0 | h0
    · subst h0
      have hc3 : c3 = 1 := by constructive_linarith
      subst hc3
      have hc2 : c2 = 0 := by constructive_linarith
      right; exact ⟨rfl, hc2, rfl, by constructive_linarith⟩
    · subst h0
      have hc3 : c3 = 0 := by constructive_linarith
      subst hc3
      have hc4 : c4 = 0 := by constructive_linarith
      left; exact ⟨rfl, by constructive_linarith, rfl, hc4⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · subst h1; subst h3; subst h4
      refine ⟨fun x y => ?_, by constructive_ring⟩
      obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := x; obtain ⟨⟨d1, e1⟩, ⟨d2, e2⟩⟩ := y
      simp only; grind
    · subst h1; subst h2; subst h3
      refine ⟨fun x y => ?_, by constructive_ring⟩
      obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := x; obtain ⟨⟨d1, e1⟩, ⟨d2, e2⟩⟩ := y
      simp only; grind

/-- A complex grain beside a dual grain: the only reading is the dual grain's plain part. -/
theorem complex_dual_reading (c : Rat × Rat × Rat × Rat) :
    ((∀ x y, lread c (gmul 0 (-1) 0 0 x y) = lread c x * lread c y) ∧ lread c one2 = 1) ↔ c = (0, 0, 1, 0) := by
  rw [grain_readings]
  obtain ⟨c1, c2, c3, c4⟩ := c
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have := Moves.Missing.sq_nonneg c2; exfalso; constructive_linarith
    · have : c4 * c4 = 0 := by constructive_linarith
      exact ⟨h1, h2, h3, sqz this⟩
  · intro ⟨h1, h2, h3, h4⟩; right; subst h1; subst h2; subst h3; subst h4; grind

/-- Where the ghosts live: on a complex grain beside a dual grain, x·x = 0 exactly when x vanishes on the complex
    grain and is pure u on the dual one. -/
theorem ghost_where_unpulled (x : (Rat × Rat) × (Rat × Rat)) :
    gmul 0 (-1) 0 0 x x = ((0, 0), (0, 0)) ↔ x.1 = (0, 0) ∧ x.2.1 = 0 := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := x
  simp only [gmul, umul, Prod.mk.injEq]
  constructor
  · intro ⟨⟨h1, h2⟩, h3, h4⟩
    have ha2 : a2 = 0 := sqz (by constructive_linarith)
    have hab : a1 * b1 = 0 := by constructive_linarith
    rcases Rat.mul_eq_zero.1 hab with h | h
    · subst h; exact ⟨⟨rfl, sqz (by constructive_linarith)⟩, ha2⟩
    · subst h; exact ⟨⟨sqz (by constructive_linarith), rfl⟩, ha2⟩
  · intro ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; subst h3; grind

/-! ## B. The boundary: what can pass from one grain to its neighbour -/

/-- Send a + b·u to a + b·r in the neighbour grain (r a value there). -/
def tmap (r : Rat × Rat) (x : Rat × Rat) : Rat × Rat := (x.1 + x.2 * r.1, x.2 * r.2)

/-- The map keeps products exactly when r obeys the first grain's square inside the second. -/
theorem transport_mul (p q p' q' : Rat) (r : Rat × Rat) (h : umul p' q' r r = (q + p * r.1, p * r.2)) (x y : Rat × Rat) :
    tmap r (umul p q x y) = umul p' q' (tmap r x) (tmap r y) := by
  obtain ⟨r1, r2⟩ := r; obtain ⟨a, b⟩ := x; obtain ⟨d, e⟩ := y
  simp only [umul, tmap, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor <;> grind

/-- Complex to dual: no value of a dual grain squares to −1. -/
theorem no_complex_to_dual : ¬ ∃ r : Rat × Rat, umul 0 0 r r = (-1, 0) := by
  intro ⟨⟨r1, r2⟩, h⟩
  simp only [umul, Prod.mk.injEq] at h
  have := Moves.Missing.sq_nonneg r1; constructive_linarith

/-- Dual to complex: the ghost must go to a value of the complex grain squaring to 0, and only 0 does. -/
theorem dual_to_complex_drops (r : Rat × Rat) (h : umul 0 (-1) r r = (0, 0)) : r = (0, 0) := by
  obtain ⟨r1, r2⟩ := r
  simp only [umul, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have e1 := Moves.Missing.sq_nonneg r1
  have e2 := Moves.Missing.sq_nonneg r2
  have hab : r1 * r2 = 0 := by constructive_linarith
  rcases Rat.mul_eq_zero.1 hab with h | h
  · subst h; exact ⟨rfl, sqz (by constructive_linarith)⟩
  · subst h; exact ⟨sqz (by constructive_linarith), rfl⟩

/-- Between pulled grains (u² = −w on one side, −w′ on the other, w > 0): a turn passes exactly when w/w′ is the
    square of a fraction. -/
theorem transport_pulls (w w' : Rat) (hw : 0 < w) :
    (∃ r : Rat × Rat, umul 0 (-w') r r = (-w, 0)) ↔ ∃ y : Rat, w' * (y * y) = w := by
  constructor
  · intro ⟨⟨x, y⟩, h⟩
    simp only [umul, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hxy : x * y = 0 := by constructive_linarith
    rcases Rat.mul_eq_zero.1 hxy with hx | hy
    · subst hx; exact ⟨y, by constructive_linarith⟩
    · subst hy; have := Moves.Missing.sq_nonneg x; exfalso; constructive_linarith
  · intro ⟨y, hy⟩
    exact ⟨(0, y), by simp only [umul, Prod.mk.injEq]; constructor <;> grind⟩

/-- Pulls 1 and 2 can't pass a turn: it would need a fraction y with 2y² = 1. -/
theorem no_transport_1_2 : ¬ ∃ r : Rat × Rat, umul 0 (-2) r r = (-1, 0) := by
  intro h
  obtain ⟨y, hy⟩ := (transport_pulls 1 2 (by decide)).1 h
  exact FractionCore.no_rat_root2 (2 * y) (by constructive_linarith)

/-! ## C. Coupled grains: the tick's pull is a meeting with the neighbours -/

/-- Four grains in a ring; edge i joins grain i to grain i+1 with meeting strength nᵢ. The pull on each grain. -/
def meet4 (n x : Rat × Rat × Rat × Rat) : Rat × Rat × Rat × Rat :=
  let (n0, n1, n2, n3) := n
  let (x0, x1, x2, x3) := x
  (n0 * (x1 - x0) + n3 * (x3 - x0),
   n1 * (x2 - x1) + n0 * (x0 - x1),
   n2 * (x3 - x2) + n1 * (x1 - x2),
   n3 * (x0 - x3) + n2 * (x2 - x3))

def shift4 (c : Rat) (x : Rat × Rat × Rat × Rat) : Rat × Rat × Rat × Rat :=
  (c + x.1, c + x.2.1, c + x.2.2.1, c + x.2.2.2)

/-- A meeting pull keeps the frame's own zero, whatever the strengths, grain by grain. -/
theorem meet4_zero (n x : Rat × Rat × Rat × Rat) (c : Rat) : meet4 n (shift4 c x) = meet4 n x := by
  obtain ⟨n0, n1, n2, n3⟩ := n; obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [meet4, shift4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- So the common motion is a ghost every meeting pull leaves alone. -/
theorem common_ghost (n : Rat × Rat × Rat × Rat) (c : Rat) : meet4 n (c, c, c, c) = (0, 0, 0, 0) := by
  obtain ⟨n0, n1, n2, n3⟩ := n
  simp only [meet4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- An on-site pull −w·x keeps the own zero only if w = 0. -/
theorem onsite_zero_iff (w : Rat) : (∀ c x : Rat, -w * (c + x) = -w * x) ↔ w = 0 := by
  constructor
  · intro h; have := h 1 0; constructive_linarith
  · intro h c x; subst h; constructive_ring

/-- A connected ring (every meeting strength positive): the common motion is the only ghost. -/
theorem connected_only_common (n x : Rat × Rat × Rat × Rat)
    (h0 : 0 < n.1) (h1 : 0 < n.2.1) (h2 : 0 < n.2.2.1) (h3 : 0 < n.2.2.2)
    (hx : meet4 n x = (0, 0, 0, 0)) : ∃ c, x = (c, c, c, c) := by
  obtain ⟨n0, n1, n2, n3⟩ := n; obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [meet4, Prod.mk.injEq] at hx h0 h1 h2 h3
  obtain ⟨e0, e1, e2, e3⟩ := hx
  -- the energy: Σ xᵢ·pullᵢ = −Σ nᵢ (x_{i+1} − xᵢ)²
  have energy : n0 * ((x1 - x0) * (x1 - x0)) + n1 * ((x2 - x1) * (x2 - x1)) + n2 * ((x3 - x2) * (x3 - x2))
      + n3 * ((x0 - x3) * (x0 - x3)) = 0 := by grind
  have s0 : 0 ≤ n0 * ((x1 - x0) * (x1 - x0)) := Rat.mul_nonneg (by constructive_linarith) (Moves.Missing.sq_nonneg _)
  have s1 : 0 ≤ n1 * ((x2 - x1) * (x2 - x1)) := Rat.mul_nonneg (by constructive_linarith) (Moves.Missing.sq_nonneg _)
  have s2 : 0 ≤ n2 * ((x3 - x2) * (x3 - x2)) := Rat.mul_nonneg (by constructive_linarith) (Moves.Missing.sq_nonneg _)
  have s3 : 0 ≤ n3 * ((x0 - x3) * (x0 - x3)) := Rat.mul_nonneg (by constructive_linarith) (Moves.Missing.sq_nonneg _)
  have z0 : n0 * ((x1 - x0) * (x1 - x0)) = 0 := by constructive_linarith
  have z1 : n1 * ((x2 - x1) * (x2 - x1)) = 0 := by constructive_linarith
  have z2 : n2 * ((x3 - x2) * (x3 - x2)) = 0 := by constructive_linarith
  have d0 : x1 - x0 = 0 := sqz ((Rat.mul_eq_zero.1 z0).resolve_left (by constructive_linarith))
  have d1 : x2 - x1 = 0 := sqz ((Rat.mul_eq_zero.1 z1).resolve_left (by constructive_linarith))
  have d2 : x3 - x2 = 0 := sqz ((Rat.mul_eq_zero.1 z2).resolve_left (by constructive_linarith))
  exact ⟨x0, by simp only [Prod.mk.injEq]; grind⟩

/-- Two cuts (edges 1 and 3 have no meeting): the ring falls into clusters {0, 1} and {2, 3}, and each keeps its own
    ghost, its own common motion. -/
theorem two_clusters (a b : Rat) (n0 n2 : Rat) : meet4 (n0, 0, n2, 0) (a, a, b, b) = (0, 0, 0, 0) := by
  simp only [meet4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

end PullByPosition
