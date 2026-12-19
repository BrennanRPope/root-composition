import FusedAlgebra.Topics.Lean_0_4_4_4__Monopole
import FusedAlgebra.Topics.Lean_7_2_6__Dynamics
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.4.4.4.1 Dirac's steps: does grouping force a magnetic charge into whole turns?
  ===============================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_4__monopole/0_4_4_4_1__dirac-steps/README.md
  and checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Over any commutative ring R (so over
  fractions), except the whole-number examples.

  Brennan, Dec 8, 2026 (math channel): "Chase the Dirac idea", after the monopole test (0.4.4.4) left open
  whether grouping is what forces Dirac's fixed charge steps.

  The picture. Three moves a, b, c from a point span a tetrahedron with corners 0, 1 = 0 + a, 2 = 1 + b and
  3 = 2 + c. A record carried round a triangle (i, j, k) comes back turned by a value, the face turn f_ijk.
  Chaining the moves as (a b) c reads the faces 012 and 023; as a (b c) it reads 123 and 013 (Jackiw 1985).
  The two groupings agree exactly when the turn round the whole closed surface is 1.

  What this file shows:
    A. Grouping and frames. `groups_iff_closed_one`: the two groupings agree iff the closed-surface turn is 1.
       `bianchi`: when every face turn is built from turns on the links between corner frames (a record moved
       from frame i to frame j is turned by u_ij, and back by its inverse), the two groupings always agree.
       `links_from_groups`: conversely, face turns that group always come from such link turns.
       `groups_iff_links` puts the two together. `face_ignores_own_zero`: moving any corner's own zero of turn
       (axiom 2) changes the link turns but no face turn.
    B. Whole turns. If a flux of n grains turns a record by w^n, the closed-surface turn of a charge q is w^q.
       `whole_turns_allowed`: when w has order N, every multiple of N groups. `only_whole_turns`: nothing else
       does. `half_turn_steps`: an example in whole numbers, w = −1, steps of 2. `point_charge`: a point charge
       groups on every tetrahedron, inside or outside, iff its own turn is 1. `no_wrap_no_charge`: a gap that
       adds instead of turning (no wrap) groups only at charge 0.
    C. Uniform charge. `uniform_needs_zero`: a gap of the form volume × Q (the octonion and 3-part tables of
       0.4.4.4) groups on every triple only if Q = 0. `uniform_on_grains`: on grains, a uniform charge of ρ
       grains per cell groups on every cell count iff w^ρ = 1, a whole turn per cell.
    D. What a unit alone does. `oc_unit_but_charged`: the octonions have a unit (meeting the unit changes
       nothing) and still carry the charge, so a two-value rule like J(a, e) = a can't by itself forbid it.

  Known vs new: the magnetic 3-cocycle and its quantization are Jackiw (1985), with Grossman (1985) and Wu and
  Zee (1985); Dirac's steps are Dirac (1931); fibre bundles without strings are Wu and Yang (1975); link turns
  and face turns are Wilson's lattice gauge theory (1974); integer lattice monopoles are DeGrand and Toussaint
  (1980); A's equivalence is the discrete Poincaré lemma on one tetrahedron. Ours: reading link turns as
  axiom 2's frame-to-frame turns, each a multiplication by a value (axiom 6), and the bound in D.
-/

namespace DiracSteps

open Lean.Grind Doubling Monopole

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-! ## A. Grouping and frames -/

/-- The two groupings agree: (a b) c reads faces 012 and 023, a (b c) reads faces 123 and 013. -/
def Groups (f012 f023 f123 f013 : R) : Prop := f012 * f023 = f123 * f013

/-- The turn round the whole closed surface: 012 and 023 forwards, 123 and 013 backwards (g = inverse). -/
def closedTurn (f012 f023 g123 g013 : R) : R := f012 * f023 * g123 * g013

/-- The two groupings agree exactly when the closed-surface turn is 1. -/
theorem groups_iff_closed_one (f012 f023 f123 f013 g123 g013 : R)
    (h1 : f123 * g123 = 1) (h2 : f013 * g013 = 1) :
    Groups f012 f023 f123 f013 ↔ closedTurn f012 f023 g123 g013 = 1 := by
  unfold Groups closedTurn
  constructor
  · intro e
    calc f012 * f023 * g123 * g013 = (f012 * f023) * g123 * g013 := rfl
      _ = (f123 * f013) * g123 * g013 := by rw [e]
      _ = (f123 * g123) * (f013 * g013) := by constructive_ring
      _ = 1 := by rw [h1, h2]; constructive_ring
  · intro e
    calc f012 * f023 = f012 * f023 * (f123 * g123) * (f013 * g013) := by rw [h1, h2]; constructive_ring
      _ = (f012 * f023 * g123 * g013) * (f123 * f013) := by constructive_ring
      _ = f123 * f013 := by rw [e]; constructive_ring

/-- Face turns built from link turns between corner frames always group (the Bianchi identity on one
    tetrahedron). u_ij moves a record from frame i to frame j; v_ij is its undoing. -/
theorem bianchi (u01 u12 u23 u02 u13 v02 v13 v03 : R) (h02 : u02 * v02 = 1) (h13 : u13 * v13 = 1) :
    Groups (u01 * u12 * v02) (u02 * u23 * v03) (u12 * u23 * v13) (u01 * u13 * v03) := by
  unfold Groups
  calc u01 * u12 * v02 * (u02 * u23 * v03) = u01 * u12 * u23 * v03 * (u02 * v02) := by constructive_ring
    _ = u01 * u12 * u23 * v03 * (u13 * v13) := by rw [h02, h13]
    _ = u12 * u23 * v13 * (u01 * u13 * v03) := by constructive_ring

/-- Conversely, face turns that group come from link turns: fix the links out of corner 0 to 1 and read the
    rest off three faces; the fourth face then matches because the faces group. -/
theorem links_from_groups (f012 f023 f123 f013 g013 : R) (h : f013 * g013 = 1)
    (hg : Groups f012 f023 f123 f013) :
    ∃ u01 u12 u23 u02 u13 u03 v02 v13 v03 : R,
      u02 * v02 = 1 ∧ u13 * v13 = 1 ∧ u03 * v03 = 1 ∧
      f012 = u01 * u12 * v02 ∧ f023 = u02 * u23 * v03 ∧ f123 = u12 * u23 * v13 ∧ f013 = u01 * u13 * v03 := by
  refine ⟨1, f012, f023, 1, f013, 1, 1, g013, 1, ?_, h, ?_, ?_, ?_, ?_, ?_⟩
  · constructive_ring
  · constructive_ring
  · constructive_ring
  · constructive_ring
  · unfold Groups at hg
    calc f123 = f123 * (f013 * g013) := by rw [h]; constructive_ring
      _ = (f012 * f023) * g013 := by rw [hg]; constructive_ring
      _ = f012 * f023 * g013 := rfl
  · constructive_ring

/-- Grouping holds exactly when the face turns come from link turns between frames. -/
theorem groups_iff_links (f012 f023 f123 f013 g013 : R) (h : f013 * g013 = 1) :
    Groups f012 f023 f123 f013 ↔
    ∃ u01 u12 u23 u02 u13 u03 v02 v13 v03 : R,
      u02 * v02 = 1 ∧ u13 * v13 = 1 ∧ u03 * v03 = 1 ∧
      f012 = u01 * u12 * v02 ∧ f023 = u02 * u23 * v03 ∧ f123 = u12 * u23 * v13 ∧ f013 = u01 * u13 * v03 := by
  constructor
  · exact links_from_groups f012 f023 f123 f013 g013 h
  · rintro ⟨u01, u12, u23, u02, u13, u03, v02, v13, v03, h02, h13, _, e1, e2, e3, e4⟩
    rw [e1, e2, e3, e4]
    exact bianchi u01 u12 u23 u02 u13 v02 v13 v03 h02 h13

/-- A face turn can't see any corner's own zero of turn: re-zeroing corner i by z_i (undone by w_i) turns
    each link u_ij into z_i u_ij w_j, and the face turn round 0 → 1 → 2 → 0 is unchanged. -/
theorem face_ignores_own_zero (u01 u12 v02 z0 z1 z2 w0 w1 w2 : R)
    (h0 : z0 * w0 = 1) (h1 : z1 * w1 = 1) (h2 : z2 * w2 = 1) :
    (z0 * u01 * w1) * (z1 * u12 * w2) * (z2 * v02 * w0) = u01 * u12 * v02 := by
  calc (z0 * u01 * w1) * (z1 * u12 * w2) * (z2 * v02 * w0)
      = u01 * u12 * v02 * ((z0 * w0) * (z1 * w1) * (z2 * w2)) := by constructive_ring
    _ = u01 * u12 * v02 := by rw [h0, h1, h2]; constructive_ring

/-! ## B. Whole turns -/

theorem pow_add' (w : R) (m n : Nat) : w ^ (m + n) = w ^ m * w ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Semiring.pow_zero]; constructive_ring
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, ih]; constructive_ring

theorem one_pow' (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => exact Semiring.pow_zero 1
  | succ n ih => rw [Semiring.pow_succ, ih]; constructive_ring

-- `pow_mul'`: same statement as `Dynamics.pow_mul_R`, kept there (one proof per fact, Dec 17, 2026).

/-- When the charge's turn w has order N (w^N = 1), every whole number of turns groups. -/
theorem whole_turns_allowed (w : R) (N m : Nat) (hN : w ^ N = 1) : w ^ (N * m) = 1 := by
  rw [Dynamics.pow_mul_R, hN, one_pow']

/-- And nothing else does: if no smaller positive power of w is 1, a charge q groups only when N divides q. -/
theorem only_whole_turns (w : R) (N q : Nat) (hN0 : 0 < N) (hN : w ^ N = 1)
    (hmin : ∀ r, 0 < r → r < N → w ^ r ≠ 1) (hq : w ^ q = 1) : N ∣ q := by
  have hsplit : w ^ q = w ^ (q % N) := by
    have e : q = N * (q / N) + q % N := (Nat.div_add_mod q N).symm
    rw [e, pow_add', whole_turns_allowed w N (q / N) hN, Nat.mul_add_mod_self_left]
    rw [Nat.mod_mod, OrderedFieldFacts.one_mul]
  have hr : w ^ (q % N) = 1 := by rw [← hsplit]; exact hq
  refine Nat.dvd_of_mod_eq_zero ?_
  rcases Nat.eq_zero_or_pos (q % N) with h0 | hpos
  · exact h0
  · exact absurd hr (hmin (q % N) hpos (Nat.mod_lt q hN0))

/-- Whole-number example: a flux grain that turns a record by a half turn (w = −1) allows charges only in
    steps of two grains, one full turn. -/
theorem half_turn_steps (q : Nat) : (-1 : Int) ^ q = 1 ↔ 2 ∣ q := by
  constructor
  · intro hq
    exact only_whole_turns (-1 : Int) 2 q (by decide) (by decide)
      (by intro r h0 h2; have : r = 1 := by constructive_linarith
          subst this; decide) hq
  · rintro ⟨m, rfl⟩; exact whole_turns_allowed (-1 : Int) 2 m (by decide)

/-- A point charge: a tetrahedron that holds it has closed-surface turn w^g, one that doesn't has turn 1.
    Grouping on every tetrahedron, inside or out, holds iff the charge's own turn is 1. -/
theorem point_charge (w : R) (g : Nat) :
    (∀ inside : Bool, w ^ (if inside then g else 0) = 1) ↔ w ^ g = 1 := by
  constructor
  · intro h; simpa using h true
  · intro h inside; cases inside
    · simp only [Bool.false_eq_true, ite_false]; exact Semiring.pow_zero w
    · simpa using h

/-- A gap that adds instead of turning (no wrap, like the real tables of 0.4.4.4): e · q = 0 with a nonzero
    coupling forces the charge to 0. -/
theorem no_wrap_no_charge (e q : Int) (he : e ≠ 0) (h : e * q = 0) : q = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 he
  · exact h1

/-! ## C. Uniform charge -/

/-- A gap of the form volume × Q (the octonion and 3-part tables of 0.4.4.4) groups on every triple only if
    Q = 0: take the three unit steps, whose volume is 1. -/
theorem uniform_needs_zero (Q : R)
    (h : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : R, det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * Q = 0) : Q = 0 := by
  have h1 := h 1 0 0 0 1 0 0 0 1
  have hv : det3 (1 : R) 0 0 0 1 0 0 0 1 = 1 := by unfold det3; constructive_ring
  rw [hv, OrderedFieldFacts.one_mul] at h1
  exact h1

/-- On grains: a uniform charge of ρ grains per cell groups on every whole number of cells iff it groups on
    one cell, w^ρ = 1: a whole turn in every cell. -/
theorem uniform_on_grains (w : R) (ρ : Nat) : (∀ V : Nat, w ^ (ρ * V) = 1) ↔ w ^ ρ = 1 := by
  constructor
  · intro h; simpa using h 1
  · intro h V; rw [Dynamics.pow_mul_R, h, one_pow']

/-! ## D. What a unit alone does -/

/-- The octonions have a unit, which meeting changes nothing on either side, and still fail to group on
    span(e1, e2, e4) by the charge 2 e7. A rule that only says what meeting the unit does can't forbid it. -/
theorem oc_unit_but_charged :
    (∀ x : O8 Int, (oc Int).mul (oc Int).one x = x ∧ (oc Int).mul x (oc Int).one = x) ∧
    ocA (ocv (1 : Int) 0 0) (ocv 0 1 0) (ocv 0 0 1) = e7 2 ∧ e7 (2 : Int) ≠ e7 0 := by
  have hu := unital_dbl _ (unital_dbl _ (unital_dbl _ (unital_base Int)))
  refine ⟨fun x => ⟨hu.one_mul x, hu.mul_one x⟩, ?_, by decide⟩
  have := oc_volume_rule (R := Int) 1 0 0 0 1 0 0 0 1
  rw [this]; decide

end DiracSteps
