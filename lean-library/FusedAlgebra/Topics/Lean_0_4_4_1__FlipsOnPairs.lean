/-
  0.4.4.1 Flips on pairs of two-part fractions: the parts the four-part join is built from
  =======================================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md. Core Lean 4.37.0-rc1 only
  (no mathlib), no `sorry`, no real numbers, no choice.

  Two-part fractions `GQ` (re + im·i, i² = −1), the undo that turns the second part round, the mirror flip along a
  direction, the quarter turn, and pairs of them with three flips s1, s2, s3 and a turn mt. The join of page 0.4.4.1
  (`NumberJobs`, one home for the number systems) and the biquaternions of 0.4.4.2 (`Doubling`) are read off these maps.

  Proved: a flip done twice is nothing along every unit direction, in the plane (`flip_twice`) and on pairs
  (`space_flip_twice`); two flips make a turn (`two_flips_turn`), perpendicular flips and the quarter turn anticommute
  (`flips_anticommute`, `quarter_flip`), and the quarter turn done twice is −1 (`quarter_twice`).

  Pure algebra on fractions. Until Dec 25, 2026 these maps were stated inside the physics page 4.4.20.1
  (`LeaningHelix.Zigzag`), which reads the flips as speeds and the turn as mass; that page now takes them from here.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FlipsOnPairs

/-! ## Two-part fractions -/

/-- A two-part fraction re + im·i with i² = −1 (a Gaussian rational). -/
@[ext] structure GQ where
  re : Moves.Fraction
  im : Moves.Fraction
  deriving DecidableEq

instance : Add GQ := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub GQ := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul GQ := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Zero GQ := ⟨⟨0, 0⟩⟩
instance : One GQ := ⟨⟨1, 0⟩⟩

@[simp] theorem add_re (x y : GQ) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GQ) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : GQ) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GQ) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : GQ) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GQ) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem zero_re : (0 : GQ).re = 0 := rfl
@[simp] theorem zero_im : (0 : GQ).im = 0 := rfl
@[simp] theorem one_re : (1 : GQ).re = 1 := rfl
@[simp] theorem one_im : (1 : GQ).im = 0 := rfl

/-! ## The undo, the flip along a direction, and the quarter turn -/

/-- The undo of a turn: on the circle it is the inverse (`undo_is_inverse`); here it is applied to any value. -/
def undo (z : GQ) : GQ := ⟨z.re, -z.im⟩

/-- Undo, then turn by the unit w: the mirror flip along direction w. -/
def flip (w z : GQ) : GQ := w * undo z

/-- The quarter turn, multiplying by i. -/
def quarter (z : GQ) : GQ := ⟨0, 1⟩ * z

/-- On the circle the undo is the inverse turn: w · undo w = 1. -/
theorem undo_is_inverse (w : GQ) (h : w.re * w.re + w.im * w.im = 1) : w * undo w = 1 := by
  simp only [undo]; ext <;> simp <;> constructive_arith

/-- Along every direction w of the circle, the flip done twice is nothing. -/
theorem flip_twice (w z : GQ) (h : w.re * w.re + w.im * w.im = 1) : flip w (flip w z) = z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- Two flips along directions w and u sum to twice their alignment: flips along perpendicular directions
anticommute. -/
theorem flips_anticommute (w u z : GQ) :
    flip w (flip u z) + flip u (flip w z) = ⟨2 * (w.re * u.re + w.im * u.im), 0⟩ * z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- Two flips compose to a turn: flip along x then along y is the quarter turn back, z ↦ −i·z. -/
theorem two_flips_turn (z : GQ) : flip 1 (flip ⟨0, 1⟩ z) = ⟨0, -1⟩ * z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- The quarter turn anticommutes with every flip. -/
theorem quarter_flip (w z : GQ) : flip w (quarter z) + quarter (flip w z) = 0 := by
  simp only [flip, undo, quarter]; ext <;> simp <;> constructive_arith

/-- The quarter turn done twice is −1. -/
theorem quarter_twice (z : GQ) : quarter (quarter z) = ⟨-1, 0⟩ * z := by
  simp only [quarter]; ext <;> simp <;> constructive_arith

/-! ## Pairs of them -/

/-- Two copies of the plane joined: a pair of values. -/
@[ext] structure Pair where
  p : GQ
  q : GQ
  deriving DecidableEq

instance : Add Pair := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
@[simp] theorem pair_add_p (x y : Pair) : (x + y).p = x.p + y.p := rfl
@[simp] theorem pair_add_q (x y : Pair) : (x + y).q = x.q + y.q := rfl

/-- Scale a pair by a rational. -/
def psc (r : Moves.Fraction) (x : Pair) : Pair := ⟨⟨r, 0⟩ * x.p, ⟨r, 0⟩ * x.q⟩

/-- Three flips and a turn of pairs, each a plane flip or turn inside the copies joined with a plane flip or turn
across them: s1 = undo in both; s2 = flip along i, with the second copy negated; s3 = flip along i and swap the copies;
mt = flip along i and turn the copies a quarter. -/
def s1 (x : Pair) : Pair := ⟨undo x.p, undo x.q⟩
def s2 (x : Pair) : Pair := ⟨flip ⟨0, 1⟩ x.p, flip ⟨0, -1⟩ x.q⟩
def s3 (x : Pair) : Pair := ⟨flip ⟨0, 1⟩ x.q, flip ⟨0, 1⟩ x.p⟩
def mt (x : Pair) : Pair := ⟨flip ⟨0, -1⟩ x.q, flip ⟨0, 1⟩ x.p⟩

/-- The flip along a direction (a, b, c): the same mix of the three flips. -/
def sp (a b c : Moves.Fraction) (x : Pair) : Pair := psc a (s1 x) + psc b (s2 x) + psc c (s3 x)

/-- Along every direction of the sphere a² + b² + c² = 1 the flip done twice is nothing. -/
theorem space_flip_twice (a b c : Moves.Fraction) (h : a * a + b * b + c * c = 1) (x : Pair) : sp a b c (sp a b c x) = x := by
  simp only [sp, psc, s1, s2, s3, flip, undo]; ext <;> simp <;> constructive_arith

@[simp] theorem psc_p (r : Moves.Fraction) (x : Pair) : (psc r x).p = ⟨r, 0⟩ * x.p := rfl
@[simp] theorem psc_q (r : Moves.Fraction) (x : Pair) : (psc r x).q = ⟨r, 0⟩ * x.q := rfl
theorem psc_psc (r s : Moves.Fraction) (x : Pair) : psc r (psc s x) = psc (r * s) x := by
  ext <;> simp <;> constructive_arith
theorem psc_add (r : Moves.Fraction) (x y : Pair) : psc r (x + y) = psc r x + psc r y := by
  ext <;> simp <;> constructive_arith
theorem psc_one (x : Pair) : psc 1 x = x := by
  ext <;> simp <;> constructive_arith
theorem psc_neg_neg (x : Pair) : psc (-1) (psc (-1) x) = x := by
  ext <;> simp <;> constructive_arith

end FlipsOnPairs
