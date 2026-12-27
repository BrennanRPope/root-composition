/-
  Quantum noise through the circle-operation cube (called mult-add cube before 1.0)
  =======================================

  Part of Fused Hyperoperation Algebra. Companion page: index.html.
  Numbers: checks.py. Pictures: figures.py.

  STATUS: core Lean 4 only (no mathlib), no `sorry`. Uses core `Moves.Fraction` and the
  `constructive_arith` tactic for ring arithmetic and `decide` for exact rational checks.
  Run it with `lean Lean_3_5_1__QuantumNoise.lean`. Checked with Lean 4.37.0-rc1.

  The circle operation with a weight k:  a ◯[k] b = a + b + k·a·b.
  k = 1 is the circle operation itself. The noise channels of a qubit use
    k = −1    amplitude damping (T1 decay), "any fault counts"
    k = −2    bit-flip and phase-flip, "only an odd number of faults counts"
    k = −4/3  depolarizing noise on one qubit

  What Lean does NOT check here: that these formulas describe the quantum
  channels (that is the density-matrix simulation in checks.py), anything
  with real numbers, limits or continuity, and the threshold as a number
  (Lean only checks that the threshold lies between two given rationals).

  LIBRARY NOTE: the circle operation with dial k, its power and its laws come from FusedAlgebra.Lean_0_1__Base; this module is now wrapped in namespace QuantumNoise.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace QuantumNoise

open CircleOp

/-! ## 1. Every weight is the same circle operation, scaled
  (commutative, associative, identity 0, scaling, the lift and the wall are in Base:
  circK_comm, circK_assoc, circK_zero, circK_scale, slope_of_circK_equal_product_of_slopes, circK_wall) -/

/-! ## 2. The three channel rules -/

-- `amplitude_damping`: same statement as `InfoFused.survival`, kept there (one proof per fact, Dec 17, 2026).
-- `bit_flip`: same statement as `InfoFused.bsc_polarization`, kept there (one proof per fact, Dec 17, 2026).
theorem depolarizing (p q : Moves.Fraction) : 1 - 4/3 * circK (-4/3) p q = (1 - 4/3 * p) * (1 - 4/3 * q) :=
  one_sub_mul_circK_neg (4/3) p q
/-- The first rule tried, p + q − pq, is the k = −1 rule. It is right for amplitude
    damping. For bit-flips it is off by exactly p·q. -/
theorem call_rule_gap (p q : Moves.Fraction) : circK (-1) p q - circK (-2) p q = p * q := by unfold circK; constructive_arith

/-! ## 3. Stacking n channels climbs the cube -/

/-- n stacked bit-flips: the chance of an odd number of flips P satisfies 1 − 2P = (1 − 2p)ⁿ. -/
theorem stacked_bit_flips (p : Moves.Fraction) (n : Nat) : 1 - 2 * wpow (-2) p n = (1 - 2 * p) ^ n := by
  have := slope_of_circK_power_equal_power_of_slope (-2) p n
  rw [show (1 - 2 * p) = 1 + (-2) * p by constructive_ring, ← this]; constructive_ring

/-! ## 4. Pauli channels: the tetrahedron in the cube -/

/-- A Pauli channel: chances of doing nothing, X, Y or Z. -/
structure Pauli where
  i : Moves.Fraction
  x : Moves.Fraction
  y : Moves.Fraction
  z : Moves.Fraction

/-- Its point in the cube [−1,1]³ (how much of each Bloch direction survives). -/
def Pauli.lx (p : Pauli) : Moves.Fraction := p.i + p.x - p.y - p.z
def Pauli.ly (p : Pauli) : Moves.Fraction := p.i - p.x + p.y - p.z
def Pauli.lz (p : Pauli) : Moves.Fraction := p.i - p.x - p.y + p.z

/-- Doing one channel then another: X·Y = Z (up to phase) and so on. -/
def Pauli.comp (p q : Pauli) : Pauli :=
  { i := p.i*q.i + p.x*q.x + p.y*q.y + p.z*q.z
    x := p.i*q.x + p.x*q.i + p.y*q.z + p.z*q.y
    y := p.i*q.y + p.y*q.i + p.x*q.z + p.z*q.x
    z := p.i*q.z + p.z*q.i + p.x*q.y + p.y*q.x }

theorem first_coordinate_of_composition_equal_product_of_first_coordinates (p q : Pauli) : (p.comp q).lx = p.lx * q.lx := by
  simp only [Pauli.comp, Pauli.lx]; constructive_arith
theorem second_coordinate_of_composition_equal_product_of_second_coordinates (p q : Pauli) : (p.comp q).ly = p.ly * q.ly := by
  simp only [Pauli.comp, Pauli.ly]; constructive_arith
theorem third_coordinate_of_composition_equal_product_of_third_coordinates (p q : Pauli) : (p.comp q).lz = p.lz * q.lz := by
  simp only [Pauli.comp, Pauli.lz]; constructive_arith
theorem comp_total (p q : Pauli) :
    (p.comp q).i + (p.comp q).x + (p.comp q).y + (p.comp q).z = (p.i+p.x+p.y+p.z) * (q.i+q.x+q.y+q.z) := by
  simp only [Pauli.comp]; constructive_arith

/-- The four faces of the tetrahedron are the four chances (times 4).
    So "inside the tetrahedron" is exactly "all chances are nonnegative". -/
theorem faces (p : Pauli) (h : p.i + p.x + p.y + p.z = 1) :
    1 + p.lx + p.ly + p.lz = 4 * p.i ∧ 1 + p.lx - p.ly - p.lz = 4 * p.x ∧
    1 - p.lx + p.ly - p.lz = 4 * p.y ∧ 1 - p.lx - p.ly + p.lz = 4 * p.z := by
  simp only [Pauli.lx, Pauli.ly, Pauli.lz]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_arith

/-! ## 5. Codes: the 3-qubit repetition code -/

/-- Majority vote of 3 fails when 2 or 3 copies flip (the top two layers of the 3-cube). -/
def maj3 (p : Moves.Fraction) : Moves.Fraction := 3 * p^2 * (1 - p) + p^3
/-- The vote in the polarization coordinate λ = 1 − 2p. -/
def f (l : Moves.Fraction) : Moves.Fraction := (3 * l - l^3) / 2

theorem maj3_polar (p : Moves.Fraction) : 1 - 2 * maj3 p = f (1 - 2 * p) := by unfold maj3 f; constructive_arith
/-- Phase-flips go straight through the bit-flip code: an odd number of them is a
    logical phase-flip, so the polarization is cubed. -/
theorem odd3_polar (q : Moves.Fraction) : 1 - 2 * (3 * q * (1 - q)^2 + q^3) = (1 - 2 * q)^3 := by constructive_arith

/-- The vote only has fixed points at −1, 0 and 1 (the clean corner, the wall, the mirror). -/
theorem f_fixed (l : Moves.Fraction) : f l - l = l * (1 - l) * (1 + l) / 2 := by unfold f; constructive_arith

/-- Between the wall and the clean corner the vote always helps. -/
theorem f_helps (l : Moves.Fraction) (h0 : 0 < l) (h1 : l < 1) : l < f l := by
  have a : 0 < 1 - l := by constructive_arith
  have b : 0 < 1 + l := by constructive_arith
  have c : 0 < l * (1 - l) := OrderedFieldFacts.mul_pos h0 a
  have d : 0 < l * (1 - l) * (1 + l) := OrderedFieldFacts.mul_pos c b
  have e := f_fixed l
  constructive_arith

/-! ## 6. The Shor code's thresholds, bracketed exactly
  Two levels of the concatenated Shor code send the bit-flip polarization x to
  f(f(x)⁹) and the phase-flip polarization z to f(f(z³))³. A point that moves up
  is inside the safe box; one that moves down is outside. -/

def gx (x : Moves.Fraction) : Moves.Fraction := f (f x ^ 9)
def gz (z : Moves.Fraction) : Moves.Fraction := f (f (z ^ 3)) ^ 3

theorem gx_below : gx (806/1000) < 806/1000 := by decide +kernel
theorem gx_above : gx (807/1000) > 807/1000 := by decide +kernel
theorem gz_below : gz (850/1000) < 850/1000 := by decide +kernel
theorem gz_above : gz (851/1000) > 851/1000 := by decide +kernel
-- In flip chances: bit-flips cross between 9.65% and 9.70%, phase-flips between 7.45% and 7.50%.

/-! ## 7. MacWilliams: switching to the dual code is flipping the cube's signs -/

theorem macwilliams_rep3 (x y : Moves.Fraction) : ((x + y)^3 + (x - y)^3) / 2 = x^3 + 3 * x * y^2 := by constructive_arith

/-- The chance a 3-repetition code misses an error (all three flip), computed two ways:
    on the code's own cube, and from the dual code's layers in the polarization 1 − 2p. -/
theorem undetected_two_ways (p : Moves.Fraction) :
    ((1 - p)^3 + p^3) - (1 - p)^3 = (2/8) * (1 + 3 * (1 - 2*p)^2) - (1 - p)^3 := by constructive_arith

/-! ## 8. The echo: composing with the circle inverse -/

theorem circ_inverse (a : Moves.Fraction) (h : 1 + a ≠ 0) : circ a (-a / (1 + a)) = 0 :=
  circ_circInv a h

end QuantumNoise

