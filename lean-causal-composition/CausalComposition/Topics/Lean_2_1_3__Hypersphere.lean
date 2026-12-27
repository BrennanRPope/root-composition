/-
  Laws from the hypersphere: the exact algebra behind the hypersphere page and its orbits section
  ===============================================================================================

  DRAFT. Part of Root Composition Theory, built on Fused Hyperoperation Algebra (this library).
  Names: the circle operation a ∘ₖ b = a + b + k·ab is `CircleOp.circ` in code (`MultAdd.multAdd` before 1.0), written
  a ◯ b here, the Lean glyph the 1.0 rename plan recommends (names-review/RENAME-PLAN.md); it was called mult-add
  before 1.0.
  Companion checks: ../checks.py (57 checks), ../orbits/checks_orbits.py (23), ../orbits/six (11),
  ../orbits/twov (8) and ../orbits/dcopy (11).
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.
  First compiled in the shared library on Nov 26; recompiled Nov 27 after the Affine Composition Theory clean-up (the theory's name then).
  Every proof is `constructive_arith`, `decide` or a short induction; the facts that evaluate Moves.Fraction definitions or Moves.Fraction numerals
  (sections 7 to 9) use `unfold …; constructive_arith` or `constructive_arith`, because `decide` can't evaluate Moves.Fraction arithmetic in core Lean.

  What is here, and what is known vs ours:
    1. Quaternions (known: Hamilton 1843; Euler's four-square identity 1748).
       A pure-imaginary unit squares to −1 (every tangent direction at 1 on S³ is an "i"),
       ij = k = −ji, and the norm multiplies, which is what lets u = r·ω split.
    2. Fock's stereographic map (known: Fock 1935) puts each momentum on the unit 3-sphere.
    3. Kepler orbits as tilted great circles (known): with p0² = −2E, (h·p0)² + e² = 1.
    4. Level n holds n² orbital states (known): 1 + 3 + … + (2n − 1) = n².
    5. Electric orbits (ours as an exact equality; implied in qualitative form by Biedenharn 1983,
       not stated as numbers in anything we read): the circular orbit with the same L moves at speed k/L, so the disc
       of speed-radius k/L is that orbit's velocity, and Sommerfeld's advance per lap equals
       its Thomas turn per lap.
    6. Hydrogen (exact rewrite of Dirac, ours as a rewrite): the quantum defect δ = κx/(1+x),
       with x the disc area per lap over 2π, gives (κ − δ)² = κ² − α², Dirac's defect.
    7. Gravity (known PPN formulas, our reading): in units of hodograph area / c² the perihelion
       advance is 2(2 + 2γ − β) and the geodetic turn is 1 + 2γ. GR: 6 and 3, so the orbit turns
       twice its gyroscope. Nordström: −1 and −1, equal, like the electric case.
       First order only; ../orbits/checks_orbits.py P5b shows GR's 6 drifts in strong fields.
    8. Gravity's 6, split exactly (ours as a split; the frequencies are textbook; ../orbits/six/checks_six.py):
       for a near-circular Schwarzschild orbit, (radial ÷ angular frequency)² = 1 − 6M/r =
       (1 − 2M/r)(1 − 4v²), v the local orbital speed, beside the gyroscope's 1 − 3M/r = (1 − 2M/r)(1 − v²).
       Same space factor; the orbit's velocity factor runs at 2v. The fractions combine by the circle operation ∘₁.
       The general rule T = (N − 4v²)/B for any static metric is checked symbolically in sympy, not here.
       The 4v² is v² (special relativity) + 3v² (gravity pulls on energy): ../orbits/twov/checks_twov.py.
    9. Gravity's 6 through the double copy (ours, on known parts; ../orbits/dcopy/checks_dcopy.py): the Kerr–Schild
       probe shell has (k·p)² = E² + 2E·p + p²; the pieces add 0, 4 and 2, so 6 = 2 + 2² and 1 + 3 = 2².
       (There k is the light-like Kerr–Schild direction, not the trace dial.)
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace Hypersphere
open CircleOp

-- a ◯ b = a + b + a·b is the library's own notation for `circ` (FusedAlgebra.Lean_0_1__Base), opened with CircleOp.

/-! ## 1. Quaternions over the integers -/

structure Q where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def mul (p q : Q) : Q :=
  { a := p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d
    b := p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c
    c := p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b
    d := p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a }

def norm (p : Q) : Int := p.a * p.a + p.b * p.b + p.c * p.c + p.d * p.d

def qi : Q := ⟨0, 1, 0, 0⟩
def qj : Q := ⟨0, 0, 1, 0⟩
def qk : Q := ⟨0, 0, 0, 1⟩
def neg (p : Q) : Q := ⟨-p.a, -p.b, -p.c, -p.d⟩

theorem i_mul_j : mul qi qj = qk := by decide
theorem j_mul_i : mul qj qi = neg qk := by decide
theorem i_sq : mul qi qi = ⟨-1, 0, 0, 0⟩ := by decide

/-- **Every tangent direction at 1 squares to minus its length squared**: on the unit
    3-sphere each unit tangent at 1 is an "i" (a whole 2-sphere of them). -/
theorem tangent_sq (x y z : Int) :
    mul ⟨0, x, y, z⟩ ⟨0, x, y, z⟩ = ⟨-(x * x + y * y + z * z), 0, 0, 0⟩ := by
  simp only [mul, Q.mk.injEq]; constructive_arith

/-- **The norm multiplies** (Euler's four-square identity): what makes the polar split
    u = r·ω work on S³. -/
theorem norm_of_product_equal_product_of_norms (p q : Q) : norm (mul p q) = norm p * norm q := by
  simp only [norm, mul]; constructive_ring

/-! ## 2. Fock's map: a momentum p with |p|² = s lands on the unit 3-sphere -/

/-- The point (2 p0 p, s − p0²)/(s + p0²) has length 1: |2 p0 p|² + (s − p0²)² = (s + p0²)². -/
theorem fock_on_sphere (s p0 : Moves.Fraction) :
    4 * p0 * p0 * s + (s - p0 * p0) * (s - p0 * p0) = (s + p0 * p0) * (s + p0 * p0) := by
  constructive_ring

/-! ## 3. Kepler orbits are great circles, tilted by the eccentricity -/

/-- With k = m = 1, e² = 1 + 2 E h². Set p0² = −2E (the Fock sphere's radius squared): then
    (h p0)² + e² = 1, so (h p0, e) is the cosine and sine of the great circle's tilt. -/
theorem kepler_tilt (E h2 e2 : Moves.Fraction) (h : e2 = 1 + 2 * E * h2) :
    h2 * (-2 * E) + e2 = 1 := by
  constructive_linarith

/-! ## 4. Level n holds n² orbital states -/

/-- Number of orbital states up to level n: ℓ = 0 … n − 1, each with 2ℓ + 1. -/
def deg : Nat → Nat
  | 0 => 0
  | n + 1 => deg n + (2 * n + 1)

/-- `deg` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem deg_eq_aggregate (n : Nat) : deg n = (CircleOp.chain 0 ((List.range n).map (fun i => 2 * i + 1))).aggregate :=
  Moves.running_sum_eq_aggregate deg _ rfl (fun _ => rfl) n

theorem deg_eq (n : Nat) : deg n = n * n := by
  have t := Moves.running_sum_telescopes 1 deg (fun n => 2 * n + 1) (fun n => n * n) rfl (fun _ => rfl)
    (fun n => by constructive_ring) n
  simpa only [Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using t

/-! ## 5. Electric orbits: the disc radius is the circular orbit's speed -/

/-- Circular orbit under k/r² (k = m = c = 1): γ v² r = 1 and L = γ v r give L·v = 1,
    so the disc's speed-radius k/L is exactly the speed v of the circular orbit with that L. -/
theorem circular_L_v (g v r : Moves.Fraction) (h : g * v * v * r = 1) : (g * v * r) * v = 1 := by
  constructive_linarith

/-- Hence Sommerfeld's factor 1/(1 − (k/L)²) equals the circular orbit's γ² = 1/(1 − v²):
    the orbit's advance per lap equals that orbit's Thomas turn per lap. -/
theorem sommerfeld_eq_thomas (L v : Moves.Fraction) (h : L * v = 1) :
    1 - (1 / L) * (1 / L) = 1 - v * v := by
  have hL : L ≠ 0 := by intro h0; rw [h0] at h; constructive_linarith
  have e : 1 / L = v := by constructive_arith
  rw [e]

/-! ## 6. Hydrogen: Dirac's defect from the disc area -/

/-- Let f = 1/√(1 − α²/κ²) (so f²(κ² − α²) = κ²), x = f − 1 the disc area per lap over 2π,
    and δ = κx/(1 + x), i.e. δ f = κ(f − 1). Then (κ − δ)² = κ² − α²: Dirac's quantum defect,
    so E = mc²/√(1 + α²/(n − δ)²) is Dirac's fine structure. -/
theorem dirac_defect (κ α δ f : Moves.Fraction) (hf0 : f ≠ 0)
    (hδ : δ * f = κ * (f - 1)) (hf : f * f * (κ * κ - α * α) = κ * κ) :
    (κ - δ) * (κ - δ) = κ * κ - α * α := by
  have h1 : (κ - δ) * f = κ := by constructive_arith
  have h2 : f * f * ((κ - δ) * (κ - δ)) = f * f * (κ * κ - α * α) := by
    have : f * f * ((κ - δ) * (κ - δ)) = ((κ - δ) * f) * ((κ - δ) * f) := by constructive_ring
    rw [this, h1, hf]
  exact OrderedFieldFacts.mul_left_cancel_of_ne_zero (OrderedFieldFacts.mul_ne_zero hf0 hf0) h2

/-! ## 7. Gravity: the coefficients in units of hodograph area / c² (first order) -/

/-- PPN perihelion advance per orbit, 2π(2 + 2γ − β)M/p, in units of area/c² = πM/p. -/
def perihelionCoef (γ β : Moves.Fraction) : Moves.Fraction := 2 * (2 + 2 * γ - β)

/-- PPN geodetic turn per circular orbit, 2π(γ + ½)M/r, in units of area/c² = πM/r. -/
def geodeticCoef (γ : Moves.Fraction) : Moves.Fraction := 1 + 2 * γ

theorem gr_perihelion : perihelionCoef 1 1 = 6 := by unfold perihelionCoef; constructive_ring
theorem gr_geodetic : geodeticCoef 1 = 3 := by unfold geodeticCoef; constructive_ring
theorem nordstrom_perihelion : perihelionCoef (-1) (1 / 2) = -1 := by unfold perihelionCoef; constructive_linarith
theorem nordstrom_geodetic : geodeticCoef (-1) = -1 := by unfold geodeticCoef; constructive_ring

/-- **GR's orbit turns twice as much as its gyroscope** (first order). -/
theorem gr_orbit_twice_gyro : perihelionCoef 1 1 = 2 * geodeticCoef 1 := by unfold perihelionCoef geodeticCoef; constructive_ring

/-- In Nordström's scalar gravity the orbit turns exactly as much as its gyroscope
    (first order), as the electric orbit does exactly (§5). -/
theorem nordstrom_orbit_eq_gyro : perihelionCoef (-1) (1 / 2) = geodeticCoef (-1) := by unfold perihelionCoef geodeticCoef; constructive_linarith

/-- In general: perihelion − geodetic = 3 + 2γ − 2β. It vanishes for Nordström and is 3 for GR. -/
theorem orbit_minus_gyro (γ β : Moves.Fraction) :
    perihelionCoef γ β - geodeticCoef γ = 3 + 2 * γ - 2 * β := by
  unfold perihelionCoef geodeticCoef; constructive_ring

/-! ## 8. Gravity's 6, split exactly -/

/-- Local orbital speed squared of a circular Schwarzschild orbit, x = M/r: v² = x/(1 − 2x). -/
def vsq (x : Moves.Fraction) : Moves.Fraction := x / (1 - 2 * x)

/-- **The orbit's split**: (1 − 2x)(1 − 4v²) = 1 − 6x. -/
theorem orbit_split (x : Moves.Fraction) (h2 : 1 - 2 * x ≠ 0) :
    (1 - 2 * x) * (1 - 4 * vsq x) = 1 - 6 * x := by
  unfold vsq; constructive_arith

/-- **The gyroscope's split** (as on the Gravity Probe B page): (1 − 2x)(1 − v²) = 1 − 3x. -/
theorem gyro_split (x : Moves.Fraction) (h2 : 1 - 2 * x ≠ 0) :
    (1 - 2 * x) * (1 - vsq x) = 1 - 3 * x := by
  unfold vsq; constructive_arith

/-- The orbit's fractions combine by the circle operation: −6x = (−2x) ◯ (−4v²). -/
theorem orbit_fractions_fuse (x : Moves.Fraction) (h2 : 1 - 2 * x ≠ 0) :
    -(6 * x) = (-(2 * x)) ◯ (-(4 * vsq x)) := by
  show -(6 * x) = -(2 * x) + -(4 * vsq x) + -(2 * x) * -(4 * vsq x)
  unfold vsq; constructive_arith

/-- At the innermost stable orbit r = 6M the orbit's disc radius 2v reaches light speed. -/
theorem isco_two_v : 4 * vsq (1 / 6) = 1 := by unfold vsq; constructive_arith

/-- **Where the 2v comes from** (../orbits/twov): the energy potential E(1 − 1/√(1 − 2x)) has Newton's closure
    number N = (1 − 5x)/(1 − 2x), which is 1 − 3v². -/
theorem energy_pull_closure (x : Moves.Fraction) (h2 : 1 - 2 * x ≠ 0) :
    (1 - 5 * x) / (1 - 2 * x) = 1 - 3 * vsq x := by
  unfold vsq; constructive_arith

/-- So 1 − 6x = (1 − 2x)·[(1 − 3v²) − v²]: space, times the energy pull (3v²) and special relativity (v²),
    which add to 4v² = (2v)². -/
theorem six_is_two_one_three (x : Moves.Fraction) (h2 : 1 - 2 * x ≠ 0) :
    (1 - 2 * x) * ((1 - 3 * vsq x) - vsq x) = 1 - 6 * x := by
  unfold vsq; constructive_arith

/-- At the photon sphere r = 3M the gyroscope's disc radius v reaches light speed. -/
theorem photon_sphere_v : vsq (1 / 3) = 1 := by unfold vsq; constructive_arith

/-! ## 9. Gravity's 6 through the double copy (Kerr-Schild form, ../orbits/dcopy)

A probe in Schwarzschild, in Kerr-Schild form, has mass shell η(p,p) − (2M/r)(k·p)² = −1, with k·p = E + p_r.
The single copy (Coulomb) has η(p,p) − (2Q/r)(k·p) = −1: one power of k·p, not two. -/

/-- The square has three pieces: Newton's pull E², the cross term 2E·p, and space p². -/
theorem kp_square (e p : Moves.Fraction) : (e + p) * (e + p) = e * e + 2 * (e * p) + p * p := by constructive_ring

/-- First-order turn per lap, in units of π M²/L², when the three pieces carry weights a, b, c
    (checked by simulated orbits, dcopy K7–K8). Also called the Kerr–Schild coefficient (the old name was `ksCoef`);
    the checks below were `ks_all` and `ks_newton_*`. -/
def doubleCopyTurnCoef (a b c : Moves.Fraction) : Moves.Fraction := 4 * (b * b) + 2 * (a * c)

theorem turn_coef_all : doubleCopyTurnCoef 1 1 1 = 6 := by unfold doubleCopyTurnCoef; constructive_ring
theorem turn_coef_pull_only : doubleCopyTurnCoef 1 0 0 = 0 := by unfold doubleCopyTurnCoef; constructive_ring
theorem turn_coef_pull_space : doubleCopyTurnCoef 1 0 1 = 2 := by unfold doubleCopyTurnCoef; constructive_ring
theorem turn_coef_pull_cross : doubleCopyTurnCoef 1 1 0 = 4 := by unfold doubleCopyTurnCoef; constructive_ring

/-- The single copy's cross term has strength 1 (Sommerfeld's 1); gravity's has strength 2, from the 2 in 2E·p,
    so it gives 2² = 4. With space's 2 that is the 6. -/
theorem six_is_space_plus_square : (2 : Moves.Fraction) + 2 * 2 * 1 = 6 := by constructive_ring

/-- The clock-warp reading's special relativity (1) and energy pull (3) are the double copy's one square. -/
theorem one_plus_three_is_square : (1 : Moves.Fraction) + 3 = 2 * 2 := by constructive_ring

/-- Completing the square in p_r (a canonical shift) turns the Kerr-Schild shell into a static one with
    1/A = 1 + φ + φ²/(1 − φ), which is 1/(1 − φ): Schwarzschild's clock factor, φ = 2M/r. -/
theorem ks_clock (φ : Moves.Fraction) (h : 1 - φ ≠ 0) : 1 + φ + φ * φ / (1 - φ) = 1 / (1 - φ) := by constructive_arith

end Hypersphere
