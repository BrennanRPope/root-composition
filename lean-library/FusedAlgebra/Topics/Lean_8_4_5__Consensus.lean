/-
  Consensus (alternatives to proof of work) in Fused Hyperoperation Algebra
  =========================================================================

  Companion page: ../index.html.  Numbers: ../checks.py.  Pictures: ../figures.py.

  STATUS: core Lean 4 only (no mathlib), no `sorry`. Checked with Lean 4.24.0:
      lean ConsensusFused.lean
  Uses core `Moves.Fraction`, `constructive_arith` for ring arithmetic, `constructive_linarith_cases` for whole numbers and
  `decide +kernel` for exact rational checks.

  The circle operation (called weighted mult-add before 1.0):  a ◯[k] b = a + b + k·a·b.
    k =  1   the plain circle operation, 1 + (a ◯ b) = (1+a)(1+b)
    k = −1   "either one happens":  a ◯[−1] b = 1 − (1−a)(1−b)

  What Lean does NOT check: anything with real numbers, logarithms or limits;
  the probability models themselves (that a race is a gambler's ruin, that a
  committee is a binomial draw); and the simulations. Those are in checks.py.

  LIBRARY NOTE: in the shared library the circle operation, the circle operation with dial k and the weighted power (circK, wpow) come from FusedAlgebra.Lean_0_1__Base; the local copies were removed.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_7_5_4__InformationTheory
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ConsensusFused

open CircleOp


/-! ## 0. The algebra -/

-- `either` (k = −1 is "at least one of two independent events"): same statement as `InfoFused.union_rule`, kept there (one proof per fact, Dec 17, 2026).

-- `slope_of_circ_power_equal_power_of_slope` (The circle power climbs the cube): same statement as `InfoFused.climb`, kept there (one proof per fact, Dec 17, 2026).

theorem mpow_lift1 (a : Moves.Fraction) (n : Nat) : 1 + wpow 1 a n = pw (1 + a) n := by
  have h := InfoFused.climb 1 a n
  simp only [OrderedFieldFacts.one_mul] at h; exact h

/-! ## 1. Proof of work: depth is a circle power, 1/2 is the identity

  An attacker with share q, honest share 1 − q, z blocks behind, catches up
  with probability r^z where r = q/(1−q).  Put a = r − 1.  Then r^z = 1 + a^(◯z).
-/

/-- The step a = r − 1 written without division. -/
theorem step_formula (q : Moves.Fraction) (h : q ≠ 1) : (q / (1 - q) - 1) * (1 - q) = 2 * q - 1 := by
  have h1 : (1 - q) ≠ 0 := by constructive_arith
  have : q / (1 - q) * (1 - q) = q := OrderedFieldFacts.div_mul_cancel h1
  constructive_linarith

/-- At the 51% line the step is exactly the circle-operation identity. -/
theorem half_is_identity : (1/2 : Moves.Fraction) / (1 - 1/2) - 1 = 0 := by decide +kernel

/-- Powers of the identity do nothing: at q = 1/2 waiting more blocks buys no security. -/
theorem depth_useless (n : Nat) : wpow 1 0 n = 0 :=
  Moves.wpow_of_zero 1 n

/-- Catch-up probability as a circle power, checked exactly for q = 1/4, z = 6:
    r = 1/3, a = −2/3, and 1 + a^(◯6) = (1/3)^6. -/
theorem quarter_six : 1 + wpow 1 (-2/3) 6 = 1 / 729 := by decide +kernel

/-! ## 2. BFT voting: where 1/3 comes from

  Two quorums of size Q among n validators overlap in at least 2Q − n.
  Safety: the overlap must hold an honest validator, 2Q − n > f.
  Liveness: a quorum must form without the f faulty ones, Q = n − f.
-/

theorem bft_safe (n f : Nat) (h : 3 * f < n) : 2 * (n - f) > n + f := by constructive_linarith
theorem bft_unsafe (n f : Nat) (h : n ≤ 3 * f) : 2 * (n - f) ≤ n + f := by constructive_linarith
/-- Three quorums sharing an honest validator need f < n/4. -/
theorem three_quorums (n f : Nat) (h : 4 * f < n) : 3 * (n - f) > 2 * n + f := by constructive_linarith
/-- The longest-chain rule needs only a majority: one "quorum" against the rest. -/
theorem one_quorum (n f : Nat) (h : 2 * f < n) : n - f > f := by constructive_linarith

/-! ## 3. Committees and delegation: the layers of the cube

  Three independent members, each faulty with chance p: the cube's layers hold
  (1−p)^3, 3p(1−p)^2, 3p^2(1−p), p^3 (Pascal 1,3,3,1).  A majority of three
  goes bad on the top two layers.
-/

def maj3 (p : Moves.Fraction) : Moves.Fraction := p^3 + 3 * p^2 * (1 - p)

theorem layers_sum (p : Moves.Fraction) :
    (1 - p)^3 + 3 * p * (1 - p)^2 + 3 * p^2 * (1 - p) + p^3 = 1 := by constructive_ring
theorem maj3_closed (p : Moves.Fraction) : maj3 p = 3 * p^2 - 2 * p^3 := by unfold maj3; constructive_ring
theorem maj3_half : maj3 (1/2) = 1/2 := by decide +kernel
theorem maj3_mirror (p : Moves.Fraction) : maj3 (1 - p) = 1 - maj3 p := by unfold maj3; constructive_ring
/-- The pull toward 0 below 1/2 and toward 1 above it. -/
theorem maj3_drift (p : Moves.Fraction) : maj3 p - p = -(p * (1 - p) * (1 - 2 * p)) := by unfold maj3; constructive_ring
theorem maj3_shrinks (p : Moves.Fraction) (h0 : 0 < p) (h1 : p < 1/2) : maj3 p < p := by
  have hp : 0 < p * (1 - p) := OrderedFieldFacts.mul_pos h0 (by constructive_linarith)
  have hq : 0 < p * (1 - p) * (1 - 2 * p) := OrderedFieldFacts.mul_pos hp (by constructive_linarith)
  have := maj3_drift p
  constructive_linarith

/-! ## 4. Candidate B fails: the Sybil corner

  Weighting stake by log(1+s) makes weight additive under the circle operation.  Real stake
  adds with +.  In the multiplicative coordinate W = 1 + s, splitting s1 + s2
  into two accounts turns 1 + s1 + s2 into (1 + s1)(1 + s2): the gain is the
  corner square s1·s2, never negative.
-/

theorem sybil_corner (s1 s2 : Moves.Fraction) : (1 + s1) * (1 + s2) - (1 + (s1 + s2)) = s1 * s2 := by constructive_ring
theorem sybil_gain (s1 s2 : Moves.Fraction) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    1 + (s1 + s2) ≤ (1 + s1) * (1 + s2) := by
  have := OrderedFieldFacts.mul_nonneg h1 h2; constructive_linarith

/-- An additive weight is split-proof: n equal accounts weigh what one does. -/
theorem additive_split (f : Moves.Fraction → Moves.Fraction) (hf : ∀ a b, f (a + b) = f a + f b) (s : Moves.Fraction) :
    ∀ n : Nat, f ((n : Moves.Fraction) * s) = (n : Moves.Fraction) * f s := by
  have h0 : f 0 = 0 := by have := hf 0 0; constructive_arith
  intro n
  induction n with
  | zero => rw [Lean.Grind.Semiring.natCast_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.zero_mul, h0]
  | succ n ih =>
    have : ((n + 1 : Nat) : Moves.Fraction) * s = (n : Moves.Fraction) * s + s := by
      rw [OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith
    rw [this, hf, ih, OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith

/-! ## 5. Candidate A fails: fusing stake with age

  Two parties.  The attacker holds 1/5 of the stake and has been silent for 10
  epochs; the honest side holds 4/5 and last produced 1 epoch ago.
-/

/-- Coin age s·(1+t): the 20% attacker outweighs the 80% honest side. -/
theorem coin_age_flip : (4/5 : Moves.Fraction) * (1 + 1) < (1/5) * (1 + 10) := by decide +kernel
/-- Fused exponent (1+s)^(1+t) − 1: the same flip, more strongly. -/
theorem fused_age_flip : pw (1 + 4/5 : Moves.Fraction) (1 + 1) - 1 < pw (1 + 1/5 : Moves.Fraction) (1 + 10) - 1 := by
  decide +kernel
/-- Plain stake keeps the honest majority. -/
theorem linear_keeps : (1/5 : Moves.Fraction) < 4/5 := by decide +kernel

/-! ## 6. Slashing and long-range attacks: k = −1 powers -/

-- `caught` (m independent watchers each catching a double vote with chance d): same statement as `InfoFused.series_system`, kept there (one proof per fact, Dec 17, 2026).

/-! ## 7. Verifiable delay functions: doubling up the cube

  A VDF computes x^(2^T) by T squarings.  In circle-operation coordinates squaring is
  a ◯ a.  Pietrzak's proof checks the two halves: (x^(2^m))^(2^n) = x^(2^(m+n)).
-/

def dbl : Nat → Moves.Fraction → Moves.Fraction
  | 0, a => a
  | n + 1, a => circ (dbl n a) (dbl n a)

theorem dbl_lift (a : Moves.Fraction) (n : Nat) : 1 + dbl n a = pw (1 + a) (2 ^ n) := by
  induction n with
  | zero => simp [dbl, pw]; constructive_ring
  | succ n ih =>
    rw [dbl, slope_of_circ_equal_product_of_slopes, ih, Nat.pow_succ, pw_mul]
    simp [pw] <;> constructive_ring

theorem pietrzak_halves (x : Moves.Fraction) (m n : Nat) : pw (pw x (2 ^ m)) (2 ^ n) = pw x (2 ^ (m + n)) := by
  rw [Nat.pow_add, pw_mul]

/-! ## 8. Energy, from published figures (TWh per year) -/

/-- Ethereum before the Merge ~23 TWh, after ~0.0026 TWh (CCRI 2022): over 99.98% less. -/
theorem merge_cut : (23 - 26/10000 : Moves.Fraction) / 23 > 9998/10000 := by decide +kernel

end ConsensusFused
