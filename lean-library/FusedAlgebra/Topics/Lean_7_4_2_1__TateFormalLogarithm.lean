/-
  TateFormalLogarithm: step 2 of Tate's uniformisation, the operation's half (tree 7.4.2.1)
  =========================================================================================

  Core Lean 4, no mathlib, no `sorry`, no choice. Fractions only (no real numbers). The series are the library's one
  formal power series object, `FormalPowerSeries` (page 9.2.5.8), over the fractions.

  The picture. Step 2 asks the map u ↦ (X(u), Y(u)) to carry the operation a ∘ₖ b to the curve's addition near
  u = 1 + a = 1. The global way to see it is through logarithms, the helix lift: climb the helix, and composing
  becomes adding heights. On the operation's side that needs two facts, and both are here.

  1. The invariant derivative (1 + k·a)·d/da commutes with composing by any b. That is the candidate field's own
     theorem, `Moves.InvariantDerivative.invariant_derivative_commutes_with_composition` (page 9.2.5.1).
  2. The helix lift L(a) = log(1 + k·a)/k is the one formal power series with L(0) = 0 whose invariant derivative is
     1. Its derivative is the reciprocal of the slope, 1/(1 + k·a) = Σ (−k·a)ⁿ (`reciprocal_slope_coefficient`), so
     its coefficients are (−k)ⁿ/(n + 1) (`helix_lift_coefficient`, `invariant_derivative_of_helix_lift_at_zero`,
     `invariant_derivative_of_helix_lift_succ`), and no other series has that property
     (`series_equal_of_equal_invariant_derivative`, `helix_lift_unique`). The uniqueness is one induction over the
     coefficients, every dial at once: the invariant derivative sees every coefficient but the constant one.

  A formal power series is its list of coefficients, n ↦ cₙ (no truncation; `FormalPowerSeries.coeff`). The slope's
  reciprocal is a genuine inverse in the ring of series, (1 + k·q)·Σ (−k·q)ⁿ = 1 (`slope_times_reciprocal_slope`).
  Read coefficient by coefficient, the
  invariant derivative (1 + k·a)·Σ n·cₙ·aⁿ⁻¹ has aⁿ-coefficient (n + 1)·cₙ₊₁ + k·n·cₙ
  (`invariant_derivative_coefficient`); this is the candidate field `Moves.InvariantDerivative.invariant_derivative`
  read on series instead of evaluated on polynomials. A Lean bridge between the two readings is still to write.

  Not here yet (the curve's half of step 2, the hard part): the curve's own invariant differential dX/(2Y + X) is
  unchanged by the curve's addition (classical, Silverman, AEC III.5.1), and the formal-parameter series t(φ(a))
  with log_E(t(φ(a))) = L(a), which needs series substitution. With those, step 1 (`TateDifferential`) and this file
  give φ(a ∘₁ b) = φ(a) ⊕ φ(b) as formal series near u = 1.

  Known math throughout: the formal logarithm of the multiplicative group and the uniqueness of formal integration in
  characteristic 0 (Silverman, AEC IV.5). New here is only the reading through the operation's slope.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_8__FormalPowerSeries

namespace TateFormalLogarithm

/-- The index n as a fraction, 0, 1, 2, …, built by counting so its properties are one induction away. -/
def index_as_fraction : Nat → Moves.Fraction
  | 0 => 0
  | n + 1 => index_as_fraction n + 1

theorem index_as_fraction_nonneg : ∀ n : Nat, 0 ≤ index_as_fraction n
  | 0 => by simp only [index_as_fraction] <;> constructive_linarith
  | n + 1 => by
      have h := index_as_fraction_nonneg n
      simp only [index_as_fraction] <;> constructive_linarith

/-- **The invariant derivative of a formal power series**, coefficient n: the series Σ cₙ·aⁿ on dial k has
    (1 + k·a)·(d/da) Σ cₙ·aⁿ = Σ ((n + 1)·cₙ₊₁ + k·n·cₙ)·aⁿ. -/
def invariant_derivative_coefficient (k : Moves.Fraction) (c : FormalPowerSeries Moves.Fraction) (n : Nat) :
    Moves.Fraction :=
  (index_as_fraction n + 1) * c.coeff (n + 1) + k * index_as_fraction n * c.coeff n

/-- **Formal integration is unique**: two series with the same constant term and the same invariant derivative are
    the same series. One induction: the aⁿ-coefficient of the invariant derivative pins cₙ₊₁ once cₙ is known. -/
theorem series_equal_of_equal_invariant_derivative (k : Moves.Fraction) (c c' : FormalPowerSeries Moves.Fraction)
    (h0 : c.coeff 0 = c'.coeff 0)
    (h : ∀ n, invariant_derivative_coefficient k c n = invariant_derivative_coefficient k c' n) :
    c = c' := by
  apply FormalPowerSeries.ext
  intro n
  induction n with
  | zero => exact h0
  | succ m ih =>
    have hm := h m
    unfold invariant_derivative_coefficient at hm
    have hd : (index_as_fraction m + 1) * (c.coeff (m + 1) - c'.coeff (m + 1)) = 0 := by constructive_arith
    have hpos := index_as_fraction_nonneg m
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hd with h1 | h1
    · constructive_linarith
    · constructive_linarith

/-- The reciprocal of the slope, 1/(1 + k·a) = Σ (−k)ⁿ·aⁿ, coefficient by coefficient. -/
def reciprocal_slope_coefficient (k : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 1
  | n + 1 => -k * reciprocal_slope_coefficient k n

/-- Slope times reciprocal slope is 1: (1 + k·a)·Σ (−k·a)ⁿ has constant term 1 … -/
theorem slope_times_reciprocal_slope_at_zero (k : Moves.Fraction) : reciprocal_slope_coefficient k 0 = 1 := rfl

/-- … and every higher coefficient 0: (−k)ⁿ⁺¹ + k·(−k)ⁿ = 0. -/
theorem slope_times_reciprocal_slope_succ (k : Moves.Fraction) (n : Nat) :
    reciprocal_slope_coefficient k (n + 1) + k * reciprocal_slope_coefficient k n = 0 := by
  simp only [reciprocal_slope_coefficient] <;> constructive_ring

/-- **The helix lift** log(1 + k·a)/k as a formal power series: constant term 0, and the coefficient of aⁿ⁺¹ is the
    reciprocal slope's aⁿ-coefficient divided by n + 1, that is (−k)ⁿ/(n + 1). -/
def helix_lift_coefficient (k : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 0
  | n + 1 => reciprocal_slope_coefficient k n / (index_as_fraction n + 1)

/-- The helix lift as a formal power series. -/
def helix_lift (k : Moves.Fraction) : FormalPowerSeries Moves.Fraction := ⟨helix_lift_coefficient k⟩

/-- The reciprocal of the slope as a formal power series, Σ (−k)ⁿ·qⁿ. -/
def reciprocal_slope (k : Moves.Fraction) : FormalPowerSeries Moves.Fraction := ⟨reciprocal_slope_coefficient k⟩

/-- **The slope's reciprocal is its inverse among series**: (1 + k·q)·Σ (−k·q)ⁿ = 1. Coefficient n + 1 of the left
    side is (−k)ⁿ⁺¹ + k·(−k)ⁿ = 0. Standard terms: the geometric series as an inverse (algebra). -/
theorem slope_times_reciprocal_slope (k : Moves.Fraction) :
    (1 + FormalPowerSeries.constant k * FormalPowerSeries.indeterminate) * reciprocal_slope k = 1 := by
  apply FormalPowerSeries.ext; intro n
  rw [FormalPowerSeries.right_distrib, FormalPowerSeries.one_mul, FormalPowerSeries.coeff_add,
    FormalPowerSeries.coeff_constant_mul_mul]
  cases n with
  | zero =>
    rw [FormalPowerSeries.coeff_indeterminate_mul_zero, FormalPowerSeries.coeff_one_series_zero]
    show (1 : Moves.Fraction) + k * 0 = 1
    constructive_ring
  | succ n =>
    rw [FormalPowerSeries.coeff_indeterminate_mul_succ, FormalPowerSeries.coeff_one_series_succ]
    exact slope_times_reciprocal_slope_succ k n

/-- The helix lift's derivative is the reciprocal slope: (n + 1)·Lₙ₊₁ = (−k)ⁿ. -/
theorem helix_lift_derivative_step (k : Moves.Fraction) (n : Nat) :
    (index_as_fraction n + 1) * (helix_lift k).coeff (n + 1) = reciprocal_slope_coefficient k n := by
  have hpos := index_as_fraction_nonneg n
  have hne : index_as_fraction n + 1 ≠ 0 := by constructive_linarith
  show (index_as_fraction n + 1) * helix_lift_coefficient k (n + 1) = _
  simp only [helix_lift_coefficient]
  rw [OrderedFieldFacts.mul_comm]
  exact OrderedFieldFacts.div_mul_cancel hne

/-- The helix lift's invariant derivative is 1: constant term … -/
theorem invariant_derivative_of_helix_lift_at_zero (k : Moves.Fraction) :
    invariant_derivative_coefficient k (helix_lift k) 0 = 1 := by
  have h1 := helix_lift_derivative_step k 0
  unfold invariant_derivative_coefficient
  rw [h1]
  simp only [index_as_fraction, reciprocal_slope_coefficient, helix_lift, helix_lift_coefficient] <;> constructive_ring

/-- … and every higher coefficient 0. -/
theorem invariant_derivative_of_helix_lift_succ (k : Moves.Fraction) (m : Nat) :
    invariant_derivative_coefficient k (helix_lift k) (m + 1) = 0 := by
  have h1 := helix_lift_derivative_step k (m + 1)
  have h2 := helix_lift_derivative_step k m
  unfold invariant_derivative_coefficient
  rw [h1]
  simp only [index_as_fraction, reciprocal_slope_coefficient] <;> constructive_arith

/-- **The helix lift is the only one**: a series with constant term 0 whose invariant derivative is 1 is the helix
    lift, on every dial. This is the operation's formal logarithm, the target of step 2's log_E(t(φ(a))) = L(a). -/
theorem helix_lift_unique (k : Moves.Fraction) (c : FormalPowerSeries Moves.Fraction) (h0 : c.coeff 0 = 0)
    (h1 : invariant_derivative_coefficient k c 0 = 1)
    (hs : ∀ m, invariant_derivative_coefficient k c (m + 1) = 0) :
    c = helix_lift k := by
  apply series_equal_of_equal_invariant_derivative k c (helix_lift k)
  · rw [h0]; rfl
  · intro n
    cases n with
    | zero => rw [h1, invariant_derivative_of_helix_lift_at_zero]
    | succ m => rw [hs m, invariant_derivative_of_helix_lift_succ]

end TateFormalLogarithm
