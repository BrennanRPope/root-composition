import Mathlib

/-!
Sample statements for JunkFix on Mathlib types (see ../README.md). Run from the junk-fix folder:

  python3 tools/junkfix.py --project ../lean-library-mathlib --inject test-mathlib/Sample.lean

Each proof is a Mathlib lemma, so the file compiles before and after the fix.
-/

-- Silent: the hypothesis is already there.
theorem log_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

-- Silent: positivity proves 0 ≤ x ^ 2 + 1.
theorem sqrt_ok (x : ℝ) : 0 ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_nonneg _

-- Flagged: true at x = 0 too, so the new hypothesis is never used (harmless junk).
theorem div_self_le (x : ℝ) : x / x ≤ 1 := div_self_le_one x

-- Flagged twice: log at |x| and at x.
theorem log_abs' (x : ℝ) : Real.log |x| = Real.log x := Real.log_abs x

-- Flagged: x⁻¹⁻¹ needs x ≠ 0, split from the inner inverse.
theorem inv_inv' (x : ℝ) : x⁻¹⁻¹ = x := inv_inv x

-- Flagged: real power and square root of a possibly negative x.
theorem rpow_half (x : ℝ) : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x

-- Flagged: the derivative of an arbitrary f needs DifferentiableAt.
theorem deriv_neg' (f : ℝ → ℝ) (x : ℝ) : deriv (fun y => -f y) x = -deriv f x := deriv.neg

-- Silent: fun_prop proves y ↦ y ^ 2 is differentiable.
theorem deriv_sq (x : ℝ) : deriv (fun y => y ^ 2) x = 2 * x := by simp

-- Flagged although the guard follows from hs (no listed tactic proves s ≠ 1 from 1 < s.re).
theorem zeta_ne (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
