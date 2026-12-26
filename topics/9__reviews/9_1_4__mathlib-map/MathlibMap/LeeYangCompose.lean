import MathlibMap.LeeYangPolya
import FusedAlgebra.Lean_0_1__Base

/-!
# The Lee–Yang climb as one more composition (page 9.1.4)

The question is whether the climb `a → a + 1` in the Lee–Yang ℓp rule is the operation at work.
This file proves the naming part exactly:

* `wt_succ_eq_circK`: the weight one step up is one more composition at dial `k = 1` with the
  shape `-x^p`: `(1 - x^p)^(a+1) = 1 + ((1 - x^p)^a - 1) ∘₁ (-x^p)`, for any real `a ≥ 0`;
* `wt_nat_eq_mpow`: for whole `n`, the weight is `1 +` the `n`-fold circle power of `-x^p`.

Honest verdict: this is the operation's lift identity (`slope_of_circK_equal_product_of_slopes`,
`slope_of_circ_power_equal_power_of_slope`) read on the weight. It names the climb exactly, but it
does no analytic work. That the zeros stay real after the step is the hard part (Krein's theorem,
Pólya–Schur), and it still sits in `Toolkit.climb` as a cited input.
-/

namespace MathlibMap.LeeYang

/-- One more unit of `a` is one more composition with `-x^p` at dial `1`. -/
theorem wt_succ_eq_circK {p a x : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    wt p (a + 1) x = 1 + CircleOp.circK 1 (wt p a x - 1) (-(x ^ p)) := by
  have h0 : 0 ≤ 1 - x ^ p := by
    have : x ^ p ≤ 1 := Real.rpow_le_one hx0 hx1 hp
    linarith
  rw [CircleOp.circK_def, wt, wt, Real.rpow_add' h0 (by linarith), Real.rpow_one]
  ring

/-- For whole `n`, the weight is `1 +` the `n`-fold circle power of `-x^p`. -/
theorem wt_nat_eq_mpow (p x : ℝ) (n : ℕ) : wt p n x = 1 + CircleOp.mpow (-(x ^ p)) n := by
  rw [CircleOp.slope_of_circ_power_equal_power_of_slope, wt, Real.rpow_natCast, sub_eq_add_neg]

end MathlibMap.LeeYang
