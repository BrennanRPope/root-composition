/-
  Finance as the circle operation (called mult-add before 1.0)
  ===================

  Part of Fused Hyperoperation Algebra. Companion page and checks: ../ (econ-forecasting).

  STATUS: core Lean 4 only (no mathlib), no `sorry`. Run it with
  `lean FinanceMultAdd.lean`. Checked with Lean 4.37.0-rc1.

  The circle operation is a ◯ b = a + b + ab = (1+a)(1+b) − 1, and a ⊖ b = (a − b)/(1 + b) undoes it.

  Proved:
  * fisher:       (nominal ⊖ inflation) ◯ inflation = nominal. The real rate is the
                  circle-operation difference, not the plain difference.
  * mall_growth:  combining a list of yearly returns by the circle operation gives the total growth minus 1
                  (the n-cube of returns, all its corners together).
  * drag, drag_le: up s then down s around a mean m: (1+m+s)(1+m−s) = (1+m)² − s².
                  Volatility drag is the s×s square cut out of the corner.
  * gordon:       with q(1 + j) = 1, j·(q + q² + … + q^N) = 1 − q^N. A dividend growing
                  at g discounted at r is a flat perpetuity at j = r ⊖ g (q = (1+g)/(1+r)).
  * gsum_le:      for j > 0 the price never passes D/j.
  * gsum_pole:    for q ≥ 1 (growth at or above the discount rate) the N-year price is at
                  least N: the price has no ceiling. That is the pole at g = r.
  * am_hm, power_mean, average_factors: averaging two discount factors is never less than
                  discounting at the averaged growth factor, for every horizon n. This is the
                  geometric reason long-run discount rates fall when the rate is uncertain.
  * lowest_rate_wins: the averaged factor is at least half the factor of the lowest rate,
                  so over long horizons the lowest-rate corner sets the rate.

  LIBRARY NOTE: the circle operation and circle-operation subtraction (msub, Fisher's rule) come from FusedAlgebra.Lean_0_1__Base; wrapped in namespace FinanceCircle.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma
import FusedAlgebra.Foundations.Lean_9_2_5_4_21__GammaAtFractions
import FusedAlgebra.Foundations.Lean_9_2_5_4_24__FractionPowers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FinanceCircle

open CircleOp

/-- Fisher's rule: real rate ◯ inflation = nominal rate (msub and the proof live in Base). -/
theorem fisher (a b : Moves.Fraction) (h : 1 + b ≠ 0) : circ (msub a b) b = a := msub_circ a b h

theorem drag (m s : Moves.Fraction) : (1 + m + s) * (1 + m - s) = (1 + m) ^ 2 - s ^ 2 := by constructive_ring


def gsum (q : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 0
  | n + 1 => gsum q n + q ^ (n + 1)

/-- `gsum` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem gsum_eq_aggregate (q : Moves.Fraction) (n : Nat) : gsum q n = (CircleOp.chain 0 ((List.range n).map (fun i => q ^ (i + 1)))).aggregate :=
  Moves.running_sum_eq_aggregate (gsum q) _ rfl (fun _ => rfl) n

theorem gordon (q j : Moves.Fraction) (h : q * (1 + j) = 1) : ∀ N, j * gsum q N = 1 - q ^ N := fun N => by
  have t := Moves.running_sum_telescopes j (gsum q) (fun n => q ^ (n + 1)) (fun n => -q ^ n) rfl (fun _ => rfl) (fun n => by
    calc j * q ^ (n + 1) + -q ^ n = q ^ n * (q * (1 + j)) - q ^ n - q ^ (n + 1) := by rw [OrderedFieldFacts.pow_succ]; constructive_ring
      _ = _ := by rw [h]; constructive_ring) N
  rw [OrderedFieldFacts.pow_zero] at t
  calc _ = j * gsum q N + -1 + 1 := by constructive_ring
    _ = _ := by rw [t]; constructive_ring
-- `sq_nonneg'`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

-- `pow_nonneg'`: same statement as `Moves.Limits.Gamma.X_pow_nonneg`, kept there (one proof per fact, Dec 17, 2026).

-- `one_le_pow`: same statement as `Moves.Limits.GammaFractions.one_le_pow`, kept there (one proof per fact, Dec 17, 2026).

-- `pow_le_pow'`: same statement as `Moves.Limits.FractionPowers.pow_le_pow_of_le`, kept there (one proof per fact, Dec 17, 2026).

theorem cheb {x y : Moves.Fraction} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) : 0 ≤ (x ^ n - y ^ n) * (x - y) := by
  rcases (OrderedFieldFacts.le_total (a := y) (b := x)) with h | h
  · have := Moves.Limits.FractionPowers.pow_le_pow_of_le hy h n
    exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  · have := Moves.Limits.FractionPowers.pow_le_pow_of_le hx h n
    have := OrderedFieldFacts.mul_nonneg (by constructive_linarith : (0:Moves.Fraction) ≤ y ^ n - x ^ n) (by constructive_linarith : (0:Moves.Fraction) ≤ y - x)
    constructive_linarith

theorem power_mean {x y : Moves.Fraction} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ n : Nat, ((x + y) / 2) ^ n ≤ (x ^ n + y ^ n) / 2
  | 0 => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; constructive_linarith
  | n + 1 => by
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    have ih := power_mean hx hy n
    have hA : 0 ≤ (x + y) / 2 := by constructive_linarith
    have s1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left ih hA
    have c := cheb hx hy n
    constructive_linarith

theorem drag_le (m s : Moves.Fraction) : (1 + m + s) * (1 + m - s) ≤ (1 + m) ^ 2 := by
  rw [drag]; have h := Moves.Missing.sq_nonneg s
  rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul]
  constructive_linarith

theorem am_hm {u v x y : Moves.Fraction} (hu : 0 < u) (hv : 0 < v) (hx : x * u = 1) (hy : y * v = 1) :
    ∀ c : Moves.Fraction, c * ((u + v) / 2) = 1 → c ≤ (x + y) / 2 := by
  intro c hc
  have key : x * v + y * u - 2 = x * y * ((u - v) * (u - v)) := by constructive_arith
  have hx0 : 0 ≤ x := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := x)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hu) (by constructive_linarith : (0:Moves.Fraction) ≤ -x); constructive_linarith
  have hy0 : 0 ≤ y := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := y)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hv) (by constructive_linarith : (0:Moves.Fraction) ≤ -y); constructive_linarith
  have p := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hx0 hy0) (Moves.Missing.sq_nonneg (u - v))
  -- (x + y)(u + v) = 2 + xv + yu >= 4, and c (u + v) = 2
  have e : (x + y) * (u + v) = x * u + y * v + (x * v + y * u) := by constructive_ring
  have p' : 0 ≤ x * v + y * u - 2 := by rw [key]; exact p
  have h4 : 4 ≤ (x + y) * (u + v) := by rw [e, hx, hy]; constructive_linarith
  have hc0 : 0 ≤ c := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := c)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith : (0:Moves.Fraction) ≤ (u + v) / 2) (by constructive_linarith : (0:Moves.Fraction) ≤ -c); constructive_linarith
  have h5 := OrderedFieldFacts.mul_le_mul_of_nonneg_left h4 hc0
  have e2 : c * ((x + y) * (u + v)) = (x + y) * (2 * (c * ((u + v) / 2))) := by constructive_linarith
  rw [e2, hc] at h5
  constructive_linarith

theorem average_factors {u v x y d : Moves.Fraction} (hu : 0 < u) (hv : 0 < v) (hx : x * u = 1) (hy : y * v = 1)
    (n : Nat) (hd : d * ((u + v) / 2) ^ n = 1) : d ≤ (x ^ n + y ^ n) / 2 := by
  have hpos : 0 < (u + v) / 2 := by constructive_linarith
  let c := 1 / ((u + v) / 2)
  have hc : c * ((u + v) / 2) = 1 := OrderedFieldFacts.div_mul_cancel (by constructive_linarith)
  have hcn : c ^ n * ((u + v) / 2) ^ n = 1 := by rw [← OrderedFieldFacts.mul_pow, hc]; exact OrderedFieldFacts.one_pow n
  have hdc : d = c ^ n := by
    have : d * ((u + v) / 2) ^ n * c ^ n = c ^ n * ((u + v) / 2) ^ n * d := by constructive_ring
    constructive_arith
  have hx0 : 0 ≤ x := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := x)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hu) (by constructive_linarith : (0:Moves.Fraction) ≤ -x); constructive_linarith
  have hy0 : 0 ≤ y := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := y)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hv) (by constructive_linarith : (0:Moves.Fraction) ≤ -y); constructive_linarith
  have h1 := am_hm hu hv hx hy c hc
  have hc0 : 0 ≤ c := by
    rcases (OrderedFieldFacts.le_total (a := 0) (b := c)) with h | h
    · exact h
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hpos) (by constructive_linarith : (0:Moves.Fraction) ≤ -c); constructive_linarith
  have h2 := Moves.Limits.FractionPowers.pow_le_pow_of_le hc0 h1 n
  have h3 := power_mean hx0 hy0 n
  constructive_linarith

def mall : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | r :: rs => circ r (mall rs)

def growth : List Moves.Fraction → Moves.Fraction
  | [] => 1
  | r :: rs => (1 + r) * growth rs

/-- The fold of a run of rates is the aggregate of its links on dial 1 (page 9.2.5.9). -/
theorem mall_eq_aggregate : ∀ rs, mall rs = (chain 1 rs).aggregate :=
  Moves.links_fold_eq_aggregate mall rfl fun r _ => (circK_one r _).symm

theorem mall_growth : ∀ rs : List Moves.Fraction, mall rs = growth rs - 1 := fun rs => by
  rw [mall_eq_aggregate, aggregate_one_eq_foldCirc, Moves.list_product_eq_prodL growth (fun r => 1 + r) rfl (fun _ _ => rfl) rs, ← foldCirc_lift]
  constructive_ring

theorem gsum_le (q j : Moves.Fraction) (h : q * (1 + j) = 1) (hq : 0 ≤ q) (N : Nat) : j * gsum q N ≤ 1 := by
  rw [gordon q j h N]; have := Moves.Limits.Gamma.X_pow_nonneg hq N; constructive_linarith

theorem gsum_pole {q : Moves.Fraction} (hq : 1 ≤ q) : ∀ N : Nat, (N : Moves.Fraction) ≤ gsum q N
  | 0 => by simp only [gsum]; constructive_arith
  | N + 1 => by
    simp only [gsum]
    have := gsum_pole hq N
    have := Moves.Limits.GammaFractions.one_le_pow hq (N + 1)
    have : ((N + 1 : Nat) : Moves.Fraction) = (N : Moves.Fraction) + 1 := by
      rw [OrderedFieldFacts.natCast_add (α := Moves.Fraction)]; constructive_arith
    constructive_linarith

theorem lowest_rate_wins {x y : Moves.Fraction} (hy : 0 ≤ y) (hxy : y ≤ x) (n : Nat) :
    x ^ n / 2 ≤ (x ^ n + y ^ n) / 2 ∧ (x ^ n + y ^ n) / 2 ≤ x ^ n := by
  have := Moves.Limits.Gamma.X_pow_nonneg hy n
  have := Moves.Limits.FractionPowers.pow_le_pow_of_le hy hxy n
  constructor <;> constructive_linarith


end FinanceCircle
