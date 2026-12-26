/-
  Data center energy in Fused Hyperoperation Algebra.
  Core Lean 4 only (no mathlib), no `sorry`. Quantities are in whole units (e.g. milliwatts),
  so Nat/Int stand in for the real numbers; every statement is a polynomial identity or
  inequality, so it holds for the reals by the same algebra.

  The circle operation (called mult-add before 1.0) (rung 2):  a ◯ b = a + b + a*b,  and  (a ◯ b) + 1 = (a+1)(b+1).
  A stage's overhead odds r = (input - output)/output, so input = output * (1 + r).

  LIBRARY NOTE: the circle operation and the list fold (foldCirc, the power chain) come from FusedAlgebra.Lean_0_1__Base; the local copies were removed.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace DataCenterFused

open CircleOp


/-- Product of (1 + r) over the stages. -/
def lifts : List Nat → Nat
  | [] => 1
  | r :: rs => (r + 1) * lifts rs

/-! ### Lead 1. A power chain's overhead is the circle operation of its stages, in any order. -/
/-- The run of lifts is the product of its factors (page 0.1). -/
theorem lifts_eq_prodL (rs : List Nat) : lifts rs = prodL (rs.map fun r => r + 1) :=
  Moves.list_product_eq_prodL lifts _ rfl (fun _ _ => rfl) rs

theorem foldCirc_lift_nat (rs : List Nat) : foldCirc rs + 1 = lifts rs := by
  rw [lifts_eq_prodL, Nat.add_comm, slope_of_circ_aggregate_equal_product_of_slopes]; exact congrArg prodL (List.map_congr_left fun r _ => Nat.add_comm 1 r)

theorem lifts_append (xs ys : List Nat) : lifts (xs ++ ys) = lifts xs * lifts ys := by
  simp only [lifts_eq_prodL, List.map_append]; exact Moves.prodL_append _ _

/-- Swapping two neighbouring stages never changes the total: blame by position is not physical. -/
theorem foldCirc_swap (xs ys : List Nat) (a b : Nat) :
    foldCirc (xs ++ a :: b :: ys) = foldCirc (xs ++ b :: a :: ys) := by
  have h : lifts (xs ++ a :: b :: ys) = lifts (xs ++ b :: a :: ys) := by
    rw [lifts_append, lifts_append]; simp only [lifts]; constructive_ring
  have h1 := foldCirc_lift_nat (xs ++ a :: b :: ys)
  have h2 := foldCirc_lift_nat (xs ++ b :: a :: ys)
  constructive_linarith

/-- Splitting the foldCirc at the IT meter: (outside ◯ inside) is the whole foldCirc (TUE = PUE·ITUE). -/
theorem foldCirc_split (xs ys : List Nat) : foldCirc (xs ++ ys) = circ (foldCirc xs) (foldCirc ys) := by
  have h := foldCirc_lift_nat (xs ++ ys)
  rw [lifts_append, ← foldCirc_lift_nat xs, ← foldCirc_lift_nat ys, ← circ_add_one] at h
  constructive_linarith

/-- Position independence: scaling one stage's factor scales the facility total by the same
    amount, wherever that stage sits. -/
theorem scale_anywhere (xs ys : List Nat) (f k : Nat) :
    lifts xs * (f * k) * lifts ys = k * (lifts xs * f * lifts ys) := by constructive_ring

/-! ### Lead 2. PUE overhead = electrical ◯ cooling. The corner p*c is cooling the losses. -/
theorem pue_corner (p c : Nat) : (1 + p) * (1 + c) = 1 + p + c + p * c := by
  rw [← slope_of_circ_equal_product_of_slopes, circ_def]; constructive_ring
/-- The additive breakdown PUE = 1 + PLF + CLF books the corner as cooling: CLF = c + p*c. -/
theorem additive_books_corner (it p c : Nat) :
    it * (1 + p) * (1 + c) = it + it * p + (it * c + it * p * c) := by constructive_ring
/-- One watt of electrical loss removed saves (1 + c) watts at the meter. -/
theorem loss_costs_one_plus_c (it L c : Nat) :
    (it + (L + 1)) * (1 + c) = (it + L) * (1 + c) + (1 + c) := by constructive_ring

/-! ### Lead 3. Paralleled units with loss a + c x² each (fixed + square; the proportional
    part does not depend on how the load is split, so it drops out).
    k units sharing load X lose  k*a + c*X²/k.  Multiply through by k(k+1) to stay whole. -/
/-- Exact gap: k(k+1)·[cost(k) − cost(k+1)] = c X² − k(k+1) a. -/
theorem unit_gap (k a c X : Int) :
    (k * k * (k + 1) * a + (k + 1) * c * X ^ 2) - (k * (k + 1) * (k + 1) * a + k * c * X ^ 2)
      = c * X ^ 2 - k * (k + 1) * a := by constructive_ring
/-- So add a unit exactly when X² passes (a/c)·k(k+1): the switch point is x*·√(k(k+1)),
    the geometric mean of k and k+1 in units of the sweet spot x* = √(a/c). -/
theorem add_unit_iff (k a c X : Int) :
    k * (k + 1) * (k + 1) * a + k * c * X ^ 2 < k * k * (k + 1) * a + (k + 1) * c * X ^ 2
      ↔ k * (k + 1) * a < c * X ^ 2 := by
  have h := unit_gap k a c X
  constructor <;> intro h' <;> constructive_linarith
/-- Equal sharing is best for a square loss: shifting d from one unit to the other costs 2d². -/
theorem equal_share (y d : Int) : (y + d) ^ 2 + (y - d) ^ 2 = 2 * y ^ 2 + 2 * d ^ 2 := by constructive_ring
/-- At the sweet spot the fixed loss equals the square loss (a = c x²); a numeric check of the
    k → k+1 = 1 → 2 switch with a = 2, c = 1: two units win for X² > 4, lose for X² < 4. -/
example : (1 * 2 * 2 * 2 + 1 * 1 * 3 ^ 2 : Int) < 1 * 1 * 2 * 2 + 2 * 1 * 3 ^ 2 := by decide
example : ¬ ((1 * 2 * 2 * 2 + 1 * 1 * 1 ^ 2 : Int) < 1 * 1 * 2 * 2 + 2 * 1 * 1 ^ 2) := by decide

/-! ### Lead 4. Fans: power ∝ flow³ (affinity law). The circle-operation cube. -/
/-- Layers 1, 3, 3, 1 of the fused cube (1+d)³ − 1 = 3d + 3d² + d³. -/
theorem cube_layers (d : Int) : (1 + d) ^ 3 = 1 + 3 * d + 3 * d ^ 2 + d ^ 3 := by constructive_ring
/-- k fans each moving q: k·q³·k² = (k·q)³, i.e. total power = Q³/k² for total flow Q = k q. -/
theorem spread (k q : Nat) : k * q ^ 3 * k ^ 2 = (k * q) ^ 3 := by constructive_ring
/-- N+1 fans at speed N versus N fans at speed N+1 (same total flow N(N+1)):
    power ratio N² : (N+1)², so running the spare always helps. -/
theorem spare_fan (N : Nat) :
    ((N + 1) * N ^ 3) * (N + 1) ^ 2 = (N * (N + 1) ^ 3) * N ^ 2 := by constructive_ring
theorem spare_fan_helps (N : Nat) (h : 0 < N) : (N + 1) * N ^ 3 < N * (N + 1) ^ 3 := by
  have h1 : N ^ 2 < (N + 1) ^ 2 := Nat.pow_lt_pow_left (by constructive_linarith) (by constructive_linarith)
  have : (N + 1) * N ^ 3 = (N * (N + 1)) * N ^ 2 := by constructive_ring
  have : N * (N + 1) ^ 3 = (N * (N + 1)) * (N + 1) ^ 2 := by constructive_ring
  have hp : 0 < N * (N + 1) := Nat.mul_pos h (by constructive_linarith)
  rw [‹(N + 1) * N ^ 3 = _›, ‹N * (N + 1) ^ 3 = _›]
  exact Nat.mul_lt_mul_of_pos_left h1 hp

/-! ### Stacking savings: kept fractions multiply, so savings compose by the circle operation of the
    (negative) odds; in whole numbers, keep k1 of K and k2 of K: kept = k1*k2 of K². -/
theorem stack (K s1 s2 : Int) :
    (K - s1) * (K - s2) = K * K - (s1 * K + s2 * K - s1 * s2) := by constructive_ring

end DataCenterFused
