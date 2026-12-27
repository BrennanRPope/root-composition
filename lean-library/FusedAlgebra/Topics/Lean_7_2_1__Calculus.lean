/-
  FusedAlgebra.Topics.Lean_7_2_1__Calculus: calculus from the circle operation (called mult-add before 1.0) (the exact, discrete part)
  ==============================================================================

  Core Lean 4.37, no mathlib, no `sorry`. Imports the shared base.

  The picture. A quantity that grows step by step, f(k+1) = f(k) ◯ d(k), has
  circle-operation slope d(k). Through the lift x ↦ 1 + x every step multiplies a box
  by (1 + d(k)). Then:

  * Fundamental theorem: the steps combined by the circle operation give back the whole climb
    (`ftc`, `mint_lift`): the box after n steps is the product of the steps.
  * Straight lines are exponentials: a constant circle-operation slope a gives the
    circle power a^(◯n) = (1 + a)^n − 1 (`mint_const`).
  * Product rule: for the circle operation it is just the sum rule (`product_rule_step`,
    `mint_circ`). Its shadow in ordinary differences is Leibniz's rule
    with the corner square kept (`leibniz_corner`). Calculus is what is left
    when the corner is dropped.
  * Step size = corner weight: with steps of size h, relative rates combine
    by the circle operation p ◯[h] q = p + q + h·p·q (`rate_product`). This is
    the ⊕ of time-scale calculus (Hilger 1988, Bohner–Peterson 2001), and
    h = 0 gives plain addition, the ordinary derivative.
  * Chain rule for blocks: m steps at a time, n times, is a power of a power
    (`mpow_mul`, `mint_add`): the rung above the circle operation.
  * Newton's forward formula: f(n) = Σₖ layer(n,k) · Δᵏf(0), the n-th
    differences weighed by the cube's layers (`newton`). Shrinking the step
    turns the layers into xᵏ/k!, which is Taylor's series (not in Lean:
    it needs limits).
  * Circle-operation input steps: x ◯ h − x = h(1 + x), so stepping the input by
    the circle operation gives Jackson's q-derivative with q = 1 + h (`jackson_gap`).

  Limits (h → 0) are not in core Lean; everything here is exact.

  LIBRARY NOTE: copied from calculus/lean/FusedCalculus.lean (Nov 25) as Topics/Lean_7_2_1__Calculus.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

namespace CircleOp.Calculus

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Circle-operation integral and the fundamental theorem (any commutative semiring) -/

section Semiring
variable {R : Type} [CommSemiring R]

/-- The circle-operation integral: the steps d 0, d 1, …, d (n−1), combined by the circle operation. -/
def mint (d : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => circ (mint d n) (d n)

/-- The product of the lifted steps (1 + d 0)(1 + d 1)⋯(1 + d (n−1)). -/
def liftProd (d : Nat → R) : Nat → R
  | 0 => 1
  | n + 1 => liftProd d n * (1 + d n)

/-- Under the lift the circle-operation integral is a product integral. -/
theorem mint_lift (d : Nat → R) (n : Nat) : 1 + mint d n = liftProd d n := by
  have s := slope_of_circK_aggregate_equal_product_of_slopes 1 ((List.range n).map d)
  rw [← Moves.running_fold_eq_aggregate (mint d) d rfl (fun _ => (circK_one _ _).symm) n, List.map_map, Lean.Grind.Semiring.one_mul] at s
  rw [s, Moves.running_product_eq_prodL (liftProd d) (fun i => 1 + d i) rfl (fun _ => rfl) n]
  exact congrArg prodL (List.map_congr_left fun i _ => congrArg (1 + ·) (Lean.Grind.Semiring.one_mul (d i)))

/-- Fundamental theorem, part 1: the last step of the integral is the integrand. -/
theorem ftc_step (d : Nat → R) (n : Nat) : mint d (n + 1) = circ (mint d n) (d n) := rfl

/-- The integral is the aggregate of its steps on dial 1. -/
theorem mint_eq_aggregate (d : Nat → R) : ∀ n, mint d n = (chain 1 ((List.range n).map d)).aggregate :=
  Moves.running_fold_eq_aggregate (mint d) d rfl fun _ => (circK_one _ _).symm

/-- Fundamental theorem, part 2: a path whose circle-operation steps are d ends at
    its start ◯ the integral of d. Collapse (page 9.2.5.9) on dial 1. -/
theorem ftc (f d : Nat → R) (h : ∀ k, f (k + 1) = circ (f k) (d k)) (n : Nat) :
    f n = circ (f 0) (mint d n) := by
  rw [mint_eq_aggregate, ← circK_one, circK_comm]
  exact (Moves.yield_end_equal_start_composed_with_aggregate_of_steps 1 d f n fun i _ => by
    rw [circK_comm, circK_one, ← h]).symm

/-- The same in box form: the end box is the start box times every step. -/
theorem ftc_box (f d : Nat → R) (h : ∀ k, f (k + 1) = circ (f k) (d k)) (n : Nat) :
    1 + f n = (1 + f 0) * liftProd d n := by
  rw [ftc f d h n, slope_of_circ_equal_product_of_slopes, mint_lift]

/-- Straight lines are exponentials: constant circle-operation slope a gives a^(◯n). -/
theorem mint_const (a : R) (n : Nat) : mint (fun _ => a) n = mpow a n :=
  (mint_eq_aggregate _ n).trans (Moves.running_fold_eq_aggregate (mpow a) _ rfl (fun _ => (circK_one _ _).symm) n).symm

/-- The integral over two intervals joins by the circle operation. -/
theorem mint_add (d : Nat → R) (a b : Nat) :
    mint d (a + b) = circ (mint d a) (mint (fun j => d (a + j)) b) := by
  rw [mint_eq_aggregate, mint_eq_aggregate, mint_eq_aggregate, List.range_add, List.map_append, List.map_map,
    Moves.Borrowed.aggregate_append, circK_one]; rfl

/-- Product rule = sum rule: if f steps by d and g steps by e, then f ◯ g
    steps by d ◯ e. -/
theorem product_rule_step (f g d e : Nat → R)
    (hf : ∀ k, f (k + 1) = circ (f k) (d k))
    (hg : ∀ k, g (k + 1) = circ (g k) (e k)) (k : Nat) :
    circ (f (k + 1)) (g (k + 1)) = circ (circ (f k) (g k)) (circ (d k) (e k)) := by
  rw [hf, hg]; simp only [← circK_one]; constructive_ac

/-- The integral of d ◯ e is the integral of d ◯ the integral of e. -/
theorem mint_circ (d e : Nat → R) (n : Nat) :
    mint (fun k => circ (d k) (e k)) n = circ (mint d n) (mint e n) := by
  simp only [mint_eq_aggregate, ← circK_one]; exact (Moves.LevelSets.aggregate_map_compose (op := circK 1) (e := 0) _ d e).symm

/-- Chain rule for blocks: n blocks of m equal steps is a power of a power. -/
theorem mpow_mul (a : R) (m n : Nat) : mpow a (m * n) = mpow (mpow a m) n := by
  simp only [← wpow_one]; exact Moves.wpow_mul_copies 1 a m n

/-! ### Step size as corner weight (time-scale calculus) -/

/-- If F grows by the factor (1 + h·p) over a step of size h and G by
    (1 + h·q), then F·G grows by (1 + h·(p ◯[h] q)): relative rates combine by
    the circle operation with weight h. This is time-scale ⊕. -/
theorem rate_product (h p q F G F' G' : R)
    (hF : F' = F * (1 + h * p)) (hG : G' = G * (1 + h * q)) :
    F' * G' = (F * G) * (1 + h * circK h p q) := by
  rw [hF, hG, slope_of_circK_equal_product_of_slopes]; constructive_ring

-- `rate_product_limit` (Weight 0 (step size 0) is ordinary calculus): same statement as `CircleOp.circK_weight_zero`, kept there (one proof per fact, Dec 17, 2026).

-- `ts_exp` (The time-scale exponential after n steps): same statement as `CircleOp.slope_of_circK_power_equal_power_of_slope`, kept there (one proof per fact, Dec 17, 2026).

/-- e_p · e_q = e_(p ◯[h] q): the exponential turns the circle operation with dial k into ×. -/
theorem ts_exp_mul (h p q : R) (n : Nat) :
    (1 + h * wpow h p n) * (1 + h * wpow h q n) = 1 + h * wpow h (circK h p q) n := by
  rw [CircleOp.slope_of_circK_power_equal_power_of_slope, CircleOp.slope_of_circK_power_equal_power_of_slope, CircleOp.slope_of_circK_power_equal_power_of_slope, ← OrderedFieldFacts.mul_pow, slope_of_circK_equal_product_of_slopes]

end Semiring

/-! ## 2. Ordinary differences seen through the circle operation (commutative rings) -/

section Ring
variable {R : Type} [CommRing R]

/-- The ordinary forward difference. -/
def diff (f : Nat → R) (k : Nat) : R := f (k + 1) - f k

/-- Ordinary slope = height × circle-operation slope (the log-derivative rule f' = (1 + f)·r). -/
theorem step_iff (f d : Nat → R) (k : Nat) :
    f (k + 1) = circ (f k) (d k) ↔ diff f k = (1 + f k) * d k := by
  have e : circ (f k) (d k) = (1 + f k) * d k + f k := by
    rw [← circK_one, show circK 1 (f k) (d k) = (1 + 1 * f k) * d k + f k from Moves.compose_apply 1 _ _]; constructive_ring
  rw [e]; unfold diff; constructor <;> intro h
  · rw [h]; constructive_ring
  · rw [← h]; constructive_ring

/-- Leibniz's rule with the corner kept: the box f·g grows by two strips
    and one corner square. -/
theorem leibniz_corner (f g : Nat → R) (k : Nat) :
    diff (fun j => f j * g j) k = diff f k * g k + f k * diff g k + diff f k * diff g k := by
  unfold diff; constructive_arith

/-- The ordinary difference of f ◯ g: two lifted strips and the corner. -/
theorem diff_circ (f g : Nat → R) (k : Nat) :
    diff (fun j => circ (f j) (g j)) k
      = diff f k * (1 + g k) + (1 + f k) * diff g k + diff f k * diff g k := by
  unfold diff circ; constructive_arith

/-- An exponential's slope is a times itself, exactly. -/
theorem diff_pow (a : R) (n : Nat) : diff (fun j => (1 + a) ^ j) n = a * (1 + a) ^ n := by
  show (1 + a) ^ (n + 1) - (1 + a) ^ n = a * (1 + a) ^ n
  rw [Semiring.pow_succ]; constructive_ring

/-- The additive fundamental theorem: differences telescope, Σ_{k < n} Δf(k) = f(n) − f(0). Read from the one
    proof of the telescope, `CircleOp.E.rsum_telescope`, with the sum `CircleOp.E.rsum`. -/
theorem ftc_add (f : Nat → R) (n : Nat) : E.rsum (diff f) n = f n - f 0 :=
  E.rsum_telescope f n

/-- Stepping the input by the circle operation moves it by h·(1 + x): the gap of
    Jackson's q-derivative with q = 1 + h, read in lifted coordinates. -/
theorem jackson_gap (x h : R) : circ x h - x = h * (1 + x) := by
  unfold circ; constructive_ring

end Ring

/-! ## 3. The way back (fields): circle-operation slope and its inverse -/

section Field
variable {K : Type} [Field K]

/-- The circle-operation slope of a step: (f(k+1) − f(k)) / (1 + f(k)). -/
def mslope (f : Nat → K) (k : Nat) : K := msub (f (k + 1)) (f k)

/-- Away from the wall, the circle-operation slope is the step: f(k) ◯ slope = f(k+1). -/
theorem mslope_step (f : Nat → K) (k : Nat) (h : 1 + f k ≠ 0) :
    circ (f k) (mslope f k) = f (k + 1) := by
  unfold mslope; rw [circ_comm]; exact msub_circ _ _ h

/-- Fundamental theorem with slopes read off: f(n) = f(0) ◯ ∫ mslope f. -/
theorem ftc_mslope (f : Nat → K) (h : ∀ k, 1 + f k ≠ 0) (n : Nat) :
    f n = circ (f 0) (mint (mslope f) n) :=
  ftc f (mslope f) (fun k => (mslope_step f k (h k)).symm) n

/-- Time-scale inverse ⊖p = −p/(1 + h·p): exists exactly off the wall. -/
theorem ts_inverse (h p : K) (hp : 1 + h * p ≠ 0) : circK h p (-p / (1 + h * p)) = 0 := by
  rw [← inverse_ofSlopeNeZero_eq_div h p hp]; exact InvertibleOnDial.comp_inverse _

end Field

/-! ## 4. Newton's forward formula: the cube's layers weigh the differences -/

section Newton

/-- k-th forward difference on Int. -/
def dif : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | k + 1, f => fun j => dif k f (j + 1) - dif k f j

/-- Shifting the input commutes with differencing. -/
theorem dif_shift (k : Nat) (f : Nat → Int) (j : Nat) :
    dif k (fun i => f (i + 1)) j = dif k f (j + 1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [dif]; rw [ih, ih]

/-- Each difference at 1 is the difference at 0 plus the next difference. -/
theorem dif_one (k : Nat) (f : Nat → Int) : dif k f 1 = dif k f 0 + dif (k + 1) f 0 := by
  simp only [dif]; constructive_ring

def isum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum g n + g n

/-- `isum` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem isum_eq_aggregate (g : Nat → Int) (n : Nat) : isum g n = (CircleOp.chain 0 ((List.range n).map g)).aggregate :=
  Moves.running_sum_eq_aggregate (isum g) _ rfl (fun _ => rfl) n

theorem isum_add (g h : Nat → Int) (m : Nat) :
    isum (fun k => g k + h k) m = isum g m + isum h m := by
  simp only [isum_eq_aggregate]; exact Moves.aggregate_zero_map_add _ g h

theorem isum_congr (g h : Nat → Int) (m : Nat) (e : ∀ k, g k = h k) : isum g m = isum h m := by
  have : g = h := funext e
  rw [this]

/-- Pascal inside a weighted sum: the (n+1)-cube's layers split into two n-cubes. -/
theorem pascal_sum (n : Nat) (x : Nat → Int) (m : Nat) :
    isum (fun k => (Cube.layer (n + 1) k : Int) * x k) (m + 1)
      = isum (fun k => (Cube.layer n k : Int) * x k) (m + 1)
        + isum (fun k => (Cube.layer n k : Int) * x (k + 1)) m := by
  induction m with
  | zero => simp only [isum, Cube.layer_zero_right]; constructive_linarith
  | succ m ih =>
    rw [isum, ih]
    simp only [isum, Cube.layer_succ_succ, Int.natCast_add]
    constructive_ring

/-- Newton's forward formula: f(n) = Σ_{k ≤ n} layer(n,k) · Δᵏf(0). -/
theorem newton (n : Nat) (f : Nat → Int) :
    f n = isum (fun k => (Cube.layer n k : Int) * dif k f 0) (n + 1) := by
  induction n generalizing f with
  | zero => simp only [isum, Cube.layer_zero_right, dif]; constructive_linarith_cases
  | succ n ih =>
    have h1 := ih (fun i => f (i + 1))
    rw [h1]
    rw [isum_congr _ (fun k => (Cube.layer n k : Int) * dif k f 0
          + (Cube.layer n k : Int) * dif (k + 1) f 0) (n + 1)
          (fun k => by rw [dif_shift, dif_one]; constructive_ring)]
    rw [isum_add, pascal_sum n (fun k => dif k f 0) (n + 1),
      isum.eq_2 (fun k => (Cube.layer n k : Int) * dif k f 0) (n + 1)]
    rw [Cube.layer_eq_zero n (n + 1) (by constructive_linarith)]
    simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]

/-- A worked check: the cubes 0, 1, 8, 27, … have third difference 6 and
    fourth difference 0, so Newton rebuilds n³ from the numbers 0, 1, 6, 6. -/
theorem cubes_example : dif 3 (fun j => (j : Int) ^ 3) 0 = 6 ∧ dif 4 (fun j => (j : Int) ^ 3) 0 = 0 := by
  decide

end Newton

end CircleOp.Calculus
