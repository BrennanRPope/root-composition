/-
  Information theory in Fused Hyperoperation Algebra
  ==================================================

  Companion page: ../index.html.  Numbers: ../checks.py.  Pictures: ../figures.py.

  STATUS: written for core Lean 4 only (no mathlib), no `sorry`, in the same
  style as the project's compiled files (core `Moves.Fraction`, `constructive_arith` for ring
  arithmetic, `OrderedFieldFacts.mul_nonneg` / `OrderedFieldFacts.mul_pos` for signs, `constructive_linarith_cases` for whole
  numbers).  NOT YET COMPILED: Lean is not installed in the workspace where
  this was written.  Every ring identity in this file was checked
  symbolically with sympy and every list lemma numerically (see ../checks.py
  and ../checks_output.txt).  Run `lean InfoFused.lean` to compile it.

  The idea: a small kit of fused lemmas (Part 0) proves a whole family of
  known information-theory laws (Parts 1 to 7).  The kit is

    K1  slope_of_circK_equal_product_of_slopes       1 + k·(a ◯[k] b) = (1 + k·a)(1 + k·b)
    K2  climb      1 + k·(a ◯[k] a ◯[k] … ◯[k] a) = (1 + k·a)ⁿ
    K3  circK_flip       (−a) ◯[k] (−b) = −(a ◯[−k] b)
    K4  linearize  any L with L(xy) = L(x) + L(y) turns ◯[k] into +
    K5  outer sum  Σᵢⱼ xᵢ·yⱼ = (Σ xᵢ)(Σ yⱼ)
    K6  outer log  Σᵢⱼ xᵢyⱼ·L(xᵢyⱼ) = (Σy)·Σ x·L(x) + (Σx)·Σ y·L(y)

  where a ◯[k] b = a + b + k·a·b.  The weight k says how the corner cell a·b of
  the circle-operation square (called mult-add square before 1.0) is counted.

  What Lean does NOT check here: anything that needs real numbers (log, real
  powers p^q, the binary entropy function h(p) and its monotonicity), limits,
  and the probability models themselves (that a channel is a transition matrix
  and a cascade is a matrix product).  Where a law needs log, the proof is
  stated for any L that turns products into sums, which log does.

  LIBRARY NOTE: copied from the finished information-theory file (Nov 25); the common kit now comes from FusedAlgebra.Lean_0_1__Base.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross

namespace InfoFused

open CircleOp

/-! ## 0. The common kit
  (the circle operation circK, its power wpow, the plain power pw, and the laws
  K1 slope_of_circK_equal_product_of_slopes = slope_of_circK_equal_product_of_slopes, scaling = circK_scale, K3 circK_flip = circK_flip, commutative,
  associative and identity come from FusedAlgebra.Lean_0_1__Base) -/


/-- K2, climb: the circle power climbs the cube. -/
theorem climb (k a : Moves.Fraction) (n : Nat) : 1 + k * wpow k a n = pw (1 + k * a) n :=
  (slope_of_circK_power_equal_power_of_slope k a n).trans (pw_eq_pow _ n).symm

/-- K4, linearize: any map that turns products into sums turns ◯[k] into +
    in the coordinate 1 + k·a.  Taking L = log gives log(1 + k·a). -/
theorem linearize {G : Type} [Add G] (L : Moves.Fraction → G) (hL : ∀ x y, L (x * y) = L x + L y)
    (k a b : Moves.Fraction) : L (1 + k * circK k a b) = L (1 + k * a) + L (1 + k * b) := by
  rw [slope_of_circK_equal_product_of_slopes, hL]

/-! ### Sums over a product of two lists (the joint distribution) -/

def lsum : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | x :: xs => x + lsum xs

/-- `lsum` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem lsum_eq_aggregate (l : List Moves.Fraction) : lsum l = (CircleOp.chain 0 l).aggregate :=
  (Moves.list_sum_eq_aggregate lsum (fun x => x) rfl (fun _ _ => rfl) l).trans (by rw [List.map_id'])

/-- All products xᵢ·yⱼ, row by row: the cells of the outer-product grid. -/
def outer : List Moves.Fraction → List Moves.Fraction → List Moves.Fraction
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => x * y) ++ outer xs ys

theorem lsum_append (xs ys : List Moves.Fraction) : lsum (xs ++ ys) = lsum xs + lsum ys := by
  simp only [lsum_eq_aggregate]; exact Moves.aggregate_zero_append xs ys

theorem lsum_map (x : Moves.Fraction) (ys : List Moves.Fraction) : lsum (ys.map (fun y => x * y)) = x * lsum ys := by
  rw [lsum_eq_aggregate, lsum_eq_aggregate, aggregate_zero_eq_sumL, aggregate_zero_eq_sumL, Moves.sumL_map_mul x (fun y => y), List.map_id']

/-- K5, outer sum: the grid's total is the product of the two edges. -/
theorem outer_sum (xs ys : List Moves.Fraction) : lsum (outer xs ys) = lsum xs * lsum ys := by
  rw [Moves.list_sum_eq_aggregate (fun xs => lsum (outer xs ys)) (fun x => x * lsum ys) rfl (fun x xs => by rw [outer, lsum_append, lsum_map]) xs,
    aggregate_zero_eq_sumL, Moves.sumL_map_mul_right (fun x => x), List.map_id', lsum_eq_aggregate xs, aggregate_zero_eq_sumL]

/-- Σ x·L(x): Shannon's sum with L in place of log (it is −H when L = log). -/
def shan (L : Moves.Fraction → Moves.Fraction) : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | x :: xs => x * L x + shan L xs

/-- `shan` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem shan_eq_aggregate (L : Moves.Fraction → Moves.Fraction) (l : List Moves.Fraction) : shan L l = (CircleOp.chain 0 (l.map (fun x => x * L x))).aggregate :=
  Moves.list_sum_eq_aggregate (shan L) _ rfl (fun _ _ => rfl) l

theorem shan_append (L : Moves.Fraction → Moves.Fraction) (xs ys : List Moves.Fraction) :
    shan L (xs ++ ys) = shan L xs + shan L ys := by
  simp only [shan_eq_aggregate, List.map_append]; exact Moves.aggregate_zero_append _ _

theorem shan_map (L : Moves.Fraction → Moves.Fraction) (hL : ∀ x y, L (x * y) = L x + L y) (x : Moves.Fraction) (ys : List Moves.Fraction) :
    shan L (ys.map (fun y => x * y)) = x * lsum ys * L x + x * shan L ys := by
  rw [shan_eq_aggregate, List.map_map]
  exact (Moves.list_sum_eq_aggregate (fun ys => x * lsum ys * L x + x * shan L ys) (fun y => x * y * L (x * y))
    (by simp only [shan, lsum]; constructive_ring) (fun y ys => by simp only [shan, lsum]; rw [hL]; constructive_ring) ys).symm

/-- K6, outer log. -/
theorem outer_shan (L : Moves.Fraction → Moves.Fraction) (hL : ∀ x y, L (x * y) = L x + L y) (xs ys : List Moves.Fraction) :
    shan L (outer xs ys) = lsum ys * shan L xs + lsum xs * shan L ys :=
  (Moves.list_sum_eq_aggregate (fun xs => shan L (outer xs ys)) (fun x => shan L (ys.map fun y => x * y)) rfl
    (fun x xs => by rw [outer, shan_append]) xs).trans
    (Moves.list_sum_eq_aggregate (fun xs => lsum ys * shan L xs + lsum xs * shan L ys) _
      (by simp only [shan, lsum]; constructive_ring) (fun x xs => by simp only [shan, lsum]; rw [shan_map L hL]; constructive_ring) xs).symm

/-! ## 1. Failure chances: the k = −1 rule -/

/-- Union rule for independent events: P(A or B) = p + q − pq = p ◯[−1] q. -/
theorem union_rule (p q : Moves.Fraction) : circK (-1) p q = 1 - (1 - p) * (1 - q) := circK_either p q

/-- Survival multiplies (K1 at k = −1). -/
theorem survival (p q : Moves.Fraction) : 1 - circK (-1) p q = (1 - p) * (1 - q) := by
  have h := slope_of_circK_equal_product_of_slopes (-1) p q; constructive_linarith

/-- The k = −1 rule is the circle operation read on the negatives (K3). -/
theorem union_is_flipped_circ (p q : Moves.Fraction) : circK (-1) p q = -(circ (-p) (-q)) :=
  circK_neg_one_mirror p q

/-- Inclusion–exclusion for three independent events falls out of associativity:
    the signed corners of the circle-operation cube. -/
theorem incl_excl3 (p q r : Moves.Fraction) :
    circK (-1) (circK (-1) p q) r = p + q + r - p*q - p*r - q*r + p*q*r := by
  rw [circK_assoc, ← Moves.Borrowed.aggregate_three, Moves.Borrowed.groupBy_three]; constructive_ring

/-- A series system of n parts, each failing with chance p, fails with chance 1 − (1 − p)ⁿ (K2). -/
theorem series_system (p : Moves.Fraction) (n : Nat) : wpow (-1) p n = 1 - pw (1 - p) n := by
  have h := climb (-1) p n
  have e : (1 : Moves.Fraction) + -1 * p = 1 - p := by constructive_ring
  rw [e] at h; constructive_linarith

/-- Survival multiplies, so cumulative hazard −log(1 − p) adds (K4). -/
theorem hazards_add (L : Moves.Fraction → Moves.Fraction) (hL : ∀ x y, L (x * y) = L x + L y) (p q : Moves.Fraction) :
    L (1 - circK (-1) p q) = L (1 - p) + L (1 - q) := by
  rw [survival, hL]

/-- Adding an independent part never lowers the chance of a failure. -/
theorem union_grows (p q : Moves.Fraction) (hp : p ≤ 1) (hq : 0 ≤ q) : p ≤ circK (-1) p q := by
  have h := OrderedFieldFacts.mul_nonneg hq (show (0 : Moves.Fraction) ≤ 1 - p by constructive_linarith)
  unfold circK; constructive_linarith

/-! ## 2. Entropy -/

-- `hartley` (Hartley): same statement as `InfoFused.parallel_capacity`, kept there (one proof per fact, Dec 17, 2026).

/-- Shannon additivity for independent sources, H(X,Y) = H(X) + H(Y),
    proved for any L with L(xy) = L(x) + L(y) and both distributions summing to 1.
    Vacuous as stated (Dec 8, 2026 review): x = 0 in hL gives L 0 = L 0 + L y, so L is 0 everywhere.
    A usable version asks L(xy) = L(x) + L(y) only for nonzero x and y; not yet restated (that needs a Lean build). -/
theorem shannon_additive (L : Moves.Fraction → Moves.Fraction) (hL : ∀ x y, L (x * y) = L x + L y)
    (ps rs : List Moves.Fraction) (hp : lsum ps = 1) (hr : lsum rs = 1) :
    shan L (outer ps rs) = shan L ps + shan L rs := by
  rw [outer_shan L hL, hp, hr]; constructive_ring

/-- The joint distribution of independent sources is a distribution (K5). -/
theorem joint_sums_to_one (ps rs : List Moves.Fraction) (hp : lsum ps = 1) (hr : lsum rs = 1) :
    lsum (outer ps rs) = 1 := by
  rw [outer_sum, hp, hr]; constructive_ring

-- `power_sums_multiply` (Power sums multiply): same statement as `InfoFused.outer_sum`, kept there (one proof per fact, Dec 17, 2026).

/-- Tsallis pseudo-additivity, S_q(A,B) = S_A + S_B + (1 − q)·S_A·S_B.
    With k = 1 − q, Tsallis entropy is S = (P − 1)/k where P is the power sum.
    Stated with the k cleared: if k·S_A = P − 1, k·S_B = R − 1 and
    k·S_AB = P·R − 1, then k·S_AB = k·(S_A ◯[k] S_B). -/
theorem tsallis (k P R SA SB SAB : Moves.Fraction) (hA : k * SA = P - 1) (hB : k * SB = R - 1)
    (hAB : k * SAB = P * R - 1) : k * SAB = k * circK k SA SB := by
  have h := slope_of_circK_equal_product_of_slopes k SA SB
  rw [hA, hB] at h
  constructive_linarith

/-- Rényi additivity: Rényi entropy is L(1 + k·S)/k, so it adds where Tsallis
    combines by the circle operation (K1 + K4).  Stated with the 1/k cleared. -/
theorem renyi_additive (L : Moves.Fraction → Moves.Fraction) (hL : ∀ x y, L (x * y) = L x + L y)
    (k SA SB : Moves.Fraction) : L (1 + k * circK k SA SB) = L (1 + k * SA) + L (1 + k * SB) :=
  linearize L hL k SA SB

/-- Landmark q = 2 (k = −1): Gini–Simpson G = 1 − Σp² is the chance two draws differ.
    Collision sums multiply, so G composes by the union rule:
    "the pair differs" = "A differs or B differs". -/
theorem gini_simpson (QA QB : Moves.Fraction) : 1 - QA * QB = circK (-1) (1 - QA) (1 - QB) :=
  (circK_neg_one_one_sub QA QB).symm

-- `support_count` (Landmark q = 0 (k = 1)): same statement as `ThermoFused.partition_square`, kept there (one proof per fact, Dec 17, 2026).

/-- Landmark q = 1 (k = 0): Shannon, plain addition. -/
theorem shannon_weight (a b : Moves.Fraction) : circK 0 a b = a + b := by unfold circK; constructive_ring

/-- Rung 2: for N equally likely outcomes and k = 1 − q a whole number m,
    1 + k·S = Nᵐ, so k·S is the fused power (N − 1)^◯m (K2 with k = 1). -/
theorem uniform_tsallis_is_fused_power (N : Moves.Fraction) (m : Nat) : wpow 1 (N - 1) m = pw N m - 1 := by
  have h := climb 1 (N - 1) m
  have e : (1 : Moves.Fraction) + 1 * (N - 1) = N := by constructive_ring
  have e2 : (1 : Moves.Fraction) * wpow 1 (N - 1) m = wpow 1 (N - 1) m := by constructive_ring
  rw [e, e2] at h; constructive_linarith

/-! ## 3. Compression -/

-- `kraft_slack`: same statement as `InfoFused.gini_simpson`, kept there (one proof per fact, Dec 17, 2026).

/-- The concatenated code still satisfies Kraft. -/
theorem kraft_product (KA KB : Moves.Fraction) (h0 : 0 ≤ KA) (hA : KA ≤ 1) (hB : KB ≤ 1) : KA * KB ≤ 1 := by
  have h := OrderedFieldFacts.mul_nonneg h0 (show (0 : Moves.Fraction) ≤ 1 - KB by constructive_linarith)
  constructive_linarith

-- `campbell` (Campbell's exponential cost): same statement as `ThermoFused.partition_square`, kept there (one proof per fact, Dec 17, 2026).

-- `lengths_add` (Expected length adds for concatenated codes (the k = 0 shadow of Campbell)): same statement as `InfoFused.shannon_weight`, kept there (one proof per fact, Dec 17, 2026).

/-! ## 4. Channels: the alphabet ladder k = −(1 + c) -/

/-- Binary symmetric channel cascade: the off-diagonal entry of the product of
    [[1−p, p],[p, 1−p]] and [[1−q, q],[q, 1−q]] is p ◯[−2] q. -/
theorem bsc_cascade (p q : Moves.Fraction) : (1 - p) * q + p * (1 - q) = circK (-2) p q := by
  unfold circK; constructive_ring

theorem bsc_cascade_diag (p q : Moves.Fraction) : (1 - p) * (1 - q) + p * q = 1 - circK (-2) p q := by
  unfold circK; constructive_ring

/-- Polarization 1 − 2p multiplies along a cascade (K1 at k = −2). -/
theorem bsc_polarization (p q : Moves.Fraction) : 1 - 2 * circK (-2) p q = (1 - 2 * p) * (1 - 2 * q) := by
  have h := slope_of_circK_equal_product_of_slopes (-2) p q; constructive_linarith

/-- Matsui's piling-up lemma: biases ε = 1/2 − p combine as 2·ε₁·ε₂. -/
theorem piling_up (p q : Moves.Fraction) : 1/2 - circK (-2) p q = 2 * (1/2 - p) * (1/2 - q) := by
  unfold circK; constructive_linarith

/-- n identical flips: 1 − 2·P(odd) = (1 − 2p)ⁿ (K2). -/
theorem n_flips (p : Moves.Fraction) (n : Nat) : 1 - 2 * wpow (-2) p n = pw (1 - 2 * p) n := by
  have h := climb (-2) p n
  have e : (1 : Moves.Fraction) + -2 * p = 1 - 2 * p := by constructive_ring
  rw [e] at h; constructive_linarith

/-- The q-ary symmetric channel.  An error moves a symbol to one of the other
    letters at random; a second error lands back on the right letter with chance
    c = 1/(alphabet − 1).  Right after two hops: both right, or wrong then sent
    back.  The error composes with weight k = −(1 + c). -/
theorem qary_cascade (e1 e2 c : Moves.Fraction) :
    1 - ((1 - e1) * (1 - e2) + c * e1 * e2) = circK (-(1 + c)) e1 e2 := by
  unfold circK; constructive_ring

/-- c = 0, letters never cancel (huge alphabet, or erasures): the union rule. -/
theorem ladder_never_cancel (e1 e2 : Moves.Fraction) : circK (-(1 + 0)) e1 e2 = circK (-1) e1 e2 := by
  unfold circK; constructive_ring
/-- c = 1, two letters: a second circK_flip always undoes the first. -/
theorem ladder_binary (e1 e2 : Moves.Fraction) : circK (-(1 + 1)) e1 e2 = circK (-2) e1 e2 := by
  unfold circK; constructive_ring
/-- c = 1/3, four letters: the depolarizing qubit channel's −4/3. -/
theorem ladder_four (e1 e2 : Moves.Fraction) : circK (-(1 + 1/3)) e1 e2 = circK (-4/3) e1 e2 := by
  unfold circK; constructive_linarith

-- `bec_capacity` (Binary erasure channel): same statement as `InfoFused.survival`, kept there (one proof per fact, Dec 17, 2026).

/-! ## 5. Data processing: a cascade is never better than its worst link -/

/-- BEC: capacity of the cascade ≤ capacity of each link. -/
theorem bec_dpi (C1 C2 : Moves.Fraction) (h1 : 0 ≤ C1) (h2 : C2 ≤ 1) : C1 * C2 ≤ C1 := by
  have h := OrderedFieldFacts.mul_nonneg h1 (show (0 : Moves.Fraction) ≤ 1 - C2 by constructive_linarith)
  constructive_linarith

/-- BSC (crossovers taken ≤ 1/2): the cascade's crossover is at least each link's. -/
theorem bsc_dpi (p q : Moves.Fraction) (hp : p ≤ 1/2) (hq : 0 ≤ q) : p ≤ circK (-2) p q := by
  have h := OrderedFieldFacts.mul_nonneg hq (show (0 : Moves.Fraction) ≤ 1 - 2 * p by constructive_linarith)
  unfold circK; constructive_linarith

/-- …and still ≤ 1/2, so it stays on the side where capacity 1 − h(p) falls as p
    rises.  (That monotonicity is real analysis and is not checked here.) -/
theorem bsc_stays_below_half (p q : Moves.Fraction) (hp : p ≤ 1/2) (hq : q ≤ 1/2) :
    circK (-2) p q ≤ 1/2 := by
  have h := OrderedFieldFacts.mul_nonneg (show (0 : Moves.Fraction) ≤ 1/2 - p by constructive_linarith) (show (0 : Moves.Fraction) ≤ 1/2 - q by constructive_linarith)
  have e := piling_up p q
  constructive_linarith

/-- Strong data processing: the contraction coefficient (1 − 2p)² multiplies. -/
theorem sdpi_multiplies (p q : Moves.Fraction) :
    (1 - 2 * circK (-2) p q) * (1 - 2 * circK (-2) p q)
      = ((1 - 2 * p) * (1 - 2 * p)) * ((1 - 2 * q) * (1 - 2 * q)) := by
  rw [bsc_polarization]; constructive_ring

/-- Parallel channels: distinguishable messages multiply, capacities add (Hartley). -/
theorem parallel_capacity (C1 C2 : Nat) : pw (2 : Moves.Fraction) (C1 + C2) = pw (2 : Moves.Fraction) C1 * pw (2 : Moves.Fraction) C2 := pw_add 2 C1 C2

/-! ## 6. Error-correcting codes -/

/-- Parity of three noisy bits: the odd layers of the circle-operation cube (1·3·3·1). -/
theorem parity3 (p : Moves.Fraction) : wpow (-2) p 3 = 3 * p * (1 - p) * (1 - p) + p * p * p := by
  rw [show wpow (-2) p 3 = circK (-2) (circK (-2) (circK (-2) 0 p) p) p from rfl]
  unfold circK; constructive_ring

/-- Every corner of the cube {0,1}ⁿ: (1 + 1)ⁿ − 1 nonempty corners (K2 at k = 1, a = 1). -/
theorem cube_corners (n : Nat) : wpow 1 1 n = pw (2 : Moves.Fraction) n - 1 := by
  have h := uniform_tsallis_is_fused_power 2 n
  have e : (2 : Moves.Fraction) - 1 = 1 := by constructive_ring
  rw [e] at h; exact h

/-- Hamming codes are perfect: with n = m + r and n + 1 = 2ʳ, the 2ᵐ balls of
    radius 1 (a corner plus its n neighbours: layers 0 and 1) tile the n-cube. -/
theorem hamming_perfect (r m : Nat) (h : m + r + 1 = 2 ^ r) :
    2 ^ m * (1 + (m + r)) = 2 ^ (m + r) := by
  rw [show 1 + (m + r) = 2 ^ r by constructive_linarith, ← Nat.pow_add]

/-! ## 7. Decoding: belief propagation is the circle operation in two coordinates

  A bit's belief: chance p of a 1, odds o = (1−p)/p, ρ = 1 − 2p = tanh(LLR/2).
  Check node (parity of two independent bits): ρ multiplies, −2p combines by the circle operation.
  Variable node (two independent looks at one bit): odds multiply, o − 1 combines by the circle operation,
  and in ρ that is Einstein's velocity addition (ρ₁ + ρ₂)/(1 + ρ₁ρ₂).
-/

/-- Check node: −2·(p ◯[−2] q) = (−2p) ◯ (−2q), the plain circle operation. -/
theorem check_node (p q : Moves.Fraction) : -2 * circK (-2) p q = circ (-2 * p) (-2 * q) :=
  circK_scale (-2) p q

-- `variable_node` (Variable node): same statement as `ThermoFused.partition_square`, kept there (one proof per fact, Dec 17, 2026).

/-- Odds product in ρ coordinates (ρ = (o−1)/(o+1)), with denominators cleared:
    numerator and denominator of the velocity sum. -/
theorem odds_to_velocity (o1 o2 : Moves.Fraction) :
    (o1 - 1) * (o2 + 1) + (o2 - 1) * (o1 + 1) = 2 * (o1 * o2 - 1) ∧
    (o1 + 1) * (o2 + 1) + (o1 - 1) * (o2 - 1) = 2 * (o1 * o2 + 1) := by
  constructor <;> constructive_ring

/-- Velocity addition lifts to the circle operation on both corners:
    (1 + ab) + (a + b) = (1 + a)(1 + b) and (1 + ab) − (a + b) = (1 − a)(1 − b),
    so (1 + v)/(1 − v), the odds, multiplies. -/
theorem velocity_corners (a b : Moves.Fraction) :
    (1 + a * b) + (a + b) = (1 + a) * (1 + b) ∧ (1 + a * b) - (a + b) = (1 - a) * (1 - b) := by
  constructor <;> constructive_ring

/-- Velocity addition on (numerator, denominator) pairs: the product on dials 0 and −1, with the denominator as the plain part (page 0.1.9). -/
def vadd (x y : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction :=
  (.ofPair x.swap * .ofPair y.swap : CircleOp.QuadraticNumber (0 : Moves.Fraction) (-1)).toPair.swap

/-- The sum, part by part. -/
theorem vadd_eq_mk (x y : Moves.Fraction × Moves.Fraction) : vadd x y = (x.1 * y.2 + y.1 * x.2, x.2 * y.2 + x.1 * y.1) := by
  simp only [vadd, CircleOp.QuadraticNumber.toPair_ofPair_mul_ofPair, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor <;> constructive_ring

/-- Velocity addition is associative. -/
theorem vadd_assoc (x y z : Moves.Fraction × Moves.Fraction) : vadd (vadd x y) z = vadd x (vadd y z) :=
  congrArg (fun w : CircleOp.QuadraticNumber (0 : Moves.Fraction) (-1) => w.toPair.swap) (CircleOp.QuadraticNumber.mul_assoc (.ofPair x.swap) (.ofPair y.swap) (.ofPair z.swap))

end InfoFused
