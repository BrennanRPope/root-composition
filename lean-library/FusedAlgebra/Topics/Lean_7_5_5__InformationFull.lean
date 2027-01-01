/-
  Information theory through the circle operation (called mult-add before 1.0): the full pass
  ==================================================

  Companion page: ../index.html.  Numbers: ../checks.py.
  Core Lean 4.37 only (no mathlib), no `sorry`.  Intended module path:
  FusedAlgebra/Topics/Lean_7_5_5__InformationFull.lean (imports Base and Topics.Lean_7_5_4__InformationTheory).

  Builds on InfoFused (union rule, Kraft, Campbell, BSC cascades, Tsallis via
  power sums) and adds:
  1. The q-logarithm and q-exponential as the dial's own log and exp
     (stated for whole-number weights, where core Lean has the powers).
  2. Tsallis entropy as the expectation of a q-surprise s with
     s(xy) = s(x) ◯ₖ s(y): the weighted outer-log lemma, which contains
     Shannon (k = 0) and Tsallis (any k) at once.
  3. The duality q ↔ 2 − q is the dial's sign flip; Sharma–Mittal entropies.
  4. Binary trees: grafting composes internal nodes by the circle operation; leaves are the lift.
  5. Any binary channel: the crossover sum a + b composes by the union rule.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_5_5__InformationFull.lean; two exact twins of InfoFused removed (see the LIBRARY comments).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_7_5_4__InformationTheory
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace InformationFull

open CircleOp
open InfoFused (lsum outer shan lsum_append lsum_map shan_append)

set_option linter.unusedSectionVars false

open scoped CircleOp

/-! # 1. The q-logarithm and q-exponential -/

/-- ln_q at whole-number weight k = m: (x^m − 1)/m. -/
def qlogN (m : Nat) (x : Moves.Fraction) : Moves.Fraction := (x ^ m - 1) / m

/-- The q-logarithm turns products into the dial with k = m. -/
theorem deformed_logarithm_of_product_equal_composition_of_deformed_logarithms (m : Nat) (hm : m ≠ 0) (x y : Moves.Fraction) :
    qlogN m (x * y) = circK (m : Moves.Fraction) (qlogN m x) (qlogN m y) := by
  have h : (m : Moves.Fraction) ≠ 0 := by
    intro e; exact hm (OrderedFieldFacts.natCast_inj.mp (e.trans Lean.Grind.Semiring.natCast_zero.symm))
  have s (z : Moves.Fraction) : 1 + (m : Moves.Fraction) * qlogN m z = z ^ m := by unfold qlogN; constructive_arith
  apply eq_circK_of_slope_eq_mul (OrderedFieldFacts.inv_mul_cancel _ h)
  rw [s, s, s, OrderedFieldFacts.mul_pow]

/-- Its lift is the plain power: 1 + m·ln(x) = x^m. -/
theorem qlogN_lift (m : Nat) (hm : m ≠ 0) (x : Moves.Fraction) : 1 + (m : Moves.Fraction) * qlogN m x = x ^ m := by
  unfold qlogN
  have h : (m : Moves.Fraction) ≠ 0 := by
    intro e; exact hm (OrderedFieldFacts.natCast_inj.mp (e.trans Lean.Grind.Semiring.natCast_zero.symm))
  constructive_arith

theorem qlogN_one (m : Nat) : qlogN m 1 = 0 := by
  unfold qlogN; rw [OrderedFieldFacts.one_pow]; constructive_linarith

/-- k = 1 (Tsallis q = 0): ln x = x − 1, the "count minus one". -/
theorem qlogN_one_weight (x : Moves.Fraction) : qlogN 1 x = x - 1 := by
  unfold qlogN; constructive_arith

/-- The q-exponential inverts it: if y^m = 1 + m·x then ln y = x. -/
theorem qlog_of_root (m : Nat) (hm : m ≠ 0) (x y : Moves.Fraction) (h : y ^ m = 1 + (m : Moves.Fraction) * x) :
    qlogN m y = x := by
  unfold qlogN
  have h' : (m : Moves.Fraction) ≠ 0 := by
    intro e; exact hm (OrderedFieldFacts.natCast_inj.mp (e.trans Lean.Grind.Semiring.natCast_zero.symm))
  rw [h]; constructive_arith

/-- k = −1 (Tsallis q = 2): ln x = 1 − 1/x, and it obeys the union rule. -/
theorem qlog_neg_one (x y : Moves.Fraction) (hx : x ≠ 0) (hy : y ≠ 0) :
    1 - 1 / (x * y) = circK (-1) (1 - 1 / x) (1 - 1 / y) := by
  rw [circK_neg_one_one_sub]
  have : x * y ≠ 0 := by constructive_arith
  constructive_arith

/-- The dual index 2 − q: weight −m, ln(x) = ((1/x)^m − 1)/(−m). -/
def qlogNeg (m : Nat) (x : Moves.Fraction) : Moves.Fraction := (x⁻¹ ^ m - 1) / (-(m : Moves.Fraction))

/-- Duality: ln_{2−q}(x) = −ln_q(1/x). -/
theorem qlog_dual (m : Nat) (x : Moves.Fraction) : qlogNeg m x = -(qlogN m x⁻¹) := by
  unfold qlogNeg qlogN
  by_cases hm : m = 0
  · subst hm
    have h0 : ((0 : Nat) : Moves.Fraction) = 0 := Lean.Grind.Semiring.natCast_zero
    have hn : -(0 : Moves.Fraction) = 0 := by constructive_ring
    rw [h0, hn]; simp only [OrderedFieldFacts.div_zero]; constructive_ring
  · have h1 : (m : Moves.Fraction) ≠ 0 := OrderedFieldFacts.natCast_ne_zero hm
    constructive_field

/-- The dual logarithm turns products into the dial with the opposite weight. -/
theorem qlogNeg_mul (m : Nat) (hm : m ≠ 0) (x y : Moves.Fraction) (hx : x ≠ 0) (hy : y ≠ 0) :
    qlogNeg m (x * y) = circK (-(m : Moves.Fraction)) (qlogNeg m x) (qlogNeg m y) := by
  rw [qlog_dual, qlog_dual, qlog_dual]
  have e : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by constructive_arith
  rw [e, deformed_logarithm_of_product_equal_composition_of_deformed_logarithms m hm, circK_flip, show - -(m : Moves.Fraction) = m by constructive_ring]

/-- The q-exponential at weight 1/n: (1 + x/n)^n. -/
def qexpN (n : Nat) (x : Moves.Fraction) : Moves.Fraction := (1 + x / n) ^ n

/-- It turns the dial into multiplication: e(x)·e(y) = e(x ◯_{1/n} y). -/
theorem qexpN_mul (n : Nat) (hn : n ≠ 0) (x y : Moves.Fraction) :
    qexpN n x * qexpN n y = qexpN n (circK (1 / (n : Moves.Fraction)) x y) := by
  have s (z : Moves.Fraction) : 1 + z / n = 1 + 1 / (n : Moves.Fraction) * z := by
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring
  unfold qexpN
  rw [← OrderedFieldFacts.mul_pow, s, s, s, slope_of_circK_equal_product_of_slopes]

/-- Compound interest: e_q(x) − 1 is n circle-operation steps of x/n (rung 2). -/
theorem qexp_climb (n : Nat) (x : Moves.Fraction) : qexpN n x - 1 = mpow (x / n) n := by
  unfold qexpN; rw [mpow_eq]

theorem qexpN_zero (n : Nat) : qexpN n 0 = 1 := by
  unfold qexpN
  have : (1 : Moves.Fraction) + 0 / n = 1 := by constructive_linarith
  rw [this, OrderedFieldFacts.one_pow]

/-! # 2. Tsallis entropy as an expectation: the weighted outer-log lemma -/

theorem shan_map_w (s : Moves.Fraction → Moves.Fraction) (k : Moves.Fraction) (hs : ∀ x y, s (x * y) = circK k (s x) (s y))
    (x : Moves.Fraction) (ys : List Moves.Fraction) :
    shan s (ys.map (fun y => x * y))
      = x * lsum ys * s x + x * shan s ys + k * (x * s x) * shan s ys := by
  rw [InfoFused.shan_eq_aggregate, List.map_map]
  exact (Moves.list_sum_eq_aggregate (fun ys => x * lsum ys * s x + x * shan s ys + k * (x * s x) * shan s ys) (fun y => x * y * s (x * y))
    (by simp only [shan, lsum]; constructive_ring) (fun y ys => by simp only [shan, lsum]; rw [hs]; unfold circK; constructive_ring) ys).symm

/-- For any surprise s that turns products into ◯[k], the joint "entropy" Σ p·s(p)
    of independent sources is
      (Σr)·S_A + (Σp)·S_B + k·S_A·S_B.
    k = 0 is the information page's outer-log lemma (Shannon); any k is Tsallis. -/
theorem outer_shan_w (s : Moves.Fraction → Moves.Fraction) (k : Moves.Fraction) (hs : ∀ x y, s (x * y) = circK k (s x) (s y))
    (xs ys : List Moves.Fraction) :
    shan s (outer xs ys) = lsum ys * shan s xs + lsum xs * shan s ys + k * shan s xs * shan s ys :=
  (Moves.list_sum_eq_aggregate (fun xs => shan s (outer xs ys)) (fun x => shan s (ys.map fun y => x * y)) rfl
    (fun x xs => by rw [outer, shan_append]) xs).trans
    (Moves.list_sum_eq_aggregate (fun xs => lsum ys * shan s xs + lsum xs * shan s ys + k * shan s xs * shan s ys) _
      (by simp only [shan, lsum]; constructive_ring) (fun x xs => by simp only [shan, lsum]; rw [shan_map_w s k hs]; constructive_ring) xs).symm

/-- Tsallis' pseudo-additivity, proved as "expectation passes through the dial":
    S(A × B) = S(A) ◯ₖ S(B) for normalized independent sources. -/
theorem tsallis_engine (s : Moves.Fraction → Moves.Fraction) (k : Moves.Fraction) (hs : ∀ x y, s (x * y) = circK k (s x) (s y))
    (xs ys : List Moves.Fraction) (hx : lsum xs = 1) (hy : lsum ys = 1) :
    shan s (outer xs ys) = circK k (shan s xs) (shan s ys) := by
  rw [outer_shan_w s k hs, hx, hy]; unfold circK; constructive_ring

-- LIBRARY: shannon_engine (Shannon entropy is additive, the k = 0 corner) was an exact twin of InfoFused.shannon_additive and is removed.

-- LIBRARY: joint_mass (the joint law of independent sources sums to 1) was an exact twin of InfoFused.joint_sums_to_one and is removed.

/-! # 3. Sharma–Mittal: an additive entropy pushed through the dial's exponential -/

/-- If R adds over independent sources and E turns + into ◯[k], then E∘R composes
    by ◯[k].  With R = Rényi of order α and E(x) = (e^{kx} − 1)/k this is
    Sharma–Mittal H_{α,β}, k = 1 − β.
    Vacuous for k ≠ 0 as stated (Dec 16, 2026 review): over fractions, 1 + k·E would turn + into ×, and the only
    such maps from fractions to fractions are 0 and 1, so E is constant; the Sharma–Mittal reading needs real
    numbers. At k = 0 it is the plain additive case. -/
theorem sm_compose (E : Moves.Fraction → Moves.Fraction) (k : Moves.Fraction) (hE : ∀ x y, E (x + y) = circK k (E x) (E y))
    (RA RB RAB : Moves.Fraction) (hR : RAB = RA + RB) : E RAB = circK k (E RA) (E RB) := by
  rw [hR, hE]

/-- Flipping the weight: the dial at −k is the dial at k read on negatives. -/
theorem flip_weight (k a b : Moves.Fraction) : circK (-k) a b = -(circK k (-a) (-b)) := by
  rw [circK_flip]; constructive_ring

/-! # 4. Binary trees: grafting is the circle operation -/

inductive BT where
  | leaf : BT
  | node : BT → BT → BT

def leaves : BT → Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r

def inner : BT → Nat
  | .leaf => 0
  | .node l r => inner l + inner r + 1

/-- Graft a copy of b onto every leaf of a. -/
def graft : BT → BT → BT
  | .leaf, b => b
  | .node l r, b => .node (graft l b) (graft r b)

/-- The lift: leaves = 1 + inner nodes. -/
theorem leaves_lift (t : BT) : leaves t = 1 + inner t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp only [leaves, inner]; constructive_linarith

theorem graft_leaves (a b : BT) : leaves (graft a b) = leaves a * leaves b := by
  induction a with
  | leaf => simp only [graft, leaves]; constructive_linarith
  | node l r ihl ihr => simp only [graft, leaves]; rw [ihl, ihr, Nat.add_mul]

theorem graft_inner (a b : BT) : inner (graft a b) = inner a + leaves a * inner b := by
  induction a with
  | leaf => simp only [graft, inner, leaves]; constructive_linarith
  | node l r ihl ihr =>
    simp only [graft, inner, leaves]; rw [ihl, ihr, Nat.add_mul]; constructive_linarith

/-- Grafting composes internal nodes (decisions) by the circle operation. -/
theorem graft_circ (a b : BT) : inner (graft a b) = inner a ◯ inner b := by
  apply Nat.add_left_cancel (n := 1)
  rw [slope_of_circ_equal_product_of_slopes, ← leaves_lift, ← leaves_lift, ← leaves_lift, graft_leaves]

/-- The complete tree of depth n. -/
def full : Nat → BT
  | 0 => .leaf
  | n + 1 => .node (full n) (full n)

/-- It has 2^n − 1 = the circle power of 1 internal nodes: the q-number [n]₂. -/
theorem full_inner (n : Nat) : inner (full n) = mpow 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [full, inner, mpow]; rw [ih]; unfold circ; constructive_linarith

/-- Kraft: weight 1/2 per level; every full binary tree has Kraft sum exactly 1. -/
def kraft : BT → Moves.Fraction
  | .leaf => 1
  | .node l r => (kraft l + kraft r) / 2

theorem full_binary_tree_code_sum_equal_one (t : BT) : kraft t = 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp only [kraft]; rw [ihl, ihr]; constructive_linarith

/-- D-ary trees by counts: graft (leaves 1 + c·I) — internal nodes compose by the dial c = D − 1. -/
theorem dary_graft (c IA IB : Nat) : IA + (1 + c * IA) * IB = circK c IA IB := by
  rw [circK_eq_add_add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; constructive_linarith

/-- ... and leaves multiply: the lift of the dial. -/
theorem dary_leaves (c IA IB : Nat) : (1 + c * IA) * (1 + c * IB) = 1 + c * circK c IA IB :=
  (slope_of_circK_equal_product_of_slopes c IA IB).symm

/-- The complete D-ary tree of depth n: c·[n]_D + 1 = D^n, with D = 1 + c. -/
theorem dary_full (c : Nat) (n : Nat) : 1 + c * wpow c 1 n = (1 + c * 1) ^ n := slope_of_circK_power_equal_power_of_slope c 1 n

/-! # 5. Any binary channel: the crossover sum composes by the union rule -/

/-- Cascade of [[1−a, a], [b, 1−b]] and [[1−a₂, a₂], [b₂, 1−b₂]]:
    the new crossover sum is (a + b) ◯₋₁ (a₂ + b₂). -/
theorem channel_cascade (a b a2 b2 : Moves.Fraction) :
    ((1 - a) * a2 + a * (1 - b2)) + (b * (1 - a2) + (1 - b) * b2)
      = circK (-1) (a + b) (a2 + b2) := by
  unfold circK; constructive_ring

/-- The determinant 1 − s multiplies. -/
theorem channel_det (a b a2 b2 : Moves.Fraction) :
    ((1 - a) * (1 - a2) + a * b2) * (b * a2 + (1 - b) * (1 - b2))
      - ((1 - a) * a2 + a * (1 - b2)) * (b * (1 - a2) + (1 - b) * b2)
      = (1 - a - b) * (1 - a2 - b2) := by constructive_ring

/-- The binary symmetric channel (s = 2p): the union rule on 2p is the parity rule on p. -/
theorem bsc_from_union (p q : Moves.Fraction) : circK (-1) (2 * p) (2 * q) = 2 * circK (-2) p q :=
  (circK_rescale (-2) (-1) 2 p q (by constructive_ring)).symm

/-- The Z-channel (b = 0): its crossover composes by the union rule. -/
theorem z_cascade (a a2 : Moves.Fraction) : (1 - a) * a2 + a * (1 - 0) = circK (-1) a a2 := by
  unfold circK; constructive_ring

end InformationFull
