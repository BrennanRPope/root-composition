/-
  e from the circle operation (called mult-add before 1.0)
  ===============

  Part of Fused Hyperoperation Algebra. Companion page: ../e/index.html.
  Pictures: figures.py.

  STATUS: core Lean 4 only (no mathlib), no `sorry`, only Lean's standard
  axioms (propext, Classical.choice, Quot.sound). Run it with
  `lean EFromMultAdd.lean`. Checked with Lean 4.37.0-rc1.

  The circle operation is a ◯ b = a + b + ab = (1+a)(1+b) − 1. Combine 1/n with itself
  n times by the circle operation and add back the unit corner: that is the staircase
  stair n = (1 + 1/n)ⁿ. On the n-cube, every switch weighs 1/n, so the
  corners with k switches on weigh C(n,k)/nᵏ in total.

  Proved:
  * mpow_eq, mpow_add: n copies of x under the circle operation make (1+x)ⁿ − 1, and the
                  circle power obeys the exponential law.
  * binomial:     (1 + x)ⁿ = Σₖ C(n,k)·xᵏ (the cube's corner pieces fill the box).
  * layer_mul_fact, layer_fact_le: C(n,k)·k! counts ordered picks of k
                  different axes, so C(n,k)·k! ≤ nᵏ.
  * collisions:   the ordered picks that repeat an axis number at most
                  C(k,2)·nᵏ⁻¹.
  * wt_le, wt_ge: layer k weighs between 1/k! − C(k,2)/(n·k!) and 1/k!.
  * stair_lt_succ: the staircase climbs: (1+1/n)ⁿ < (1+1/(n+1))ⁿ⁺¹
                  (from Bernoulli's inequality, proved here too).
  * stair_le_s, s_lt_three: (1+1/n)ⁿ ≤ 1/0! + … + 1/n! < 3.
  * u_step, stair_le_u: u N = s N + 1/(N!·N) only comes down, and every
                  step of the staircase sits under every u N.
  * s_le_stair:   for n ≥ N, the staircase is within 3·C(N,2)/n of s N.
  * kernel checks: s 10 and u 10 trap e between 2.7182818 and 2.7182819.

  What Lean does NOT do here: core Lean has no real numbers or limits.
  The last step, "so the staircase and the sums close on one number, e",
  is the completeness of the real line. Everything before it is proved.

  All of this is classical (Bernoulli, Euler, Cauchy). What is new is only
  the formal check in core Lean and the reading on the circle-operation cube.

  LIBRARY NOTE: the cube layers (layer, absorb, layer_step, fact) come from FusedAlgebra.Lean_0_1_2__Cube, and the circle operation with mpow_eq and mpow_add from FusedAlgebra.Lean_0_1__Base; the local copies were removed.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates

namespace CircleOp.E

open CircleOp.Cube

/-- Distinct picks: n·(n-1)·…·(n-k+1), the ordered ways to pick k different axes. -/
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fall n k * (n - k)

/-- Pairs among k picks: tri k = 0 + 1 + … + (k-1) = C(k,2). -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

/-- **Picking with order.** C(n,k)·k! = n(n-1)…(n-k+1). -/
theorem layer_mul_fact (n : Nat) : ∀ k, layer n k * fact k = fall n k
  | 0 => by show layer n 0 * 1 = 1; rw [layer_zero_right]
  | k + 1 => by
    have ih := layer_mul_fact n k
    have hs := layer_step n k
    show layer n (k + 1) * ((k + 1) * fact k) = fall n k * (n - k)
    rw [← ih, ← Nat.mul_assoc, Nat.mul_comm (layer n (k+1)) (k+1), hs]
    generalize layer n k = A; generalize fact k = F; generalize n - k = d
    constructive_ring

theorem fall_le_pow (n : Nat) : ∀ k, fall n k ≤ n ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show fall n k * (n - k) ≤ n ^ k * n
    exact Nat.mul_le_mul (fall_le_pow n k) (Nat.sub_le n k)

/-- **The layer bound.** C(n,k)·k! ≤ nᵏ: distinct picks are at most all picks. -/
theorem layer_fact_le (n k : Nat) : layer n k * fact k ≤ n ^ k := by
  rw [layer_mul_fact]; exact fall_le_pow n k

/-- **Collisions are few.** n·nᵏ ≤ n·fall n k + C(k,2)·nᵏ: the ordered picks that
    repeat an axis number at most C(k,2)·nᵏ⁻¹. -/
theorem collisions (n : Nat) : ∀ k, k ≤ n → n * n ^ k ≤ n * fall n k + tri k * n ^ k
  | 0, _ => Nat.le_add_right _ _
  | k + 1, h => by
    have ih := collisions n k (by constructive_linarith)
    have hF := fall_le_pow n k
    show n * (n ^ k * n) ≤ n * (fall n k * (n - k)) + (tri k + k) * (n ^ k * n)
    have hsplit : n = (n - k) + k := (Nat.sub_add_cancel (Nat.le_of_succ_le h)).symm
    have h1 : n * (n * n ^ k) ≤ n * (n * fall n k + tri k * n ^ k) := Nat.mul_le_mul_left n ih
    have h2 : n * (k * fall n k) ≤ n * (k * n ^ k) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left k hF)
    generalize n ^ k = A at *
    generalize fall n k = F at *
    generalize n - k = d at *
    subst hsplit
    calc (d + k) * (A * (d + k)) = (d + k) * ((d + k) * A) := by constructive_ring
      _ ≤ (d + k) * ((d + k) * F + tri k * A) := h1
      _ = (d + k) * (d * F) + (d + k) * (k * F) + (d + k) * (tri k * A) := by constructive_ring
      _ ≤ (d + k) * (d * F) + (d + k) * (k * A) + (d + k) * (tri k * A) :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 _) _
      _ = (d + k) * (F * d) + (tri k + k) * (A * (d + k)) := by constructive_ring


theorem pow2_le_fact : ∀ N, 2 ^ N ≤ fact (N + 1)
  | 0 => by decide
  | N + 1 => by
    have ih := pow2_le_fact N
    show 2 ^ N * 2 ≤ (N + 2) * fact (N + 1)
    have : 2 ^ N * 2 ≤ fact (N + 1) * (N + 2) := Nat.mul_le_mul ih (by constructive_linarith)
    rw [Nat.mul_comm (N + 2)]; exact this

theorem tri_mono {j k : Nat} (h : j ≤ k) : tri j ≤ tri k := by
  induction k with
  | zero => have : j = 0 := by constructive_linarith
            subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact Nat.le_trans (ih (by constructive_linarith)) (Nat.le_add_right _ _)
    · have : j = k + 1 := by constructive_linarith
      subst this; exact Nat.le_refl _

/-- **Bernoulli, with room to spare.** (c+1)^(k+2) + (k+1)(c+1)^k ≤ c^(k+2) + (k+2)(c+1)^(k+1). -/
theorem bernoulli (c : Nat) : ∀ k, (c + 1) ^ (k + 1) ≤ c ^ (k + 1) + (k + 1) * (c + 1) ^ k
  | 0 => by show 1 * (c + 1) ≤ 1 * c + (0 + 1) * 1; constructive_linarith
  | k + 1 => by
    have ih := bernoulli c k
    have h := Nat.mul_le_mul_left c ih
    have hs : (k + 1) * (c + 1) ^ k * c ≤ (k + 1) * (c + 1) ^ k * (c + 1) := Nat.mul_le_mul_left _ (Nat.le_succ c)
    show (c + 1) ^ k * (c + 1) * (c + 1) ≤ c ^ (k + 1) * c + (k + 1 + 1) * ((c + 1) ^ k * (c + 1))
    change (c + 1) ^ k * (c + 1) ≤ c ^ (k + 1) + (k + 1) * (c + 1) ^ k at ih
    change c * ((c + 1) ^ k * (c + 1)) ≤ c * (c ^ (k + 1) + (k + 1) * (c + 1) ^ k) at h
    generalize (c + 1) ^ k = X at *
    generalize c ^ (k + 1) = Y at *
    calc X * (c + 1) * (c + 1) = c * (X * (c + 1)) + X * (c + 1) := by constructive_ring
      _ ≤ c * (Y + (k + 1) * X) + X * (c + 1) := Nat.add_le_add_right h _
      _ = Y * c + (k + 1) * X * c + X * (c + 1) := by constructive_ring
      _ ≤ Y * c + (k + 1) * X * (c + 1) + X * (c + 1) := Nat.add_le_add_right (Nat.add_le_add_left hs _) _
      _ = Y * c + (k + 1 + 1) * (X * (c + 1)) := by constructive_ring

theorem bernoulli_strict (c k : Nat) :
    (c + 1) ^ (k + 2) + (k + 1) * (c + 1) ^ k ≤ c ^ (k + 2) + (k + 2) * (c + 1) ^ (k + 1) := by
  have ih := bernoulli c k
  have h := Nat.mul_le_mul_left c ih
  show (c + 1) ^ k * (c + 1) * (c + 1) + (k + 1) * (c + 1) ^ k ≤ c ^ (k + 1) * c + (k + 2) * ((c + 1) ^ k * (c + 1))
  change (c + 1) ^ k * (c + 1) ≤ c ^ (k + 1) + (k + 1) * (c + 1) ^ k at ih
  change c * ((c + 1) ^ k * (c + 1)) ≤ c * (c ^ (k + 1) + (k + 1) * (c + 1) ^ k) at h
  generalize (c + 1) ^ k = X at *
  generalize c ^ (k + 1) = Y at *
  calc X * (c + 1) * (c + 1) + (k + 1) * X = c * (X * (c + 1)) + X * (c + 1) + (k + 1) * X := by constructive_ring
    _ ≤ c * (Y + (k + 1) * X) + X * (c + 1) + (k + 1) * X := Nat.add_le_add_right (Nat.add_le_add_right h _) _
    _ = Y * c + (k + 2) * (X * (c + 1)) := by constructive_ring

/-- **The staircase climbs** (cleared of fractions):
    (n+1)^(2n+1) < nⁿ·(n+2)^(n+1) for n ≥ 1, i.e. (1+1/n)ⁿ < (1+1/(n+1))ⁿ⁺¹. -/
theorem stair_nat_lt (m : Nat) :
    (m + 2) ^ (2 * (m + 1) + 1) < (m + 1) ^ (m + 1) * (m + 3) ^ (m + 2) := by
  have hb := bernoulli_strict ((m + 1) * (m + 3)) m
  have hc : (m + 1) * (m + 3) + 1 = (m + 2) ^ 2 := by constructive_ring
  rw [hc, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow] at hb
  have e1 : (m + 2) ^ (2 * (m + 2)) = (m + 2) ^ (2 * m) * (m + 2) ^ 4 := by
    have : 2 * (m + 2) = 2 * m + 4 := by constructive_linarith
    rw [this, Nat.pow_add]
  have e2 : (m + 2) ^ (2 * (m + 1)) = (m + 2) ^ (2 * m) * (m + 2) ^ 2 := by
    have : 2 * (m + 1) = 2 * m + 2 := by constructive_linarith
    rw [this, Nat.pow_add]
  have e3 : (m + 2) ^ (2 * (m + 1) + 1) = (m + 2) ^ (2 * m) * (m + 2) ^ 3 := by
    have : 2 * (m + 1) + 1 = 2 * m + 3 := by constructive_linarith
    rw [this, Nat.pow_add]
  have e4 : (m + 1) ^ (m + 2) = (m + 1) * (m + 1) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [e1, e2, e4, Nat.mul_assoc (m + 1)] at hb
  rw [e3]
  have hQ : 0 < (m + 2) ^ (2 * m) := Nat.pow_pos (by constructive_linarith)
  generalize (m + 2) ^ (2 * m) = Q at *
  generalize (m + 1) ^ (m + 1) * (m + 3) ^ (m + 2) = R at *
  have hb' : (m + 1) * (Q * (m + 2) ^ 3 + Q) ≤ (m + 1) * R := by
    have e5 : Q * (m + 2) ^ 4 + (m + 1) * Q = (m + 1) * (Q * (m + 2) ^ 3 + Q) + (m + 2) * (Q * (m + 2) ^ 2) := by
      constructive_ring
    rw [e5] at hb
    exact Nat.le_of_add_le_add_right hb
  have := Nat.le_of_mul_le_mul_left hb' (by constructive_linarith)
  constructive_linarith


/-! ## The circle operation on the fractions

  From here on everything holds in any ordered field (Dec 18, 2026, step 5 of docs/CHOICE-FREE.md): the fractions
  page 9.2.5.7 builds, and core Lean's `Rat`, which the number pages still use. The proofs use the choice-free
  provers `constructive_ring` and `constructive_linarith` and the shared facts in `OrderedFieldFacts`. -/

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

section Sums
open Lean.Grind
variable {α : Type} [CommRing α]

/-! ## Sums -/

def rsum (f : Nat → α) : Nat → α
  | 0 => 0
  | m + 1 => rsum f m + f m

/-- **The geometric total**: (1 − x)·(1 + x + ⋯ + x^(m−1)) = 1 − x^m. Plain words: a run of powers, times one minus
    the ratio, folds to one minus the next power. Shape: each power x^k cut by (1 − x) leaves x^k − x^(k+1), and the
    pieces telescope. The one proof of this fact (`geom_mul` on page 7.1.1 reads it). -/
theorem rsum_geometric (x : α) (m : Nat) : (1 - x) * rsum (fun k => x ^ k) m = 1 - x ^ m := by
  have t := Moves.running_sum_telescopes (1 - x) (rsum fun k => x ^ k) (fun k => x ^ k) (fun n => -x ^ n) rfl (fun _ => rfl)
    (fun n => by rw [Lean.Grind.Semiring.pow_succ]; constructive_ring) m
  rw [Lean.Grind.Semiring.pow_zero] at t
  calc _ = (1 - x) * rsum (fun k => x ^ k) m + -1 + 1 := by constructive_ring
    _ = _ := by rw [t]; constructive_ring

/-- A sum over 0, …, m − 1 is the aggregate of the same values on dial 0 (plain adding), so the moves on
    chains read sums. -/
theorem aggregate_zero_range_eq_rsum (f : Nat → α) (m : Nat) : (chain 0 ((List.range m).map f)).aggregate = rsum f m :=
  (Moves.running_sum_eq_aggregate (rsum f) f rfl (fun _ => rfl) m).symm

/-- **A running total is known from its start and its step**: whatever starts at 0 and grows by g n at step n is the sum of
    g. So a closed form needs only its start and one step checked. Collapse on dial 0 (page 9.2.5.9). -/
theorem eq_rsum (f g : Nat → α) (start : f 0 = 0) (link : ∀ n, f (n + 1) = f n + g n) (m : Nat) : f m = rsum g m :=
  (Moves.running_sum_eq_aggregate f g start link m).trans (aggregate_zero_range_eq_rsum g m)

/-- A map that keeps adding goes through a sum over 0, …, m − 1. -/
theorem map_rsum {β : Type} [CommRing β] (f : α → β) (zero : f 0 = 0) (add : ∀ a b, f (a + b) = f a + f b) (g : Nat → α) (m : Nat) :
    f (rsum g m) = rsum (fun k => f (g k)) m :=
  eq_rsum (fun m => f (rsum g m)) (fun k => f (g k)) zero (fun n => add (rsum g n) (g n)) m

/-- What every term has, and adding keeps, the sum has: carry on dial 0 (page 9.2.5.9). -/
theorem rsum_property (P : α → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (g : Nat → α) (m : Nat)
    (h : ∀ k, k < m → P (g k)) : P (rsum g m) := by
  rw [← aggregate_zero_range_eq_rsum]
  refine Moves.aggregate_property_of_any_operation P zero (fun a b ha hb => ?_) _ fun x hx => ?_
  · rw [circK_weight_zero]; exact add a b ha hb
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact h k (List.mem_range.mp hk)

/-- **Termwise bounds add up, for any notion of not negative**: if g k − f k is not negative for every k < m, so is
    Σ g − Σ f. This is yield aggregate bound by stepwise bound at dial 0, read on sums (`aggregate_zero_range_eq_rsum`); the
    dial-0 slopes are all 1. Settings: fractions (`rsum_le`), the constructive reals and bracket numbers. -/
theorem _root_.Moves.Limits.NonnegPart.rsum_le (P : Moves.Limits.NonnegPart α) (f g : Nat → α) (m : Nat)
    (h : ∀ k, k < m → P.nonneg (g k - f k)) : P.nonneg (rsum g m - rsum f m) := by
  have one : ∀ x : α, P.nonneg (1 + 0 * x) := fun x => by
    rw [show (1 : α) + 0 * x = 1 by constructive_ring]; exact P.one
  have b := Moves.Borrowed.yield_aggregate_bound_by_stepwise_bound P (0 : α) ((List.range m).map (fun k => (f k, g k)))
    (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact ⟨h k (List.mem_range.mp hk), one _, one _⟩)
  rw [List.map_map, List.map_map] at b
  rw [← aggregate_zero_range_eq_rsum, ← aggregate_zero_range_eq_rsum]; exact b

/-- Two sums over the same places add up place by place: `Moves.LevelSets.aggregate_map_compose` on dial 0. -/
theorem rsum_add (f g : Nat → α) (m : Nat) : rsum (fun k => f k + g k) m = rsum f m + rsum g m := by
  have c := Moves.LevelSets.aggregate_map_compose (op := circK (0 : α)) (e := 0) (List.range m) f g
  simp only [circK_weight_zero, aggregate_zero_range_eq_rsum] at c; exact c.symm

/-- A common factor comes out of a sum: scaling goes through a chain on dial 0 (`Moves.map_aggregate_of_any_operation`). -/
theorem rsum_mul (c : α) (f : Nat → α) (m : Nat) : rsum (fun k => c * f k) m = c * rsum f m := by
  have e := Moves.map_aggregate_of_any_operation (op := circK 0) (e := 0) (op' := circK 0) (e' := 0) (fun a => c * a) (Semiring.mul_zero c)
    (fun a b => by rw [circK_weight_zero, circK_weight_zero]; constructive_ring) ((List.range m).map f)
  rw [List.map_map, aggregate_zero_range_eq_rsum] at e
  exact (e.trans (aggregate_zero_range_eq_rsum _ m)).symm

/-- A sum of m + 1 terms is its first term plus the sum of the m terms after it. -/
theorem rsum_shift (f : Nat → α) : ∀ m, rsum f (m + 1) = f 0 + rsum (fun k => f (k + 1)) m := by
  intro m
  rw [← aggregate_zero_range_eq_rsum, List.range_succ_eq_map, List.map_cons, List.map_map, aggregate_cons, circK_weight_zero,
    ← aggregate_zero_range_eq_rsum]; rfl

/-! ## Finite sums: swap, match, single point (any commutative ring) -/

theorem rsum_congr {f g : Nat → α} : ∀ m, (∀ k, k < m → f k = g k) → rsum f m = rsum g m := by
  intro m h
  rw [← aggregate_zero_range_eq_rsum, ← aggregate_zero_range_eq_rsum]
  exact Moves.aggregate_map_congr 0 fun k hk => h k (List.mem_range.mp hk)

/-- **Going round a ring, it makes no difference where one begins.** Plain words: add up one full round of something that repeats after `places` steps. Any start gives the same.
    Formally: if f(n + N) = f(n) for all whole n, then Σ_{b<N} f(c + b) = Σ_{b<N} f(b). Shape: a wheel turned by c. -/
theorem rsum_add_left {places : Nat} {arrow : Int → α} (round : ∀ n, arrow (n + places) = arrow n) (first : Int) :
    rsum (fun b => arrow (first + b)) places = rsum (fun b => arrow b) places := by
  have one_on (c : Int) : rsum (fun b => arrow (c + 1 + b)) places = rsum (fun b => arrow (c + b)) places := by
    have front : rsum (fun b : Nat => arrow (c + b)) (places + 1) = _ := rsum_shift _ places
    have back : rsum (fun b : Nat => arrow (c + b)) (places + 1) = rsum (fun b : Nat => arrow (c + b)) places + arrow (c + places) := rfl
    rw [back, round, show arrow (c + ((0 : Nat) : Int)) = arrow c from congrArg arrow (Int.add_zero c)] at front
    rw [show (fun b : Nat => arrow (c + 1 + b)) = fun b : Nat => arrow (c + ((b + 1 : Nat) : Int)) from funext fun b => congrArg arrow (by rw [Int.natCast_succ]; constructive_ring)]
    rw [show rsum (fun b : Nat => arrow (c + ((b + 1 : Nat) : Int))) places = (arrow c + rsum (fun b : Nat => arrow (c + ((b + 1 : Nat) : Int))) places) - arrow c by constructive_ring, ← front]; constructive_ring
  have nought : rsum (fun b : Nat => arrow (0 + b)) places = rsum (fun b => arrow b) places := rsum_congr _ fun b _ => congrArg arrow (Int.zero_add _)
  have up (n : Nat) : rsum (fun b => arrow ((n : Int) + b)) places = rsum (fun b => arrow b) places := by
    induction n with
    | zero => exact nought
    | succ n ih => rw [Int.natCast_succ, one_on, ih]
  have down (n : Nat) : rsum (fun b => arrow (-(n : Int) + b)) places = rsum (fun b => arrow b) places := by
    induction n with
    | zero => exact nought
    | succ n ih => rw [← one_on, show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by rw [Int.natCast_succ]; constructive_ring, ih]
  cases first with
  | ofNat n => exact up n
  | negSucc n => exact down (n + 1)

/-- **Nor does it matter which way one goes.** Formally: if f(n + N) = f(n) for all whole n, then Σ_{b<N} f(−b) = Σ_{b<N} f(b). Shape: a wheel seen in a mirror. -/
theorem rsum_neg {places : Nat} {arrow : Int → α} (round : ∀ n, arrow (n + places) = arrow n) : rsum (fun b => arrow (-b)) places = rsum (fun b => arrow b) places := by
  have back : ∀ n : Nat, rsum (fun b : Nat => arrow (-b)) n = rsum (fun b : Nat => arrow (1 - n + b)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show rsum (fun b : Nat => arrow (-b)) n + arrow (-n) = _
      rw [ih, rsum_shift, show arrow (1 - ((n + 1 : Nat) : Int) + ((0 : Nat) : Int)) = arrow (-n) from congrArg arrow (by rw [Int.natCast_succ, Int.natCast_zero]; constructive_ring),
        rsum_congr (f := fun b : Nat => arrow (1 - ((n + 1 : Nat) : Int) + ((b + 1 : Nat) : Int))) n fun b _ => congrArg arrow (show _ = 1 - (n : Int) + b by rw [Int.natCast_succ, Int.natCast_succ]; constructive_ring)]
      constructive_ring
  rw [back, rsum_add_left round]

theorem rsum_zero (m : Nat) : rsum (fun _ => (0 : α)) m = 0 :=
  (aggregate_zero_range_eq_rsum _ m).symm.trans (Moves.LevelSets.aggregate_map_zero 0 (List.range m))

/-- The same number m times: m · c. -/
theorem rsum_of_constant (c : α) (m : Nat) : rsum (fun _ => c) m = (m : α) * c :=
  (eq_rsum (fun m => (m : α) * c) _ (by show ((0 : Nat) : α) * c = 0; rw [Semiring.natCast_zero, Semiring.zero_mul])
    (fun n => by show ((n + 1 : Nat) : α) * c = _; rw [Semiring.natCast_succ]; constructive_ring) m).symm

/-- Sums of sums can be taken in either order. -/
theorem rsum_swap (F : Nat → Nat → α) (N : Nat) :
    ∀ M, rsum (fun i => rsum (fun j => F i j) N) M = rsum (fun j => rsum (fun i => F i j) M) N := by
  intro M
  exact (eq_rsum (fun M => rsum (fun j => rsum (fun i => F i j) M) N) _ (rsum_zero N) (fun M => rsum_add _ _ N) M).symm

theorem rsum_mul_right (c : α) (f : Nat → α) (m : Nat) : rsum (fun k => f k * c) m = rsum f m * c := by
  have := rsum_mul c f m
  rw [show (fun k => f k * c) = (fun k => c * f k) by funext k; (first | constructive_ring | constructive_linarith), this]; (first | constructive_ring | constructive_linarith)

theorem rsum_sub (f g : Nat → α) : ∀ m, rsum (fun k => f k - g k) m = rsum f m - rsum g m := by
  intro m
  rw [show (fun k => f k - g k) = fun k => f k + -1 * g k from funext fun k => by constructive_ring, rsum_add, rsum_mul]
  constructive_ring

/-- **Telescope**: the steps of g add up to g's whole rise. Formal: Σ_{k < m} (g (k+1) − g k) = g m − g 0. Plain
    words: walking a staircase step by step climbs exactly from its first stair to its last. Shape: the inner stairs
    cancel in pairs, leaving the two ends. The dial-0 setting of yield end equal start composed with aggregate of steps
    (page 9.2.5.9); `ftc_add` on page 7.2.1 reads it, and the winding counts on page 9.2.5.1 use it on whole numbers. Standard terms: telescoping sum; discrete fundamental
    theorem of calculus. -/
theorem rsum_telescope (g : Nat → α) (m : Nat) : rsum (fun k => g (k + 1) - g k) m = g m - g 0 := by
  have c := Moves.yield_end_equal_start_composed_with_aggregate_of_steps (op := circK (0 : α)) (e := 0) (fun k => g (k + 1) - g k) g m
    fun i _ => by rw [circK_weight_zero]; constructive_ring
  rw [aggregate_zero_range_eq_rsum, circK_weight_zero] at c; rw [← c]; constructive_ring

/-- **A correction that comes back to its start adds nothing round a loop**, on sums: if each step t i is s i plus the
    change in r, and r ends where it began, the two sums agree. The dial-0 setting of `Moves.yield_aggregate_equal_by_closed_loop_of_corrections`
    (page 9.2.5.9). Used for winding numbers (pages 9.2.5.1 and 9.2.5.2). -/
theorem rsum_eq_of_closed_loop (s t r : Nat → α) (m : Nat) (step : ∀ i, i < m → t i = s i + (r (i + 1) - r i))
    (closed : r m = r 0) : rsum t m = rsum s m := by
  have c := Moves.yield_aggregate_equal_by_closed_loop_of_corrections (op := circK (0 : α)) (e := 0) s t (fun i => r (i + 1) - r i) r m
    (fun i hi => by rw [circK_weight_zero]; exact step i hi) (fun i _ => by rw [circK_weight_zero]; constructive_ring)
    closed fun a b same => by rw [circK_weight_zero, circK_weight_zero] at same; constructive_arith
  rwa [aggregate_zero_range_eq_rsum, aggregate_zero_range_eq_rsum] at c

/-- **Rises bounded step by step bound the whole rise**, for any notion of not negative: if every rise of y is at
    least the matching rise of x, then y's whole rise over 0, …, m is at least x's. A reading of `NonnegPart.rsum_le`
    with the two sums folded by `rsum_telescope`; a helper, not a move. Used for the Stirling gap on bracket numbers
    (page 9.2.5.4.42). -/
theorem _root_.Moves.Limits.NonnegPart.rise_le_of_step_le (P : Moves.Limits.NonnegPart α) (x y : Nat → α) (m : Nat)
    (h : ∀ k, k < m → P.nonneg ((y (k + 1) - y k) - (x (k + 1) - x k))) : P.nonneg ((y m - y 0) - (x m - x 0)) := by
  have b := P.rsum_le (fun k => x (k + 1) - x k) (fun k => y (k + 1) - y k) m h
  rwa [rsum_telescope, rsum_telescope] at b

/-- **Cut a sum in two**: the first m terms, then the next n. Regroup on dial 0 (page 9.2.5.9). -/
theorem rsum_cut (f : Nat → α) (m n : Nat) : rsum f (m + n) = rsum f m + rsum (fun k => f (m + k)) n := by
  simp only [← aggregate_zero_range_eq_rsum]
  rw [List.range_add, List.map_append, List.map_map, Moves.aggregate_zero_append]; rfl

/-- A sum with one live term: Σ_{s<M} [k = s]·c is c when k < M, else 0. -/
theorem rsum_single (k : Nat) (c : α) : ∀ M, rsum (fun s => if k = s then c else 0) M = if k < M then c else 0 := by
  intro M
  refine (eq_rsum (fun M => if k < M then c else 0) _ (ite_eq_right (Nat.not_lt_zero k)) (fun M => ?_) M).symm
  show (if k < M + 1 then c else 0) = (if k < M then c else 0) + if k = M then c else 0
  rcases Nat.lt_trichotomy k M with h | h | h
  · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right (Nat.ne_of_lt h)]; constructive_ring
  · rw [h, ite_eq_left (Nat.lt_succ_self M), ite_eq_right (Nat.lt_irrefl M), ite_eq_left rfl]; constructive_ring
  · rw [ite_eq_right (Nat.not_lt_of_le h), ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.ne_of_gt h)]; constructive_ring

/-- Terms past L are zero, so summing further changes nothing. -/
theorem rsum_stable (f : Nat → α) (L : Nat) (hz : ∀ k, L ≤ k → f k = 0) : ∀ M, L ≤ M → rsum f M = rsum f L := by
  intro M h
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [rsum_cut, rsum_congr d fun k _ => hz (L + k) (Nat.le_add_right L k), rsum_zero]; constructive_ring


/-! ## The cube's corners, weighted -/

/-- **The cube's corner count.** (1 + x)ⁿ = Σₖ C(n,k)·xᵏ. -/
theorem binomial (n : Nat) (x : α) :
    (1 + x) ^ n = rsum (fun k => (layer n k : α) * x ^ k) (n + 1) := by
  induction n with
  | zero =>
    show (1 + x) ^ 0 = 0 + ((layer 0 0 : Nat) : α) * x ^ 0
    rw [layer_zero_right, Semiring.natCast_one, OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]
    constructive_ring
  | succ n ih =>
    have hT : rsum (fun k => (layer n (k + 1) : α) * x ^ (k + 1)) (n + 1)
        = rsum (fun k => (layer n k : α) * x ^ k) (n + 1) - 1 := by
      rw [rsum_shift (fun k => (layer n k : α) * x ^ k)]
      show rsum (fun k => (layer n (k + 1) : α) * x ^ (k + 1)) n + (layer n (n + 1) : α) * x ^ (n + 1)
        = ((layer n 0 : Nat) : α) * x ^ 0 + rsum (fun k => (layer n (k + 1) : α) * x ^ (k + 1)) n - 1
      rw [layer_eq_zero n (n + 1) (Nat.lt_succ_self n), layer_zero_right, Semiring.natCast_zero,
        Semiring.natCast_one, OrderedFieldFacts.pow_zero]
      constructive_ring
    have step : rsum (fun k => (layer (n + 1) k : α) * x ^ k) (n + 1 + 1)
        = x * rsum (fun k => (layer n k : α) * x ^ k) (n + 1)
          + rsum (fun k => (layer n k : α) * x ^ k) (n + 1) := by
      rw [rsum_shift]
      have e : (fun k => ((layer (n + 1) (k + 1) : Nat) : α) * x ^ (k + 1)) =
          (fun k => x * ((layer n k : α) * x ^ k) + (layer n (k + 1) : α) * x ^ (k + 1)) := by
        funext k; rw [layer_succ_succ, OrderedFieldFacts.natCast_add, OrderedFieldFacts.pow_succ]; constructive_ring
      rw [e, rsum_add, rsum_mul, hT]
      show ((layer (n + 1) 0 : Nat) : α) * x ^ 0 + _ = _
      rw [layer_zero_right, Semiring.natCast_one, OrderedFieldFacts.pow_zero]
      constructive_ring
    rw [OrderedFieldFacts.pow_succ, ih, step]; constructive_ring

end Sums

section Order
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

attribute [local instance] OrderedFieldFacts.decEqOfDecLE

/-- Termwise bounds add up: if f k ≤ g k for every k < m, the sum of f is at most the sum of g. The fraction setting
    of `NonnegPart.rsum_le` (P := `NonnegPart.ofLinearOrder`). -/
theorem rsum_le (f g : Nat → α) (m : Nat) (h : ∀ k, k < m → f k ≤ g k) : rsum f m ≤ rsum g m := by
  have b := Moves.Limits.NonnegPart.rsum_le Moves.Limits.NonnegPart.ofLinearOrder f g m
    (fun k hk => show (0 : α) ≤ g k - f k by have := h k hk; constructive_linarith)
  have b : (0 : α) ≤ rsum g m - rsum f m := b
  constructive_linarith

/-- A sum of terms at or above 0 is at or above 0: `rsum_le` against the zero terms. -/
theorem rsum_nonneg (f : Nat → α) (m : Nat) (h : ∀ k, k < m → 0 ≤ f k) : 0 ≤ rsum f m := by
  have b := rsum_le (fun _ => 0) f m h
  rwa [rsum_zero] at b

/-- More nonnegative terms, bigger sum. -/
theorem rsum_mono (f : Nat → α) (hf : ∀ k, 0 ≤ f k) {m m' : Nat} (h : m ≤ m') :
    rsum f m ≤ rsum f m' := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  have tail := rsum_property (fun a : α => 0 ≤ a) OrderedFieldFacts.le_refl (fun _ _ => OrderedFieldFacts.add_nonneg)
    (fun k => f (m + k)) d fun k _ => hf (m + k)
  rw [rsum_cut]; constructive_linarith

/-- **A bound kept step by step.** Plain words: if x starts at or below y and no step of x climbs more than the matching
    step of y, then x never gets above y. Formal: x 0 ≤ y 0 and x (k+1) − x k ≤ y (k+1) − y k for k < m give x m ≤ y m.
    The fraction setting of `NonnegPart.rise_le_of_step_le`, with the two starts put back; so it is the candidate move
    yield aggregate bound by stepwise bound on dial 0. A helper, not a move. `rsum f` steps by f, so a sum is one of the
    x or y it reads, and a constant y says "never above where it started". -/
theorem le_of_start_le_of_steps_le (x y : Nat → α) (m : Nat) (start : x 0 ≤ y 0)
    (steps : ∀ k, k < m → x (k + 1) - x k ≤ y (k + 1) - y k) : x m ≤ y m := by
  have b := Moves.Limits.NonnegPart.rise_le_of_step_le Moves.Limits.NonnegPart.ofLinearOrder x y m
    (fun k hk => show (0 : α) ≤ y (k + 1) - y k - (x (k + 1) - x k) by have := steps k hk; constructive_linarith)
  have b : (0 : α) ≤ y m - y 0 - (x m - x 0) := b
  constructive_linarith

/-- **Rising at every step is rising.** Plain words: if no step goes down, a later place is never below an earlier one.
    Formal: a k ≤ a (k+1) for every k gives a n ≤ a m for n ≤ m. `le_of_start_le_of_steps_le` with a constant below; a
    helper, not a move. For a falling a, read it on −a (`antitone_of_step`, page 9.2.5.4.1). Standard term: Mathlib's
    `monotone_nat_of_le_succ`. -/
theorem le_of_le_of_steps_rise (a : Nat → α) (steps : ∀ k, a k ≤ a (k + 1)) {n m : Nat} (h : n ≤ m) : a n ≤ a m := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  exact le_of_start_le_of_steps_le (fun _ => a n) (fun d => a (n + d)) d OrderedFieldFacts.le_refl fun k _ => by
    have := steps (n + k); show a n - a n ≤ a (n + k + 1) - a (n + k); constructive_linarith

/-- **An error bound kept step by step.** Plain words: if x starts within V, and V climbs at least as much as x moves, up
    or down, at every step, then x stays within V. Formal: |x 0| ≤ V 0 and |x (k+1) − x k| ≤ V (k+1) − V k for k < m give
    |x m| ≤ V m. Shape: x walks inside a band that opens by V's climb. `le_of_start_le_of_steps_le` read twice, once for
    each edge of the band; a helper, not a move. Used wherever an estimate adds up small errors, term by term. Standard
    terms: accumulated error bound (numerical analysis); a discrete Grönwall estimate with no feedback. -/
theorem within_of_start_within_of_steps_within (x V : Nat → α) (m : Nat) (start : -(V 0) ≤ x 0 ∧ x 0 ≤ V 0)
    (steps : ∀ k, k < m → -(V (k + 1) - V k) ≤ x (k + 1) - x k ∧ x (k + 1) - x k ≤ V (k + 1) - V k) :
    -(V m) ≤ x m ∧ x m ≤ V m :=
  ⟨le_of_start_le_of_steps_le (fun k => -(V k)) x m start.1 fun k hk => by have := (steps k hk).1; constructive_linarith,
    le_of_start_le_of_steps_le x V m start.2 fun k hk => (steps k hk).2⟩

/-- **A bound kept factor by factor.** Plain words: if x starts at or below y and every factor x is multiplied by is at or
    below the matching factor of y, none of them negative, then x never gets above y. Formal: 0 ≤ x 0 ≤ y 0,
    x (k+1) = x k · a k, y (k+1) = y k · b k and 0 ≤ a k ≤ b k give x m ≤ y m. The candidate move yield aggregate bound by
    stepwise bound on dial 1, where composing the steps a k − 1 multiplies the slopes a k; the start is the first link. A
    helper, not a move. Constant factors b k = 1 say "never above where it started". -/
theorem le_of_start_le_of_factors_le (x y a b : Nat → α) (m : Nat) (x0 : 0 ≤ x 0) (start : x 0 ≤ y 0)
    (hx : ∀ k, x (k + 1) = x k * a k) (hy : ∀ k, y (k + 1) = y k * b k) (a0 : ∀ k, 0 ≤ a k) (ab : ∀ k, a k ≤ b k) :
    x m ≤ y m := by
  let g : Nat → α := fun | 0 => x 0 | k + 1 => a k
  let h : Nat → α := fun | 0 => y 0 | k + 1 => b k
  have link : ∀ k, 0 ≤ g k ∧ g k ≤ h k := fun | 0 => ⟨x0, start⟩ | k + 1 => ⟨a0 k, ab k⟩
  have read : ∀ (z f : Nat → α), f 0 = z 0 → (∀ k, z (k + 1) = z k * f (k + 1)) →
      z m = 1 + (chain 1 ((List.range (m + 1)).map fun k => f k - 1)).aggregate := fun z f f0 hz => by
    have e := Moves.running_fold_eq_aggregate (op := circK (1 : α)) (e := 0) (fun | 0 => 0 | k + 1 => z k - 1) (fun k => f k - 1) rfl
      (fun | 0 => by show z 0 - 1 = circK 1 0 (f 0 - 1); rw [f0]; unfold circK; constructive_ring
           | k + 1 => by show z (k + 1) - 1 = circK 1 (z k - 1) (f (k + 1) - 1); rw [hz]; unfold circK; constructive_ring) (m + 1)
    have e : z m - 1 = _ := e
    rw [← e]; constructive_ring
  have move := Moves.Borrowed.yield_aggregate_bound_by_stepwise_bound Moves.Limits.NonnegPart.ofLinearOrder (1 : α)
    ((List.range (m + 1)).map fun k => (g k - 1, h k - 1)) fun p hp => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      have := link k
      exact ⟨show (0 : α) ≤ h k - 1 - (g k - 1) by constructive_linarith, show (0 : α) ≤ 1 + 1 * (g k - 1) by constructive_linarith,
        show (0 : α) ≤ 1 + 1 * (h k - 1) by constructive_linarith⟩
  rw [List.map_map, List.map_map] at move
  have move : (0 : α) ≤ (chain 1 ((List.range (m + 1)).map fun k => h k - 1)).aggregate -
    (chain 1 ((List.range (m + 1)).map fun k => g k - 1)).aggregate := move
  rw [read x g rfl hx, read y h rfl hy]; constructive_linarith

/-! ## Helpers on the fractions -/

theorem fact_cast_pos (k : Nat) : (0 : α) < (fact k : α) := OrderedFieldFacts.natCast_pos.mpr (fact_pos k)

theorem inv_pow_mul (N : α) (hN : N ≠ 0) : ∀ k : Nat, (1 / N) ^ k * N ^ k = 1
  | 0 => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; constructive_ring
  | k + 1 => by
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    have := inv_pow_mul N hN k
    rw [show (1 / N) ^ k * (1 / N) * (N ^ k * N) = ((1 / N) ^ k * N ^ k) * (1 / N * N) by constructive_ring, this,
      OrderedFieldFacts.div_mul_cancel hN]
    constructive_ring

/-! ## e from the circle operation -/

/-- **The staircase.** 1/n combined with itself by the circle operation n times, plus the unit corner. -/
def stair (n : Nat) : α := (1 + 1 / (n : α)) ^ n

theorem stair_eq_mpow (n : Nat) : stair n = mpow (1 / (n : α)) n + 1 := by
  rw [mpow_eq]; unfold stair; constructive_ring

/-- The weight of layer k of the n-cube when every switch weighs 1/n. -/
def wt (n k : Nat) : α := (layer n k : α) * (1 / (n : α)) ^ k

theorem stair_eq_cube (n : Nat) : stair n = rsum (wt (α := α) n) (n + 1) := binomial n _

theorem wt_nonneg (n k : Nat) : 0 ≤ wt (α := α) n k :=
  OrderedFieldFacts.mul_nonneg OrderedFieldFacts.natCast_nonneg
    (OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.one_div_nonneg OrderedFieldFacts.natCast_nonneg))

/-- **Each layer is at most 1/k!.** C(n,k)/nᵏ ≤ 1/k!. -/
theorem wt_le (n k : Nat) (hn : 1 ≤ n) : wt n k ≤ 1 / (fact k : α) := by
  have hN : (n : α) ≠ 0 := OrderedFieldFacts.natCast_ne_zero (by constructive_linarith)
  have hu := inv_pow_mul (n : α) hN k
  have hb : (layer n k : α) * (fact k : α) ≤ (n : α) ^ k := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (layer_fact_le n k)
    rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_pow] at this; exact this
  have hu0 : 0 ≤ (1 / (n : α)) ^ k :=
    OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.one_div_nonneg OrderedFieldFacts.natCast_nonneg)
  have h := OrderedFieldFacts.mul_le_mul_of_nonneg_right hb hu0
  apply OrderedFieldFacts.le_div_of_mul_le (fact_cast_pos k)
  unfold wt
  generalize (1 / (n : α)) ^ k = u at *
  generalize (n : α) ^ k = P at *
  generalize (layer n k : α) = C at *
  generalize (fact k : α) = K at *
  calc C * u * K = C * K * u := by constructive_ring
    _ ≤ P * u := h
    _ = 1 := by rw [OrderedFieldFacts.mul_comm]; exact hu

/-- **Each layer is at least 1/k! minus its collisions.** 1/k! ≤ C(n,k)/nᵏ + C(k,2)/(n·k!). -/
theorem wt_ge (n k : Nat) (hn : 1 ≤ n) (hk : k ≤ n) :
    1 / (fact k : α) ≤ wt n k + (tri k : α) / ((n : α) * (fact k : α)) := by
  have hN0 : (0 : α) < (n : α) := OrderedFieldFacts.natCast_pos.mpr (by constructive_linarith)
  have hN : (n : α) ≠ 0 := OrderedFieldFacts.ne_of_gt hN0
  have hK := fact_cast_pos (α := α) k
  have hu := inv_pow_mul (n : α) hN k
  have hc : (n : α) * (n : α) ^ k ≤ (n : α) * ((layer n k : α) * (fact k : α)) + (tri k : α) * (n : α) ^ k := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (collisions n k hk)
    rw [← layer_mul_fact] at this
    rw [OrderedFieldFacts.natCast_add] at this
    repeat rw [OrderedFieldFacts.natCast_mul] at this
    repeat rw [OrderedFieldFacts.natCast_pow] at this
    exact this
  have hu0 : 0 ≤ (1 / (n : α)) ^ k :=
    OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.one_div_nonneg OrderedFieldFacts.natCast_nonneg)
  have h := OrderedFieldFacts.mul_le_mul_of_nonneg_right hc hu0
  have hK1 : 1 / (fact k : α) * (fact k : α) = 1 := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt hK)
  have hNK : 0 < (n : α) * (fact k : α) := OrderedFieldFacts.mul_pos hN0 hK
  have key : (1 / (fact k : α) - wt n k) * ((n : α) * (fact k : α)) ≤ (tri k : α) := by
    unfold wt
    generalize (1 / (n : α)) ^ k = u at *
    generalize (n : α) ^ k = P at *
    generalize 1 / (fact k : α) = r at *
    generalize (layer n k : α) = C at *
    generalize (fact k : α) = K at *
    generalize (tri k : α) = T at *
    generalize (n : α) = N at *
    have e1 : N * P * u = N := by
      rw [show N * P * u = N * (u * P) by constructive_ring, hu]; constructive_ring
    have e2 : (N * (C * K) + T * P) * u = N * C * K * u + T := by
      rw [show (N * (C * K) + T * P) * u = N * C * K * u + T * (u * P) by constructive_ring, hu]; constructive_ring
    have e3 : (r - C * u) * (N * K) = N * (r * K) - N * C * K * u := by constructive_ring
    rw [e3, hK1]; rw [e1, e2] at h; constructive_linarith
  have := OrderedFieldFacts.le_div_of_mul_le hNK key
  constructive_linarith

/-- The partial sums of e: s N = 1/0! + 1/1! + … + 1/N!. -/
def s (N : Nat) : α := rsum (fun k => 1 / (fact k : α)) (N + 1)

/-- The upper partner: u N = s N + 1/(N!·N). -/
def u (N : Nat) : α := s N + 1 / ((fact N : α) * (N : α))

theorem stair_le_s (n : Nat) (hn : 1 ≤ n) : stair n ≤ (s n : α) := by
  rw [stair_eq_cube]
  exact rsum_le _ _ _ (fun k _ => wt_le n k hn)

theorem s_bound : ∀ N, s N ≤ 3 - 2 / (2 : α) ^ N
  | 0 => by
    show (0 : α) + 1 / ((1 : Nat) : α) ≤ 3 - 2 / (2 : α) ^ 0
    rw [Semiring.natCast_one, OrderedFieldFacts.pow_zero, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]
    have h1 : (1 : α)⁻¹ = 1 := by
      have := OrderedFieldFacts.inv_mul_cancel (1 : α) (OrderedFieldFacts.ne_of_gt OrderedFieldFacts.zero_lt_one)
      rw [OrderedFieldFacts.mul_one] at this; exact this
    rw [h1]; constructive_linarith
  | N + 1 => by
    have ih : s N ≤ (3 : α) - 2 / (2 : α) ^ N := s_bound N
    have h2 : (0 : α) < 2 := by constructive_linarith
    have hP : (0 : α) < (2 : α) ^ N := OrderedFieldFacts.pow_pos h2
    have hf : 1 / (fact (N + 1) : α) ≤ 1 / (2 : α) ^ N := by
      apply OrderedFieldFacts.one_div_le_one_div hP
      have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (pow2_le_fact N)
      rw [OrderedFieldFacts.natCast_pow, ← Semiring.ofNat_eq_natCast] at this; exact this
    show rsum (fun k => 1 / (fact k : α)) (N + 1) + 1 / (fact (N + 1) : α) ≤ 3 - 2 / (2 : α) ^ (N + 1)
    have hs : s N = rsum (fun k => 1 / (fact k : α)) (N + 1) := rfl
    rw [← hs, OrderedFieldFacts.pow_succ]
    have hP0 : (2 : α) ^ N ≠ 0 := OrderedFieldFacts.ne_of_gt hP
    generalize (2 : α) ^ N = P at *
    generalize 1 / (fact (N + 1) : α) = r at *
    have e : 2 / (P * 2) = 1 * P⁻¹ := by
      rw [OrderedFieldFacts.div_def, OrderedFieldFacts.inv_mul_rev,
        show (2 : α) * (2⁻¹ * P⁻¹) = (2 * 2⁻¹) * P⁻¹ by constructive_ring,
        OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt h2)]
    rw [e]; rw [OrderedFieldFacts.div_def] at ih hf
    constructive_linarith

/-- **The partial sums never reach 3.** -/
theorem s_lt_three (N : Nat) : s N < (3 : α) := by
  have h := s_bound (α := α) N
  have hP : (0 : α) < (2 : α) ^ N := OrderedFieldFacts.pow_pos (by constructive_linarith)
  have : (0 : α) < 2 / (2 : α) ^ N := by
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.inv_pos_of_pos hP)
  constructive_linarith

theorem s_mono {N M : Nat} (h : N ≤ M) : s N ≤ (s M : α) :=
  rsum_mono _ (fun k => OrderedFieldFacts.one_div_nonneg (OrderedFieldFacts.le_of_lt (fact_cast_pos k)))
    (by constructive_linarith)

theorem s_le_u (N : Nat) : s N ≤ (u N : α) := by
  unfold u
  have : (0 : α) ≤ 1 / ((fact N : α) * (N : α)) :=
    OrderedFieldFacts.one_div_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt (fact_cast_pos N))
      OrderedFieldFacts.natCast_nonneg)
  constructive_linarith

/-- **The upper partner only comes down.** u (N+1) ≤ u N for N ≥ 1. -/
theorem u_step (N : Nat) (hN : 1 ≤ N) : u (N + 1) ≤ (u N : α) := by
  have hF := fact_cast_pos (α := α) N
  have hN1 : (1 : α) ≤ (N : α) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) hN; rwa [Semiring.natCast_one] at this
  show rsum (fun k => 1 / (fact k : α)) (N + 1) + 1 / (fact (N + 1) : α)
      + 1 / ((fact (N + 1) : α) * ((N + 1 : Nat) : α))
      ≤ rsum (fun k => 1 / (fact k : α)) (N + 1) + 1 / ((fact N : α) * (N : α))
  have e : (fact (N + 1) : α) = ((N : α) + 1) * (fact N : α) := by
    show (((N + 1) * fact N : Nat) : α) = _
    rw [OrderedFieldFacts.natCast_mul, Semiring.natCast_succ]
  have e2 : ((N + 1 : Nat) : α) = (N : α) + 1 := Semiring.natCast_succ N
  rw [e, e2]
  generalize (fact N : α) = F at *
  generalize (N : α) = x at *
  have hx1 : (0 : α) < x + 1 := by constructive_linarith
  have hx0 : (0 : α) < x := by constructive_linarith
  have hi : (x + 1) * (x + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hx1)
  have hf : F * F⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hF)
  have hi0 : (0 : α) ≤ (x + 1)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hx1)
  have hA : 1 / ((x + 1) * F) = F⁻¹ * (x + 1)⁻¹ := by
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.inv_mul_rev]
  have hB : 1 / ((x + 1) * F * (x + 1)) = (x + 1)⁻¹ * (F⁻¹ * (x + 1)⁻¹) := by
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.inv_mul_rev,
      OrderedFieldFacts.inv_mul_rev]
  generalize (x + 1)⁻¹ = i at *
  generalize F⁻¹ = f at *
  have hgoal : (1 / ((x + 1) * F) + 1 / ((x + 1) * F * (x + 1))) * (F * x) ≤ 1 := by
    rw [hA, hB]
    have hxi : x * i = 1 - i := by
      have : x * i + i = 1 := by rw [show x * i + i = (x + 1) * i by constructive_ring]; exact hi
      constructive_linarith
    have hii := OrderedFieldFacts.mul_nonneg hi0 hi0
    rw [show (f * i + i * (f * i)) * (F * x) = (F * f) * (x * i + (x * i) * i) by constructive_ring, hf, hxi]
    constructive_linarith
  have hFx : 0 < F * x := OrderedFieldFacts.mul_pos hF hx0
  have := OrderedFieldFacts.le_div_of_mul_le hFx hgoal
  constructive_linarith

theorem u_anti {N M : Nat} (hN : 1 ≤ N) (h : N ≤ M) : u M ≤ (u N : α) := by
  induction M with
  | zero => constructive_linarith
  | succ M ih =>
    rcases Nat.lt_or_ge N (M + 1) with hm | hm
    · exact OrderedFieldFacts.le_trans (u_step M (by constructive_linarith)) (ih (by constructive_linarith))
    · have : N = M + 1 := by constructive_linarith
      subst this; exact OrderedFieldFacts.le_refl

/-- **The ceiling.** Every step of the staircase sits under every u N. -/
theorem stair_le_u (n N : Nat) (hn : 1 ≤ n) (hN : 1 ≤ N) : stair n ≤ (u N : α) := by
  rcases Nat.le_total n N with h | h
  · exact OrderedFieldFacts.le_trans (stair_le_s n hn) (OrderedFieldFacts.le_trans (s_mono h) (s_le_u N))
  · exact OrderedFieldFacts.le_trans (stair_le_s n hn) (OrderedFieldFacts.le_trans (s_le_u n) (u_anti hN h))

/-- **The floor.** For n ≥ N, the staircase is within 3·C(N,2)/n of s N. -/
theorem s_le_stair (n N : Nat) (hn : 1 ≤ n) (hNn : N ≤ n) :
    s N - 3 * (tri N : α) / (n : α) ≤ stair n := by
  have hN0 : (0 : α) < (n : α) := OrderedFieldFacts.natCast_pos.mpr (by constructive_linarith)
  have hni : (0 : α) ≤ (n : α)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hN0)
  obtain ⟨c, hc⟩ : ∃ c : α, c = (tri N : α) / (n : α) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc, OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_nonneg OrderedFieldFacts.natCast_nonneg hni
  -- drop the layers above N
  have h1 : rsum (wt n) (N + 1) ≤ (stair n : α) := by
    rw [stair_eq_cube]; exact rsum_mono _ (wt_nonneg n) (by constructive_linarith)
  -- each kept layer is at least 1/k! - c/k!
  have h2 : rsum (fun k => 1 / (fact k : α) + (-c) * (1 / (fact k : α))) (N + 1) ≤ rsum (wt n) (N + 1) := by
    apply rsum_le
    intro k hk
    have hg := wt_ge (α := α) n k hn (by constructive_linarith)
    have hK := fact_cast_pos (α := α) k
    have ht : (tri k : α) / ((n : α) * (fact k : α)) ≤ c * (1 / (fact k : α)) := by
      have htk : (tri k : α) ≤ (tri N : α) :=
        OrderedFieldFacts.natCast_le_natCast_of_le (tri_mono (by constructive_linarith))
      have hKi : (0 : α) ≤ (fact k : α)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hK)
      rw [hc, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def,
        OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.one_mul,
        show (tri N : α) * (n : α)⁻¹ * (fact k : α)⁻¹ = (tri N : α) * ((fact k : α)⁻¹ * (n : α)⁻¹) by constructive_ring]
      exact OrderedFieldFacts.mul_le_mul_of_nonneg_right htk (OrderedFieldFacts.mul_nonneg hKi hni)
    constructive_linarith
  rw [rsum_add, rsum_mul] at h2
  have hs : rsum (fun k => 1 / (fact k : α)) (N + 1) = s N := rfl
  rw [hs] at h2
  have h3 := s_lt_three (α := α) N
  have h4 : c * s N ≤ c * 3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt h3) hc0
  have e : 3 * (tri N : α) / (n : α) = c * 3 := by
    rw [hc, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring
  rw [e]
  constructive_linarith

/-- Cancelling a positive factor keeps a strict bound: a·c < b·c with c ≥ 0 gives a < b. -/
theorem lt_of_mul_lt_mul_right {a b c : α} (h : a * c < b * c) (hc : 0 ≤ c) : a < b :=
  OrderedFieldFacts.lt_of_le_imp_false fun hba =>
    OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le h (OrderedFieldFacts.mul_le_mul_of_nonneg_right hba hc))

/-- **The staircase climbs.** (1 + 1/n)ⁿ < (1 + 1/(n+1))ⁿ⁺¹ for n ≥ 1. -/
theorem stair_lt_succ (n : Nat) (hn : 1 ≤ n) : stair n < (stair (n + 1) : α) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
  have cast2 : ∀ j : Nat, ((j + 1 : Nat) : α) * (1 + 1 / ((j + 1 : Nat) : α)) = ((j + 2 : Nat) : α) := by
    intro j
    have hj : ((j + 1 : Nat) : α) ≠ 0 := OrderedFieldFacts.natCast_ne_zero (by constructive_linarith)
    rw [show j + 2 = (j + 1) + 1 from rfl, Semiring.natCast_succ (j + 1),
      show ((j + 1 : Nat) : α) * (1 + 1 / ((j + 1 : Nat) : α)) = ((j + 1 : Nat) : α) + 1 / ((j + 1 : Nat) : α) * ((j + 1 : Nat) : α) by
        constructive_ring,
      OrderedFieldFacts.div_mul_cancel hj]
  have hA : stair (m + 1) * ((m + 1 : Nat) : α) ^ (m + 1) = ((m + 2 : Nat) : α) ^ (m + 1) := by
    unfold stair; rw [← OrderedFieldFacts.mul_pow, OrderedFieldFacts.mul_comm, cast2]
  have hB : stair (m + 2) * ((m + 2 : Nat) : α) ^ (m + 2) = ((m + 3 : Nat) : α) ^ (m + 2) := by
    unfold stair; rw [← OrderedFieldFacts.mul_pow, OrderedFieldFacts.mul_comm, cast2 (m + 1)]
  have hnat := OrderedFieldFacts.natCast_lt_natCast_of_lt (α := α) (stair_nat_lt m)
  rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_pow, OrderedFieldFacts.natCast_pow,
    OrderedFieldFacts.natCast_pow] at hnat
  have e : ((m + 2 : Nat) : α) ^ (2 * (m + 1) + 1) = ((m + 2 : Nat) : α) ^ (m + 1) * ((m + 2 : Nat) : α) ^ (m + 2) := by
    rw [← OrderedFieldFacts.pow_add]; congr 1; constructive_linarith
  rw [e, ← hA, ← hB] at hnat
  have hP : (0 : α) < ((m + 1 : Nat) : α) ^ (m + 1) :=
    OrderedFieldFacts.pow_pos (OrderedFieldFacts.natCast_pos.mpr (by constructive_linarith))
  have hS : (0 : α) < ((m + 2 : Nat) : α) ^ (m + 2) :=
    OrderedFieldFacts.pow_pos (OrderedFieldFacts.natCast_pos.mpr (by constructive_linarith))
  have hPS := OrderedFieldFacts.mul_pos hP hS
  apply lt_of_mul_lt_mul_right (c := ((m + 1 : Nat) : α) ^ (m + 1) * ((m + 2 : Nat) : α) ^ (m + 2)) _
    (OrderedFieldFacts.le_of_lt hPS)
  generalize ((m + 1 : Nat) : α) ^ (m + 1) = P at *
  generalize ((m + 2 : Nat) : α) ^ (m + 2) = S at *
  generalize ((m + 3 : Nat) : α) ^ (m + 2) = T at *
  rw [show stair (m + 1) * (P * S) = stair (m + 1) * P * S by constructive_ring,
    show stair (m + 1 + 1) * (P * S) = P * (stair (m + 2) * S) by constructive_ring]
  exact hnat

end Order

/-! Cached values (docs/CACHED-VALUES.md): computed once here, by the kernel, and cited by name after. -/
/-- Cached: e's lower cut at N = 10 is s 10 = 9864101/3628800 = 2.71828180…. -/
theorem cached_e_lower_cut_s_at_10 : (s 10 : Moves.Fraction) = 9864101 / 3628800 := by decide +kernel
/-- Cached: e's upper cut at N = 10 is u 10 = 4697191/1728000 = 2.71828182…. -/
theorem cached_e_upper_cut_u_at_10 : (u 10 : Moves.Fraction) = 4697191 / 1728000 := by decide +kernel

/-! ## Small checks, computed exactly by the kernel -/

/-- Layer k of the 100-cube against 1/k!: k = 3 gives 0.9702/6 versus 1/6. -/
example : (wt 100 3 : Rat) = 4851 / 30000 := by decide +kernel
/-- e is trapped: s 10 = 2.71828180… and u 10 = 2.71828183…. -/
example : (27182818 / 10000000 : Moves.Fraction) < s 10 ∧ (u 10 : Moves.Fraction) < 27182819 / 10000000 := by
  rw [cached_e_lower_cut_s_at_10, cached_e_upper_cut_u_at_10]; decide +kernel
/-- The staircase at n = 100 is about 2.7048. -/
example : (2704 / 1000 : Rat) < stair 100 ∧ (stair 100 : Rat) < 2705 / 1000 := by decide +kernel

end CircleOp.E
