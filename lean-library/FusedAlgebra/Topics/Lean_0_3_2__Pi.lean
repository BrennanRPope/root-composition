/-
  Fused Hyperoperation Algebra: pi from the circle operation (called mult-add before 1.0).
  ===============================================

  Core Lean 4 only (no mathlib), no `sorry`, only Lean's standard axioms.
  COMPILED with Lean 4.37.0-rc1 against the shared library's FusedAlgebra.Lean_0_1__Base
  (Nov 25, 2026). Companion page and checks: ../pi_checks.py, ../constants_hunt.py.
  To fold into the library: copy to lean-library/FusedAlgebra/Topics/Lean_0_3_2__Pi.lean,
  add `FusedAlgebra.Topics.Lean_0_3_2__Pi` to FusedAlgebra.lean's imports, run bash build.sh.

  The picture. The circle operation a ◯ b = a + b + ab = (1+a)(1+b) − 1, over the Gaussian
  numbers. The turning law (landscape point p = 0, q = 1) is slope addition
  x ⊕ y = (x + y)/(1 − xy). The lens 1 + a = (1 + ix)/(1 − ix) turns the turning
  law into the circle operation, and it puts every real slope on the circle |1 + a| = 1:
  the circle of radius 1 around the wall −1. That circle meets the real line at
  exactly two points: 0 (the identity) and −2 (the parity point, slope = ∞).
  pi is how far the turning flow runs from 0 to −2, measured in the operation's own
  units (half of the circle operation's period 2πi).

  Proved here (all exact, no analysis):
  * The gaussian circle operation: lift, commutative, associative, identity 0.
  * The lens: slope addition on pairs (num, den) IS multiplication of den + i·num;
    the conjugate lift multiplies too, so 1 + a(x ⊕ y) = (1 + a(x))(1 + a(y)).
  * The circle |1 + a| = 1 is closed under the circle operation (norms multiply).
  * On the real line, the circle is exactly {0, −2}; and the slope ∞ lands on −2.
  * The quarter step a = −1 + i: a ◯ a = −2 and four copies make 0
    (slope 1 ⊕ 1 = 2/0 = ∞, four slope-1 steps come back to 0).
  * Machin (1706) and the other three two-term identities Størmer (1899) proved are
    the only ones, as exact Gaussian circle-operation identities: four steps of i/5 and one
    step back of i/239 land exactly on the 45° ray.
  * Step counting: 32 circle-operation steps of i/10 pass the far side (−2 side), 31 do not;
    315 steps of i/100. So the counts 3.2, 3.15 head for pi from the circle operation alone.
  * Gregory sums nest: for 0 ≤ x ≤ 1, the even partial sums climb, the odd ones
    fall, and each odd one sits above each even one (nested intervals).
  * Kernel check: the Machin combination of Gregory sums traps a number between
    3.14159265358979323846264338327950288419716939937510 and …511.

  NOT proved here (core Lean has no reals, limits or trigonometry):
  * that these nested intervals close on pi = the half-period of the turning law,
    i.e. that Im log(1 + ix) = arctan x and arctan 1 = π/4. That is classical
    (Gregory 1671, Leibniz 1674, Machin 1706) and checked numerically to 1000
    digits in ../pi_checks.py.

  LIBRARY NOTE: copied from pi/lean/PiFromMultAdd.lean (Nov 25) as Topics/Lean_0_3_2__Pi.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace PiCircle
open CircleOp

/-! ## 1. Gaussian integers and the circle operation on them -/

/-- a Gaussian integer re + i·im -/
structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr

@[ext] theorem G.ext' {a b : G} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

def G.add (a b : G) : G := ⟨a.re + b.re, a.im + b.im⟩
def G.mul (a b : G) : G := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def G.one : G := ⟨1, 0⟩
def G.zero : G := ⟨0, 0⟩
def G.conj (a : G) : G := ⟨a.re, -a.im⟩
/-- squared length |a|² -/
def G.norm (a : G) : Int := a.re * a.re + a.im * a.im

/-- The gaussian circle operation a ◯ b = a + b + ab -/
def gma (a b : G) : G := G.add (G.add a b) (G.mul a b)

/-- circle power: n copies of a combined together by the circle operation -/
def gpow (a : G) : Nat → G
  | 0 => G.zero
  | n + 1 => gma (gpow a n) a

/-- ordinary power of a Gaussian integer -/
def G.pow (a : G) : Nat → G
  | 0 => G.one
  | n + 1 => G.mul (G.pow a n) a

theorem gma_lift (a b : G) : G.add G.one (gma a b) = G.mul (G.add G.one a) (G.add G.one b) := by
  ext <;> simp [gma, G.add, G.mul, G.one] <;> constructive_ring

theorem gma_comm (a b : G) : gma a b = gma b a := by
  ext <;> simp [gma, G.add, G.mul] <;> constructive_ring

theorem gma_assoc (a b c : G) : gma (gma a b) c = gma a (gma b c) := by
  ext <;> simp [gma, G.add, G.mul] <;> constructive_ring

theorem gma_zero (a : G) : gma a G.zero = a := by
  ext <;> simp [gma, G.add, G.mul, G.zero]

theorem mul_assoc' (a b c : G) : G.mul (G.mul a b) c = G.mul a (G.mul b c) := by
  ext <;> simp [G.mul] <;> constructive_ring

/-- the lift of a circle power is an ordinary power: 1 + a^(◯n) = (1 + a)ⁿ -/
theorem gpow_lift (a : G) (n : Nat) : G.add G.one (gpow a n) = G.pow (G.add G.one a) n := by
  induction n with
  | zero => ext <;> simp [gpow, G.pow, G.add, G.one, G.zero]
  | succ n ih => rw [gpow, G.pow, gma_lift, ih]

/-! ## 2. The circle around the wall -/

/-- lengths multiply (Brahmagupta–Fibonacci) -/
theorem norm_mul (a b : G) : G.norm (G.mul a b) = G.norm a * G.norm b := by
  simp [G.norm, G.mul]; constructive_ring

theorem norm_conj (a : G) : G.norm (G.conj a) = G.norm a := by
  simp [G.norm, G.conj]; constructive_ring

/-- the circle |1 + a| = 1 (centre: the wall −1, radius 1) is closed under the circle operation -/
theorem circle_closed (a b : G) (ha : G.norm (G.add G.one a) = 1) (hb : G.norm (G.add G.one b) = 1) :
    G.norm (G.add G.one (gma a b)) = 1 := by
  rw [gma_lift, norm_mul, ha, hb]; rfl

section CircleRealPoints
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] OrderedFieldFacts.decEqOfDecLE

/-- On an ordered line (the fractions, say), the circle (1 + x)² = 1 is exactly the two points 0 and −2. -/
theorem circle_real_points (x : α) : (1 + x) * (1 + x) = 1 ↔ x = 0 ∨ x = -2 := by
  constructor
  · intro h
    have h2 : x * (x + 2) = 0 := calc x * (x + 2) = (1 + x) * (1 + x) - 1 := by constructive_ring
      _ = 0 := by rw [h]; constructive_ring
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (calc x = (x + 2) - 2 := by constructive_ring
        _ = -2 := by rw [h3]; constructive_ring)
  · rintro (h | h) <;> subst h <;> constructive_ring

/-- in circle-operation units: x ◯ x = 0 (a half turn twice is a full turn) exactly at 0 and −2 -/
theorem circ_self_zero (x : α) : circ x x = 0 ↔ x = 0 ∨ x = -2 := by
  rw [← circle_real_points]; unfold circ; constructor <;> intro h <;> constructive_linarith

end CircleRealPoints

/-! ## 3. The lens: the turning law is the circle operation

  A slope x = num/den is kept as a pair, so ∞ = (n, 0) is an ordinary pair.
  Slope addition (x + y)/(1 − xy) on pairs: (p, q) ⊕ (r, s) = (ps + rq, qs − pr). -/

structure Slope where
  num : Int
  den : Int
deriving DecidableEq, Repr

def tl (x y : Slope) : Slope := ⟨x.num * y.den + y.num * x.den, x.den * y.den - x.num * y.num⟩

/-- the Gaussian number den + i·num that a slope stands for (its lift is this over its conjugate) -/
def toG (x : Slope) : G := ⟨x.den, x.num⟩

/-- THE LENS. Slope addition is exactly Gaussian multiplication. -/
theorem lens (x y : Slope) : toG (tl x y) = G.mul (toG x) (toG y) := by
  ext <;> simp [toG, tl, G.mul] <;> constructive_ring

/-- and the conjugates multiply the same way, so the lift W/W̄ of a sum is the product of
    the lifts: 1 + a(x ⊕ y) = (1 + a(x))·(1 + a(y)), i.e. a(x ⊕ y) = a(x) ◯ a(y). -/
theorem lens_conj (x y : Slope) : G.conj (toG (tl x y)) = G.mul (G.conj (toG x)) (G.conj (toG y)) := by
  ext <;> simp [toG, tl, G.mul, G.conj] <;> constructive_ring

/-- every real slope lands on the circle: W and W̄ have the same length, so |W/W̄| = 1 -/
theorem lens_on_circle (x : Slope) : G.norm (toG x) = G.norm (G.conj (toG x)) := (norm_conj _).symm

/-- slope 0 lands on the identity: W = W̄, lift 1, a = 0 -/
theorem lens_zero (d : Int) : toG ⟨0, d⟩ = G.conj (toG ⟨0, d⟩) := by
  ext <;> simp [toG, G.conj]

/-- slope ∞ lands on the parity point: W = −W̄, lift −1, a = −2 -/
theorem lens_infinity (n : Int) : toG ⟨n, 0⟩ = G.mul ⟨-1, 0⟩ (G.conj (toG ⟨n, 0⟩)) := by
  ext <;> simp [toG, G.conj, G.mul]

/-! ## 4. The quarter step -/

/-- a = −1 + i, the lens image of slope 1 (a quarter of the way round) -/
def q4 : G := ⟨-1, 1⟩

theorem quarter_twice : gma q4 q4 = ⟨-2, 0⟩ := by decide
theorem quarter_four : gpow q4 4 = G.zero := by decide
theorem quarter_on_circle : G.norm (G.add G.one q4) = 1 := by decide
/-- the same in slopes: 1 ⊕ 1 = 2/0 = ∞, and four steps of slope 1 come back to slope 0 -/
theorem slope_one_twice : tl ⟨1, 1⟩ ⟨1, 1⟩ = ⟨2, 0⟩ := by decide
theorem slope_one_four : tl (tl (tl ⟨1, 1⟩ ⟨1, 1⟩) ⟨1, 1⟩) ⟨1, 1⟩ = ⟨0, -4⟩ := by decide
/-- the parity point is its own way back: (−2) ◯ (−2) = 0 -/
theorem parity_twice {R : Type} [Lean.Grind.CommRing R] : circ (-2 : R) (-2) = 0 := neg_two_circ_neg_two

/-! ## 5. Steps that land exactly on the eighth turn (the 45° ray, slope 1)

  Circle-operation steps of i/m are, after scaling by m, the Gaussian numbers m + i.
  A mix of steps lands on the 45° ray when the product is k·(1 + i), k > 0. -/

/-- Machin (1706): four steps of i/5, one step back of i/239 -/
theorem machin : G.mul (G.pow ⟨5, 1⟩ 4) ⟨239, -1⟩ = ⟨114244, 114244⟩ := by decide
/-- Euler: one step of i/2, one of i/3 -/
theorem euler : G.mul ⟨2, 1⟩ ⟨3, 1⟩ = ⟨5, 5⟩ := by decide
/-- Hermann: two steps of i/2, one back of i/7 -/
theorem hermann : G.mul (G.pow ⟨2, 1⟩ 2) ⟨7, -1⟩ = ⟨25, 25⟩ := by decide
/-- Hutton: two steps of i/3, one of i/7 -/
theorem hutton : G.mul (G.pow ⟨3, 1⟩ 2) ⟨7, 1⟩ = ⟨50, 50⟩ := by decide

/-- Machin again, in the turning law itself: 1/5 ⊕ 1/5 ⊕ 1/5 ⊕ 1/5 ⊕ (−1/239) = 1 -/
theorem machin_slopes :
    tl (tl (tl (tl ⟨1, 5⟩ ⟨1, 5⟩) ⟨1, 5⟩) ⟨1, 5⟩) ⟨-1, 239⟩ = ⟨114244, 114244⟩ := by decide

/-! ## 6. Counting tiny turning steps until we pass the far side

  (1 + i/n)^m = (n + i)^m / n^m, so the sign of the imaginary part of (n + i)^m tells
  which side of the real line m circle-operation steps of i/n have reached. -/

/-- the first m ≤ fuel at which (n + i)^m has negative imaginary part (0 if none) -/
def firstCross (n : Int) : Nat → Nat → G → Nat
  | 0, _, _ => 0
  | fuel + 1, m, z =>
      let z' := G.mul z ⟨n, 1⟩
      if z'.im < 0 then m + 1 else firstCross n fuel (m + 1) z'

/-- 32 steps of i/10 pass −2; 31 do not -/
theorem cross_10 : firstCross 10 100 0 G.one = 32 := by decide +kernel
/-- 315 steps of i/100 -/
theorem cross_100 : firstCross 100 1000 0 G.one = 315 := by decide +kernel
/-- 3142 steps of i/1000 -/
theorem cross_1000 : firstCross 1000 4000 0 G.one = 3142 := by decide +kernel

/-! ## 7. The circle operation's logarithm, Gregory's sums, and nested intervals

  The way back from the circle operation to addition is L(a) = a − a²/2 + a³/3 − …  At a = i·x its
  imaginary part is x − x³/3 + x⁵/5 − … (Gregory's series). -/

section OrderedField
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (le_refl le_trans)

/-- Gregory's k-th term x^(2k+1)/(2k+1), in any ordered field (the fractions are the usual setting) -/
def gt (x : α) (k : Nat) : α := x ^ (2 * k + 1) / ((2 * k + 1 : Nat) : α)

/-- Gregory's partial sums: Σ_{k<n} (−1)^k x^(2k+1)/(2k+1) -/
def greg (x : α) : Nat → α
  | 0 => 0
  | n + 1 => greg x n + (-1) ^ n * gt x n

/-- `greg` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem greg_eq_aggregate (x : α) (n : Nat) : greg x n = (CircleOp.chain 0 ((List.range n).map (fun i => (-1) ^ i * gt x i))).aggregate :=
  Moves.running_sum_eq_aggregate (greg x) _ rfl (fun _ => rfl) n

/-- a'/d ≤ a/b when 0 < b ≤ d and 0 ≤ a' ≤ a: a'/d times b stays under a'/d times d = a' ≤ a -/
theorem div_le_div_of {a a' b d : α} (hb : 0 < b) (hbd : b ≤ d) (ha' : 0 ≤ a') (haa : a' ≤ a) :
    a' / d ≤ a / b := by
  have hd : 0 < d := OrderedFieldFacts.lt_of_lt_of_le hb hbd
  have hq : 0 ≤ a' / d := by
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_nonneg ha' (OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hd))
  apply OrderedFieldFacts.le_div_of_mul_le hb
  have h := OrderedFieldFacts.mul_le_mul_of_nonneg_left hbd hq
  rw [OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt hd)] at h
  exact le_trans h haa

-- `neg_one_pow_even`: same statement as `Moves.Limits.neg_one_pow_even`, kept there (one proof per fact, Dec 17, 2026).

-- `neg_one_pow_odd`: same statement as `Moves.Limits.neg_one_pow_odd`, kept there (one proof per fact, Dec 17, 2026).

/-- 2k + 1 > 0, read in the field -/
private theorem odd_pos (k : Nat) : (0 : α) < ((2 * k + 1 : Nat) : α) :=
  OrderedFieldFacts.natCast_pos.mpr (Nat.succ_pos _)

theorem gt_nonneg (x : α) (h0 : 0 ≤ x) (k : Nat) : 0 ≤ gt x k := by
  unfold gt
  rw [OrderedFieldFacts.div_def]
  exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.pow_nonneg h0)
    (OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt (odd_pos k)))

/-- the terms shrink for 0 ≤ x ≤ 1 -/
theorem term_shrink (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) : gt x (k + 1) ≤ gt x k := by
  unfold gt
  have hp : 0 ≤ x ^ (2 * k + 1) := OrderedFieldFacts.pow_nonneg h0
  have hx2 : x * x ≤ 1 := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 h0
    constructive_linarith
  have hpow : x ^ (2 * (k + 1) + 1) = x ^ (2 * k + 1) * (x * x) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 from rfl, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    constructive_ring
  have hle : x ^ (2 * (k + 1) + 1) ≤ x ^ (2 * k + 1) := by
    rw [hpow]
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hx2 hp
    constructive_linarith
  have hbd : ((2 * k + 1 : Nat) : α) ≤ ((2 * (k + 1) + 1 : Nat) : α) :=
    OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_add_right (2 * k + 1) 2)
  exact div_le_div_of (odd_pos k) hbd (OrderedFieldFacts.pow_nonneg h0) hle

theorem greg_two (x : α) (m : Nat) :
    greg x (2 * m + 2) = greg x (2 * m) + gt x (2 * m) - gt x (2 * m + 1) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, greg, greg, Moves.Limits.neg_one_pow_even, Moves.Limits.neg_one_pow_odd]
  constructive_ring

/-- even partial sums climb -/
theorem greg_even_up (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : Nat) :
    greg x (2 * m) ≤ greg x (2 * m + 2) := by
  rw [greg_two]
  have := term_shrink x h0 h1 (2 * m)
  constructive_linarith

/-- each odd partial sum sits above the even one before it -/
theorem greg_odd_above (x : α) (h0 : 0 ≤ x) (m : Nat) :
    greg x (2 * m) ≤ greg x (2 * m + 1) := by
  rw [greg, Moves.Limits.neg_one_pow_even]
  have := gt_nonneg x h0 (2 * m)
  constructive_linarith

/-- odd partial sums fall -/
theorem greg_odd_down (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : Nat) :
    greg x (2 * m + 3) ≤ greg x (2 * m + 1) := by
  rw [show 2 * m + 3 = (2 * m + 2) + 1 from rfl, greg, greg_two, greg,
    show 2 * m + 2 = 2 * (m + 1) by rw [Nat.mul_succ], Moves.Limits.neg_one_pow_even, Moves.Limits.neg_one_pow_even]
  have := term_shrink x h0 h1 (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by rw [Nat.mul_succ]] at this
  constructive_linarith

/-- so [even sum, odd sum] is a nested interval: every even sum sits below every odd sum -/
theorem greg_even_le_odd (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) (m n : Nat) :
    greg x (2 * m) ≤ greg x (2 * n + 1) := by
  have up : ∀ a b, a ≤ b → greg x (2 * a) ≤ greg x (2 * b) := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact le_refl
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · have := ih (Nat.le_of_lt_succ h)
        have := greg_even_up x h0 h1 b
        rw [show 2 * (b + 1) = 2 * b + 2 by rw [Nat.mul_succ]]; exact le_trans ‹_› this
      · rw [Nat.le_antisymm hab h]; exact le_refl
  have down : ∀ a b, a ≤ b → greg x (2 * b + 1) ≤ greg x (2 * a + 1) := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact le_refl
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · have := ih (Nat.le_of_lt_succ h)
        have := greg_odd_down x h0 h1 b
        rw [show 2 * (b + 1) + 1 = 2 * b + 3 by rw [Nat.mul_succ]]; exact le_trans this ‹_›
      · rw [Nat.le_antisymm hab h]; exact le_refl
  rcases Nat.lt_or_ge m n with h | h
  · exact le_trans (up m n (Nat.le_of_lt h)) (greg_odd_above x h0 n)
  · exact le_trans (greg_odd_above x h0 m) (down n m h)

end OrderedField

/-! ## 8. The Machin interval, computed by the kernel

  Lower: 16·(even sum at 1/5) − 4·(odd sum at 1/239); upper: the other way round.
  With 44 and 45 terms the two ends agree to 61 digits. -/

section MachinBrackets
open Lean.Grind

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- The lower end of the Machin bracket after N rounds, in any ordered field. -/
def machinLo (N : Nat) : α := 16 * greg (1 / 5) (2 * N) - 4 * greg (1 / 239) (2 * N + 1)
/-- The upper end of the Machin bracket after N rounds, in any ordered field. -/
def machinHi (N : Nat) : α := 16 * greg (1 / 5) (2 * N + 1) - 4 * greg (1 / 239) (2 * N)

/-- One over a whole number above zero lies between 0 and 1: 0 ≤ 1/(k + 1) ≤ 1. -/
theorem one_div_succ_bounds (k : Nat) : (0 : α) ≤ 1 / (OfNat.ofNat (k + 1) : α) ∧ 1 / (OfNat.ofNat (k + 1) : α) ≤ 1 := by
  have hp : (0 : α) < OfNat.ofNat (k + 1) := OrderedFieldFacts.ofNat_pos k
  have hne : (OfNat.ofNat (k + 1) : α) ≠ 0 := OrderedFieldFacts.ne_of_gt hp
  have hi : (0 : α) ≤ (OfNat.ofNat (k + 1) : α)⁻¹ := OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hp)
  have e : (1 : α) / (OfNat.ofNat (k + 1) : α) = (OfNat.ofNat (k + 1) : α)⁻¹ := by
    rw [Field.div_eq_mul_inv]; constructive_ring
  have h1 : (1 : α) ≤ OfNat.ofNat (k + 1) := by
    have := OrderedFieldFacts.ofNat_nonneg (α := α) k
    have e2 : (OfNat.ofNat (k + 1) : α) = (OfNat.ofNat k : α) + 1 := by
      exact Semiring.ofNat_succ k
    constructive_linarith
  rw [e]
  refine ⟨hi, ?_⟩
  have m : (OfNat.ofNat (k + 1) : α)⁻¹ * 1 ≤ (OfNat.ofNat (k + 1) : α)⁻¹ * OfNat.ofNat (k + 1) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 hi
  rw [Field.inv_mul_cancel hne, Lean.Grind.Semiring.mul_one] at m
  exact m

theorem machin_lo_le_hi (N : Nat) : machinLo (α := α) N ≤ machinHi N := by
  unfold machinLo machinHi
  have a := greg_odd_above (1 / 5 : α) (one_div_succ_bounds 4).1 N
  have b := greg_odd_above (1 / 239 : α) (one_div_succ_bounds 238).1 N
  constructive_linarith

/-- the Machin intervals nest: the lower end climbs and the upper end falls with N -/
theorem machin_nested (N : Nat) : machinLo (α := α) N ≤ machinLo (N + 1) ∧ machinHi (α := α) (N + 1) ≤ machinHi N := by
  unfold machinLo machinHi
  have h5 := one_div_succ_bounds (α := α) 4
  have h2 := one_div_succ_bounds (α := α) 238
  have a := greg_even_up (1 / 5 : α) h5.1 h5.2 N
  have b := greg_odd_down (1 / 239 : α) h2.1 h2.2 N
  have c := greg_odd_down (1 / 5 : α) h5.1 h5.2 N
  have d := greg_even_up (1 / 239 : α) h2.1 h2.2 N
  rw [show 2 * (N + 1) = 2 * N + 2 from rfl, show 2 * N + 2 + 1 = 2 * N + 3 from rfl]
  exact ⟨by constructive_linarith, by constructive_linarith⟩

end MachinBrackets

/-! ### The same brackets as fractions

The embedding of the fractions into any ordered field (page 9.2.5.7) carries Gregory's terms, his sums and both
Machin ends across unchanged, so a check of the ends done by computation on fractions holds in every ordered field. -/

section MachinCast
open Lean.Grind Moves

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem cast_gt (x : Fraction) (k : Nat) : Fraction.cast (α := α) (gt x k) = gt (Fraction.cast x) k := by
  unfold gt
  rw [Fraction.cast_div, Fraction.cast_pow]
  congr 1
  exact Fraction.cast_natCast (α := α) _

theorem cast_greg (x : Fraction) : ∀ n : Nat, Fraction.cast (α := α) (greg x n) = greg (Fraction.cast x) n := by
  intro n
  rw [E.eq_rsum (greg x) _ rfl (fun _ => rfl) n, E.eq_rsum (greg (Fraction.cast x)) _ rfl (fun _ => rfl) n,
    E.map_rsum (Fraction.cast (α := α)) (Fraction.cast_ofNat (α := α) 0) Fraction.cast_add]
  refine E.rsum_congr n fun k _ => ?_
  rw [Fraction.cast_mul, Fraction.cast_pow, Fraction.cast_neg, cast_gt]
  congr 3
  exact Fraction.cast_ofNat (α := α) 1

theorem cast_machinLo (N : Nat) : Fraction.cast (α := α) (machinLo N) = machinLo N := by
  unfold machinLo
  rw [Fraction.cast_sub, Fraction.cast_mul, Fraction.cast_mul, cast_greg, cast_greg, Fraction.cast_div,
    Fraction.cast_div, Fraction.cast_ofNat, Fraction.cast_ofNat, Fraction.cast_ofNat, Fraction.cast_ofNat,
    Fraction.cast_ofNat]

theorem cast_machinHi (N : Nat) : Fraction.cast (α := α) (machinHi N) = machinHi N := by
  unfold machinHi
  rw [Fraction.cast_sub, Fraction.cast_mul, Fraction.cast_mul, cast_greg, cast_greg, Fraction.cast_div,
    Fraction.cast_div, Fraction.cast_ofNat, Fraction.cast_ofNat, Fraction.cast_ofNat, Fraction.cast_ofNat,
    Fraction.cast_ofNat]

end MachinCast

/-- 50 decimals: 3.14159265358979323846264338327950288419716939937510 < lo ≤ hi < …511
    These bound two fractions, machinLo 22 and machinHi 22; that they bracket π rests on the Gregory
    series and Machin's formula, which this file does not prove (said plainly after the Dec 8, 2026 review). -/
theorem machin_50_digits :
    (314159265358979323846264338327950288419716939937510 / 10 ^ 50 : Moves.Fraction) < machinLo 22 ∧
    machinHi 22 < (314159265358979323846264338327950288419716939937511 / 10 ^ 50 : Moves.Fraction) := by
  decide +kernel

end PiCircle
