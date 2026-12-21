/-
  4.4.29.32.1 Deriving axioms 6 and 7: how far the core axioms go
  ================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no imports.

  Brennan, Dec 3, 2026: "Let's work on deriving 7 and 7", then "Yes, 6 and 7". Flagged axiom 6 says the turns at a
  cell are multiplications by its values; flagged axiom 7 says two cells combine as a product (the real tensor
  product). Here is what the operation a ∘ₖ b = a + b + k·ab (axiom 1) and the local frames (axioms 2 and 3) give
  toward each, and where each stops.

  Axiom 6 (sections 1 to 3).
    1. `right_mult_is_step`, `left_mult_is_step`, `every_slope_a_step`: with k a number that can be divided by, the
       operation's own steps at a cell (compose with b, on either side) are exactly the multiplications of its slope
       1 + k·a by slopes, in any ring where order may matter. So axiom 6 is the same statement as "a cell changes only
       by the operation's own steps" (the closure reading).
       `quarter_needs_value`: a step that, done twice, mirrors every slope has a slope that squares to −1.
       `dial_on_rung`: a rung closed under the operation holds its own dial, so a dial k = i puts i among the values.
    2. `no_quarter_on_line`, `no_four_clock`, `no_three_clock`: on a rung where sums of squares vanish only trivially
       (the real line, the rationals), no slope squares to −1, and a clock that ticks by one repeated step and comes
       back after three or four ticks only stands still or flips. A line stretches and flips; it doesn't turn.
       `split_turn_not_step`: the split rung (pairs multiplied place by place) keeps every law of the operation, and
       the map (x, y) ↦ (−y, x) is a quarter turn of its plane, but no split value multiplies like it. So the laws of
       the operation alone can't say that turns are steps: the closure reading is content, not a consequence.
    3. On the complex rung (integer pairs, dial 1): i·i = −1, four ticks of i come home, the value i − 1 is a step
       whose slope is i (`i_step_turns`), and the quarter turn moves values along the operation without being one of
       its symmetries (`turn_not_symmetry`).

  Axiom 7 (section 4), one complex cell at A and one at B, values x = x₁ + x₂·i and y = y₁ + y₂·i.
    4. `side_by_side_flat`: if the pair's values sit side by side (the direct sum, where A's values times B's are 0),
       the operation between a value at A and one at B is a plain sum: the dial drops out, so the cells can't meet
       through k·ab. `meeting_not_side_by_side`: the meeting's curved part Re(x·y) is no straight-line function of the
       side-by-side record (x₁, x₂, y₁, y₂), while it is a fixed combination of the four products xᵢ·yⱼ.
       `flip_swaps_meetings`: turning B's clock the other way swaps the meeting x·y with x·ȳ. With no shared turning
       direction (axiom 2), a record has to hold both. `products_from_two_meetings`: the two meetings give back all four
       products (2 can be divided by), and `products_independent`: the four products obey no linear relation.
       `one_meeting_misses`: x·y alone determines no product. So the smallest record that holds every meeting
       linearly and doesn't presume the two clocks turn the same way is the four products: the real tensor product
       C ⊗_ℝ C. Linearity is the assumption this leans on; the side-by-side record keeps all the information too, just
       not linearly.

  The commutator, AB − BA (section 5; Brennan, Dec 3, 2026: "Look at commutator").
    5. `circ_order_gap`: where values need not commute, a ∘ₖ b − b ∘ₖ a = k·(ab − ba): the operation's order gap is the
       ring's commutator times the dial, nothing more. `same_dial_commute`: the line maps x ↦ (1 + k·a)·x + a of one
       dial all commute (they share the fixed point −1/k, `same_dial_fixed`), so one dial never feels order.
       `cross_dial_gap`: maps from dials k and j differ in order by a pure shift, (k − j)·a·b, the k·ab term again, and
       a shift never turns. `stretch_commutator_is_turn`: in the plane, two stretches (symmetric maps, along any axes)
       done in opposite orders differ by c·J, a multiple of the quarter turn J, and `J_sq`: J·J = −1.
       `circ_stretch_gap`: so the operation's order gap between two stretch-valued cells is k·c·J.
       `commutator_trace_zero`, `no_scalar_commutator`: a commutator has trace 0, so it is never a nonzero multiple of
       1 (2 can be divided by): the textbook [x, p] = iħ·1 needs infinitely many dimensions. `commutes_with_J`: the
       maps that commute with J are exactly a + b·J, the complex numbers. `mirror_flips_turn`: a mirror (one frame
       flipped, axiom 2) turns J into −J, so the order gap's turning direction belongs to a frame, not to everyone.

  What is not proved here: that a cell changes only by the operation's steps (that is the reading axiom 6 becomes),
  that records are linear in slopes (the reading axiom 7 leans on), and the general universal property of the tensor
  product beyond one complex value per cell (known algebra).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ReadingsFromCore
open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. The operation's steps are the multiplications by slopes -/

section Steps
variable {R : Type} [Ring R]

/-- The operation with values that need not commute; k is the dial. -/
def circN (k a b : R) : R := a + b + k * a * b

/-- The lift: composing with b multiplies the slope 1 + k·a by b's slope (k commutes with every value). -/
theorem lift (k a b : R) (hk : ∀ x : R, k * x = x * k) :
    1 + k * circN k a b = (1 + k * a) * (1 + k * b) := by
  unfold circN
  have e : k * a * (k * b) = k * (k * a * b) := by
    rw [Semiring.mul_assoc k a, ← Semiring.mul_assoc a k b, ← hk a]
  have e1 : (1 + k * a) * (1 + k * b) = 1 + k * b + k * a + k * a * (k * b) := by
    rw [Semiring.right_distrib, Semiring.one_mul, Semiring.left_distrib, Semiring.mul_one]; constructive_arith
  rw [e1, e, Semiring.left_distrib, Semiring.left_distrib]; constructive_arith

/-- Every slope m is the slope of a value: b = k⁻¹·(m − 1). -/
theorem every_slope_a_step (k kinv m : R) (hinv : k * kinv = 1) : 1 + k * (kinv * (m - 1)) = m := by
  rw [← Semiring.mul_assoc, hinv, Semiring.one_mul]; constructive_arith

/-- 1a. Multiplying a cell's slope by m on the right is composing with the value k⁻¹·(m − 1). -/
theorem right_mult_is_step (k kinv m a : R) (hk : ∀ x : R, k * x = x * k) (hinv : k * kinv = 1) :
    1 + k * circN k a (kinv * (m - 1)) = (1 + k * a) * m := by
  rw [lift k a _ hk, every_slope_a_step k kinv m hinv]

/-- 1b. And on the left: where order matters, steps from either side are the two kinds of multiplication. -/
theorem left_mult_is_step (k kinv m a : R) (hk : ∀ x : R, k * x = x * k) (hinv : k * kinv = 1) :
    1 + k * circN k (kinv * (m - 1)) a = m * (1 + k * a) := by
  rw [lift k _ a hk, every_slope_a_step k kinv m hinv]

/-- 1c. A step that, done twice, mirrors every slope (a quarter turn) has a slope squaring to −1. -/
theorem quarter_needs_value (k b : R) (hk : ∀ x : R, k * x = x * k)
    (h : ∀ a : R, 1 + k * circN k (circN k a b) b = -(1 + k * a)) :
    (1 + k * b) * (1 + k * b) = -1 := by
  have h0 := h 0
  have z : circN k 0 b = b := by unfold circN; constructive_arith
  rw [z, lift k b b hk] at h0
  rw [h0]; constructive_arith

/-- 1d. A rung closed under the operation (and under subtraction, with 1) holds its own dial:
    k = (1 ∘ 1) − 1 − 1. So the dial k = i (Feynman's path weight, C61) needs i among the values. -/
theorem dial_on_rung (k : R) (S : R → Prop) (hsub : ∀ x y, S x → S y → S (x - y)) (h1 : S 1)
    (hcl : ∀ a b, S a → S b → S (circN k a b)) : S k := by
  have h2 := hsub _ _ (hsub _ _ (hcl 1 1 h1 h1) h1) h1
  have e : circN k 1 1 - 1 - 1 = k := by unfold circN; constructive_arith
  rw [e] at h2; exact h2
end Steps

/-! ## 2. A line has no turn; the laws alone don't make turns into steps -/

section Line
variable {R : Type} [CommRing R]

/-- 2a. Where a sum of two squares vanishes only when the first does (the reals, the rationals), no slope
    squares to −1: the real rung has no quarter turn among its steps. -/
theorem no_quarter_on_line (hreal : ∀ x y : R, x * x + y * y = 0 → x = 0) (h10 : (1 : R) ≠ 0)
    (u : R) : u * u ≠ -1 := by
  intro h
  apply h10
  apply hreal 1 u
  rw [h]; constructive_arith

/-- 2b. A clock that ticks by one step and comes home after four ticks only stands still or flips. -/
theorem no_four_clock (hreal : ∀ x y : R, x * x + y * y = 0 → x = 0)
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (h10 : (1 : R) ≠ 0)
    (u : R) (h4 : (u * u) * (u * u) = 1) : u = 1 ∨ u = -1 := by
  have f : (u * u - 1) * (u * u + 1) = 0 := by constructive_arith
  rcases hdom _ _ f with h | h
  · have g : (u - 1) * (u + 1) = 0 := by constructive_arith
    rcases hdom _ _ g with h' | h'
    · left; constructive_arith
    · right; constructive_arith
  · exact absurd (by constructive_arith : u * u = -1) (no_quarter_on_line hreal h10 u)

/-- 2c. A clock that comes home after three ticks stands still. -/
theorem no_three_clock (hreal4 : ∀ w x y z : R, w * w + x * x + y * y + z * z = 0 → w = 0)
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (h10 : (1 : R) ≠ 0)
    (u : R) (h3 : u * u * u = 1) : u = 1 := by
  have f : (u - 1) * (u * u + u + 1) = 0 := by constructive_arith
  rcases hdom _ _ f with h | h
  · constructive_arith
  · exfalso; apply h10
    apply hreal4 1 1 1 (2 * u + 1)
    have : (2 * u + 1) * (2 * u + 1) = 4 * (u * u + u + 1) - 3 := by constructive_arith
    rw [this, h]; constructive_arith

/-- 2d. The no-go. On split pairs (multiplied place by place, a rung where every law of the operation holds),
    the quarter turn (x, y) ↦ (−y, x) is multiplication by no pair (p, q). -/
theorem split_turn_not_step (h10 : (1 : R) ≠ 0) :
    ¬ ∃ p q : R, ∀ x y : R, p * x = -y ∧ q * y = x := by
  intro ⟨p, q, h⟩
  have := (h 1 0).2
  apply h10; rw [← this]; constructive_arith
end Line

/-! ## 3. The plane turns: the complex rung at dial 1 (integer pairs) -/

section Plane

/-- Complex numbers as integer pairs: product, sum, the operation at dial 1, and the quarter turn z ↦ i·z. -/
def cmul (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cadd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def ccirc (a b : Int × Int) : Int × Int := cadd (cadd a b) (cmul a b)
def turn (z : Int × Int) : Int × Int := cmul (0, 1) z

/-- 3a. i·i = −1. -/
theorem i_quarter : cmul (0, 1) (0, 1) = (-1, 0) := by decide

/-- 3b. Four ticks of i come home. -/
theorem i_clock_four : cmul (cmul (0, 1) (0, 1)) (cmul (0, 1) (0, 1)) = (1, 0) := by decide

/-- 3c. Composing with the value i − 1 multiplies every slope 1 + z by i: the quarter turn is a step. -/
theorem i_step_turns (x y : Int) : cadd (1, 0) (ccirc (x, y) (-1, 1)) = cmul (cadd (1, 0) (x, y)) (0, 1) := by
  simp only [cadd, ccirc, cmul, Prod.mk.injEq]; constructor <;> constructive_linarith_cases

/-- 3d. The quarter turn moves values along the operation but isn't one of its symmetries:
    i·(1 ∘ 1) ≠ (i·1) ∘ (i·1). -/
theorem turn_not_symmetry : turn (ccirc (1, 0) (1, 0)) ≠ ccirc (turn (1, 0)) (turn (1, 0)) := by decide
end Plane

/-! ## 4. Two cells: what a record of their meeting has to keep -/

section Pair
variable {R : Type} [CommRing R]

/-- The operation on one-number values. -/
def circ (k a b : R) : R := a + b + k * a * b

/-- 4a. Side by side, a value at A is (a, 0) and one at B is (0, b); the operation works place by place, so
    across the cells it is a ∘ 0 = a and 0 ∘ b = b: the pair (a, b), a plain sum, whatever the dial. -/
theorem side_by_side_flat (k a b : R) : circ k a 0 = a ∧ circ k 0 b = b := by
  unfold circ; constructor <;> constructive_arith

/-- 4b. The meeting's curved part Re(x·y) = x₁y₁ − x₂y₂ is no straight-line function of the side-by-side
    record (x₁, x₂, y₁, y₂), even allowing a constant. -/
theorem meeting_not_side_by_side (h10 : (1 : R) ≠ 0) :
    ¬ ∃ c0 c1 c2 c3 c4 : R, ∀ x1 x2 y1 y2 : R,
      c0 + c1 * x1 + c2 * x2 + c3 * y1 + c4 * y2 = x1 * y1 - x2 * y2 := by
  intro ⟨c0, c1, c2, c3, c4, h⟩
  have a := h 0 0 0 0
  have b := h 1 0 0 0
  have c := h 0 0 1 0
  have d := h 1 0 1 0
  apply h10; constructive_arith

/-- 4c. The two meetings x·y and x·ȳ give back all four products xᵢ·yⱼ (twice each). -/
theorem products_from_two_meetings (x1 x2 y1 y2 : R) :
    2 * (x1 * y1) = (x1 * y1 - x2 * y2) + (x1 * y1 + x2 * y2) ∧
    2 * (x2 * y2) = (x1 * y1 + x2 * y2) - (x1 * y1 - x2 * y2) ∧
    2 * (x1 * y2) = (x1 * y2 + x2 * y1) - (x2 * y1 - x1 * y2) ∧
    2 * (x2 * y1) = (x1 * y2 + x2 * y1) + (x2 * y1 - x1 * y2) := by
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- 4d. Turning B's clock the other way (y₂ ↦ −y₂) turns the meeting x·y into x·ȳ. -/
theorem flip_swaps_meetings (x1 x2 y1 y2 : R) :
    (x1 * y1 - x2 * (-y2) = x1 * y1 + x2 * y2) ∧ (x1 * (-y2) + x2 * y1 = x2 * y1 - x1 * y2) := by
  constructor <;> constructive_arith

/-- 4e. The one meeting x·y determines no product: (1)(1) and (i)(−i) both meet at 1, with x₁y₁ = 1 and 0. -/
theorem one_meeting_misses (h10 : (1 : R) ≠ 0) :
    ¬ ∃ f : R → R → R, ∀ x1 x2 y1 y2 : R, f (x1 * y1 - x2 * y2) (x1 * y2 + x2 * y1) = x1 * y1 := by
  intro ⟨f, h⟩
  have a := h 1 0 1 0
  have b := h 0 1 0 (-1)
  have e1 : (1 : R) * 1 - 0 * 0 = 1 := by constructive_arith
  have e2 : (1 : R) * 0 + 0 * 1 = 0 := by constructive_arith
  have e3 : (0 : R) * 0 - 1 * (-1) = 1 := by constructive_arith
  have e4 : (0 : R) * (-1) + 1 * 0 = 0 := by constructive_arith
  rw [e1, e2] at a; rw [e3, e4] at b
  have hh : (1 : R) * 1 = 0 * 0 := by rw [← a, b]
  apply h10; constructive_arith

/-- 4f. The four products obey no linear relation: the record can't be made smaller without losing a meeting. -/
theorem products_independent (c11 c12 c21 c22 : R)
    (h : ∀ x1 x2 y1 y2 : R, c11 * (x1 * y1) + c12 * (x1 * y2) + c21 * (x2 * y1) + c22 * (x2 * y2) = 0) :
    c11 = 0 ∧ c12 = 0 ∧ c21 = 0 ∧ c22 = 0 := by
  have a := h 1 0 1 0
  have b := h 1 0 0 1
  have c := h 0 1 1 0
  have d := h 0 1 0 1
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩
end Pair

/-! ## 5. The commutator: where order matters, what the gap is -/

section OrderGap
variable {R : Type} [Ring R]

/-- 5a. The operation's order gap is the ring's commutator times the dial. -/
theorem circ_order_gap (k a b : R) : circN k a b - circN k b a = k * (a * b - b * a) := by
  unfold circN; constructive_arith
end OrderGap

section LineMaps
variable {R : Type} [CommRing R]

/-- The line map x ↦ (1 + k·a)·x + a of the element a on dial k (slope m = 1 + k·a, intercept b = a). -/
def lineMap (k a x : R) : R := (1 + k * a) * x + a

/-- 5b. Every map of one dial fixes −1/k. -/
theorem same_dial_fixed (k kinv a : R) (hinv : k * kinv = 1) : lineMap k a (-kinv) = -kinv := by
  unfold lineMap; constructive_arith

/-- 5c. Maps of one dial commute: one dial never feels order. -/
theorem same_dial_commute (k a b x : R) : lineMap k a (lineMap k b x) = lineMap k b (lineMap k a x) := by
  unfold lineMap; constructive_arith

/-- 5d. Maps from dials k and j differ in order by a pure shift, (k − j)·a·b, the same for every x. -/
theorem cross_dial_gap (k j a b x : R) :
    lineMap k a (lineMap j b x) - lineMap j b (lineMap k a x) = (k - j) * a * b := by
  unfold lineMap; constructive_arith
end LineMaps

section Stretches
variable {R : Type} [CommRing R]

/-- A 2×2 map [[p, q], [r, s]]. -/
structure M2 (R : Type) where
  p : R
  q : R
  r : R
  s : R

def mmul (A B : M2 R) : M2 R :=
  ⟨A.p * B.p + A.q * B.r, A.p * B.q + A.q * B.s, A.r * B.p + A.s * B.r, A.r * B.q + A.s * B.s⟩
def msub (A B : M2 R) : M2 R := ⟨A.p - B.p, A.q - B.q, A.r - B.r, A.s - B.s⟩
def madd (A B : M2 R) : M2 R := ⟨A.p + B.p, A.q + B.q, A.r + B.r, A.s + B.s⟩
def msmul (c : R) (A : M2 R) : M2 R := ⟨c * A.p, c * A.q, c * A.r, c * A.s⟩
def mJ : M2 R := ⟨0, -1, 1, 0⟩
def mone : M2 R := ⟨1, 0, 0, 1⟩
/-- A stretch: a symmetric map, scaling along two perpendicular axes at any tilt. -/
def stretch (a b d : R) : M2 R := ⟨a, b, b, d⟩
/-- The operation on 2×2 maps. -/
def mcirc (k : R) (A B : M2 R) : M2 R := madd (madd A B) (msmul k (mmul A B))

/-- 5e. Two stretches in opposite orders differ by a multiple of the quarter turn J. -/
theorem stretch_commutator_is_turn (a b d e f g : R) :
    msub (mmul (stretch a b d) (stretch e f g)) (mmul (stretch e f g) (stretch a b d))
      = msmul (b * (e - g) + f * (d - a)) mJ := by
  simp only [msub, mmul, stretch, msmul, mJ, M2.mk.injEq]
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- 5f. J is a quarter turn: J·J = −1. -/
theorem J_sq : mmul (mJ : M2 R) mJ = msmul (-1) mone := by
  simp only [mmul, mJ, msmul, mone, M2.mk.injEq]
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- 5g. The operation's order gap between two stretch-valued cells is k·c·J. -/
theorem circ_stretch_gap (k a b d e f g : R) :
    msub (mcirc k (stretch a b d) (stretch e f g)) (mcirc k (stretch e f g) (stretch a b d))
      = msmul (k * (b * (e - g) + f * (d - a))) mJ := by
  simp only [msub, mcirc, madd, mmul, stretch, msmul, mJ, M2.mk.injEq]
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- 5h. Every commutator has trace 0. -/
theorem commutator_trace_zero (A B : M2 R) :
    (msub (mmul A B) (mmul B A)).p + (msub (mmul A B) (mmul B A)).s = 0 := by
  simp only [msub, mmul]; constructive_arith

/-- 5i. So a commutator is never a nonzero multiple of 1 when 2 can be divided by. -/
theorem no_scalar_commutator (A B : M2 R) (c h : R) (h2 : 2 * h = 1)
    (hc : msub (mmul A B) (mmul B A) = msmul c mone) : c = 0 := by
  have t := commutator_trace_zero A B
  rw [hc] at t
  simp only [msmul, mone] at t
  have : c * 2 = 0 := by constructive_arith
  calc c = c * (2 * h) := by rw [h2]; constructive_arith
    _ = (c * 2) * h := by constructive_arith
    _ = 0 := by rw [this]; constructive_arith

/-- 5j. The maps that commute with J are exactly a + b·J: the complex numbers. -/
theorem commutes_with_J (A : M2 R) (h : mmul A mJ = mmul mJ A) : A.s = A.p ∧ A.r = -A.q := by
  simp only [mmul, mJ, M2.mk.injEq] at h
  obtain ⟨h1, _, _, h4⟩ := h
  constructor <;> constructive_arith

/-- 5k. A mirror (one frame flipped) turns J into −J. -/
theorem mirror_flips_turn :
    mmul (mmul (⟨1, 0, 0, -1⟩ : M2 R) mJ) ⟨1, 0, 0, -1⟩ = msmul (-1) mJ := by
  simp only [mmul, mJ, msmul, M2.mk.injEq]
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩
end Stretches

end ReadingsFromCore
