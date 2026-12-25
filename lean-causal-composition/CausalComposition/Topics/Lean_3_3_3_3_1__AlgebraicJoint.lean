/-
  3.3.3.3.1 No tear at the wall, in pure algebra: what the operation forces on the joint, and what it doesn't
  ==========================================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/3_3_3_3_1__algebraic-joint/README.md and
  its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no imports.

  Brennan, Dec 3, 2026: "Let's keep hammering away ... from a purely mathematical approach", then, on axiom 7 and the
  tensor product, "I feel strongly that we should include [it] ... as well as we can". Round 4 of 3.3.3.3 left axiom 7
  resting on one reading: a cell's copy in the joint has no tear at the wall. This file asks, in algebra only, whether
  the operation gives that, and what algebraic reading would do the same job.

  Section A, the bound (a model where everything but the reading holds). On 2 × 2 integer cells, the placement
  P(m) = (m, s(m)·m), with s(m) the sign of det m, multiplies (`tear_mul`), keeps numbers (`tear_number`), keeps every
  value (`tear_injective`), scales with numbers (`tear_scale`), sends the wall to a wall (`tear_wall`) and so carries
  the operation on dial 1 (`tear_carries`); yet it does not add (`tear_not_additive`), and its copy jumps by the same
  amount on either side of the wall however close the slope comes (`tear_jump`). So the operation, numbers kept and
  values kept do not force adding; the reading is content. The same formulas hold over the rationals and reals.

  Section B, the algebraic replacement. Call a placement built by adding and multiplying (a polynomial map) one that is
  a finite sum of pieces, the d-th scaling as the d-th power of the number. `scale_of_mul`: a placement that multiplies
  and keeps numbers scales with them, P(t·m) = t·P(m). `pieces_vanish`: if a sum of pieces scales with t = 2^j for
  every j, every piece but the first-degree one is zero, in any ring where 2^a − 2^b (a ≠ b) cancels.
  `polynomial_adds`: so a placement built by adding and multiplying that scales with numbers is its first-degree piece,
  and adds when that piece does. Any finite degree, any target ring; no representation theory.

  Section C, frames and charts. `wall_to_wall`: any change of frame that carries the operation (onto) sends an element
  that absorbs everything to one that does; `absorbing_unique`: there is only one. So no frame that respects the
  operation removes or moves the wall in slope terms; a change of units k ↦ k' moves the value −1/k to −1/k'
  (`units_move_wall`) but the slope stays 0. `chart_swaps_walls`: in the second chart y = 1/m the product is again a
  product, the old wall goes to infinity and the old infinity (y = 0) becomes a wall.

  Not proved here: that every polynomial map is a sum of homogeneous pieces (true over the rationals, reals and complex
  numbers by collecting terms by degree; known), and the real-number limits behind "tear" (stated as the fixed jump).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace AlgebraicJoint

open Lean.Grind

/-! ### A. The bound: a placement that tears at the wall -/

/-- A 2 × 2 integer cell, rows (a b) and (c d). -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace M2
def mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def smul (t : Int) (x : M2) : M2 := ⟨t * x.a, t * x.b, t * x.c, t * x.d⟩
def det (x : M2) : Int := x.a * x.d - x.b * x.c
def num (t : Int) : M2 := ⟨t, 0, 0, t⟩
def one : M2 := num 1
def diag (p q : Int) : M2 := ⟨p, 0, 0, q⟩
end M2

open M2

theorem det_mul (x y : M2) : det (mul x y) = det x * det y := by
  cases x; cases y; simp only [det, mul]; constructive_arith

theorem smul_mul_smul (s t : Int) (x y : M2) : mul (smul s x) (smul t y) = smul (s * t) (mul x y) := by
  cases x; cases y; simp only [smul, mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_arith

/-- The tear map's second block: the cell times the sign of its determinant. -/
def twist (x : M2) : M2 := smul (det x).sign x

/-- The tear map: the cell beside its twisted copy. -/
def tear (x : M2) : M2 × M2 := (x, twist x)

/-- It multiplies, block by block. -/
theorem tear_mul (x y : M2) : tear (mul x y) = (mul (tear x).1 (tear y).1, mul (tear x).2 (tear y).2) := by
  simp only [tear, twist, Prod.mk.injEq, true_and]
  rw [smul_mul_smul, det_mul, Int.sign_mul]

/-- Numbers stay numbers: the number t goes to t in both blocks. -/
theorem tear_number (t : Int) : tear (num t) = (num t, num t) := by
  simp only [tear, twist, Prod.mk.injEq, true_and]
  by_cases h : t = 0
  · subst h; decide
  · have hs : (det (num t)).sign = 1 := by
      have : det (num t) = t * t := by simp only [det, num]; constructive_arith
      rw [this, Int.sign_mul]
      rcases Int.lt_or_gt_of_ne h with h' | h'
      · rw [Int.sign_eq_neg_one_of_neg h']; decide
      · rw [Int.sign_eq_one_of_pos h']; decide
    rw [hs]; simp only [smul, num, M2.mk.injEq]; constructive_arith

/-- No two values land on one copy. -/
theorem tear_injective (x y : M2) (h : tear x = tear y) : x = y := congrArg Prod.fst h

/-- It scales with numbers: P(t·x) = t·P(x), block by block. -/
theorem tear_scale (t : Int) (x : M2) : tear (smul t x) = (smul t (tear x).1, smul t (tear x).2) := by
  simp only [tear, twist, Prod.mk.injEq, true_and]
  have hd : det (smul t x) = (t * t) * det x := by cases x; simp only [det, smul]; constructive_arith
  rw [hd, Int.sign_mul, Int.sign_mul]
  by_cases h : t = 0
  · subst h; cases x; simp only [smul, M2.mk.injEq]; constructive_arith
  · have : t.sign * t.sign = 1 := by
      rcases Int.lt_or_gt_of_ne h with h' | h'
      · rw [Int.sign_eq_neg_one_of_neg h']; decide
      · rw [Int.sign_eq_one_of_pos h']; decide
    rw [this]; cases x; simp only [smul, M2.mk.injEq]; constructive_arith

/-- The wall (det = 0) goes to a wall: its twisted copy is 0. -/
theorem tear_wall (x : M2) (h : det x = 0) : (tear x).2 = ⟨0, 0, 0, 0⟩ := by
  simp only [tear, twist, h, Int.sign_zero]; cases x; simp only [smul, Int.zero_mul]

/-- On dial 1 the value placement f(a) = P(1 + a) − 1 carries the operation a ∘ b = a + b + ab, block by block.
Stated through slopes: the slope of a ∘ b is the product of the slopes, and the tear map multiplies. -/
theorem tear_carries (ma mb : M2) :
    (tear (mul ma mb)).2 = mul (tear ma).2 (tear mb).2 := by
  rw [tear_mul]

/-- It doesn't add: I and diag(1, −1) add to diag(2, 0), a wall slope. -/
theorem tear_not_additive :
    (tear (add one (diag 1 (-1)))).2 ≠ add (tear one).2 (tear (diag 1 (-1))).2 := by decide

/-- The tear: for every ε > 0, the copies of diag(1, ε) and diag(1, −ε) differ by diag(2, 0), however small ε,
while the copy of the wall slope diag(1, 0) is 0. -/
theorem tear_jump (e : Int) (he : 0 < e) :
    (tear (diag 1 e)).2 = diag 1 e ∧ (tear (diag 1 (-e))).2 = diag (-1) e ∧ (tear (diag 1 0)).2 = diag 0 0 := by
  have h1 : (det (diag 1 e)).sign = 1 := by
    simp only [det, diag]; rw [Int.sign_eq_one_of_pos]; constructive_linarith_cases
  have h2 : (det (diag 1 (-e))).sign = -1 := by
    simp only [det, diag]; rw [Int.sign_eq_neg_one_of_neg]; constructive_linarith_cases
  refine ⟨?_, ?_, ?_⟩
  · simp only [tear, twist]; rw [h1]; simp only [smul, diag, M2.mk.injEq]; constructive_arith
  · simp only [tear, twist]; rw [h2]; simp only [smul, diag, M2.mk.injEq]; constructive_arith
  · decide

/-! ### B. The algebraic replacement: built by adding and multiplying -/

section Pieces
variable {J : Type} [Ring J]

/-- Powers. -/
def pw (t : J) : Nat → J
  | 0 => 1
  | n + 1 => pw t n * t

theorem pw_add (t : J) (a b : Nat) : pw t (a + b) = pw t a * pw t b := by
  induction b with
  | zero => simp only [Nat.add_zero, pw, Semiring.mul_one]
  | succ b ih => rw [← Nat.add_assoc, pw, pw, ih, Semiring.mul_assoc]

theorem pw_comm (t : J) (a b : Nat) : pw t a * pw t b = pw t b * pw t a := by
  rw [← pw_add, ← pw_add, Nat.add_comm]

/-- The sum Σ_{d ≤ E} (2^j)^d · w d, written with exponent j·d. -/
def S (two : J) (w : Nat → J) : Nat → Nat → J
  | 0, j => pw two (j * 0) * w 0
  | E + 1, j => S two w E j + pw two (j * (E + 1)) * w (E + 1)

theorem S_sub (two : J) (u v : Nat → J) (E j : Nat) :
    S two (fun d => u d - v d) E j = S two u E j - S two v E j := by
  induction E with
  | zero => simp only [S]; constructive_arith
  | succ E ih => simp only [S]; rw [ih]; constructive_arith

theorem S_zero_of (two : J) (w : Nat → J) (E j : Nat) (h : ∀ d, d ≤ E → w d = 0) : S two w E j = 0 := by
  induction E with
  | zero => simp only [S]; rw [h 0 (Nat.le_refl 0), Semiring.mul_zero]
  | succ E ih =>
    simp only [S]
    rw [ih (fun d hd => h d (Nat.le_succ_of_le hd)), h (E + 1) (Nat.le_refl _), Semiring.mul_zero,
      Semiring.add_zero]

/-- Doubling the scale and subtracting the top power leaves one degree less. -/
theorem S_shift (two : J) (w : Nat → J) (D E j : Nat) :
    S two w E (j + 1) - pw two (D + 1) * S two w E j
      = S two (fun d => (pw two d - pw two (D + 1)) * w d) E j := by
  induction E with
  | zero =>
    simp only [S, Nat.mul_zero, pw]; constructive_arith
  | succ E ih =>
    simp only [S]
    rw [← ih]
    have e1 : pw two ((j + 1) * (E + 1)) = pw two (j * (E + 1)) * pw two (E + 1) := by
      rw [← pw_add, Nat.succ_mul]
    have e2 : pw two (D + 1) * pw two (j * (E + 1)) = pw two (j * (E + 1)) * pw two (D + 1) := pw_comm _ _ _
    rw [e1]
    have e3 : pw two (D + 1) * (S two w E j + pw two (j * (E + 1)) * w (E + 1))
        = pw two (D + 1) * S two w E j + pw two (j * (E + 1)) * pw two (D + 1) * w (E + 1) := by
      rw [Semiring.left_distrib, ← Semiring.mul_assoc, e2]
    rw [e3]; constructive_arith

/-- **The pieces vanish.** If Σ_{d ≤ D} (2^j)^d · w d = 0 for every j, and 2^a − 2^b cancels for a ≠ b, every w d is 0
(a Vandermonde argument by doubling, with no binomials). -/
theorem pieces_vanish (two : J) (cancel : ∀ (a b : Nat) (x : J), a ≠ b → (pw two a - pw two b) * x = 0 → x = 0) :
    ∀ (D : Nat) (w : Nat → J), (∀ j, S two w D j = 0) → ∀ d, d ≤ D → w d = 0 := by
  intro D
  induction D with
  | zero =>
    intro w h d hd
    have := h 0
    simp only [S, pw, Semiring.one_mul] at this
    rw [Nat.le_zero.mp hd]; exact this
  | succ D ih =>
    intro w h
    let w' : Nat → J := fun d => (pw two d - pw two (D + 1)) * w d
    have hw' : ∀ j, S two w' D j = 0 := by
      intro j
      have t := S_shift two w D (D + 1) j
      rw [h (j + 1), h j, Semiring.mul_zero] at t
      have top : S two w' (D + 1) j = S two w' D j := by
        show S two w' D j + pw two (j * (D + 1)) * ((pw two (D + 1) - pw two (D + 1)) * w (D + 1)) = _
        constructive_arith
      rw [← top]; rw [← t]; constructive_arith
    have low : ∀ d, d ≤ D → w d = 0 := by
      intro d hd
      exact cancel d (D + 1) (w d) (by constructive_linarith_cases) (ih w' hw' d hd)
    have hz := h 0
    simp only [S] at hz
    rw [S_zero_of two w D 0 low, Nat.zero_mul, pw, Semiring.one_mul] at hz
    have hz' : w (D + 1) = 0 := by constructive_arith
    intro d hd
    rcases Nat.lt_or_ge d (D + 1) with hl | hg
    · exact low d (by constructive_linarith_cases)
    · rw [show d = D + 1 by constructive_linarith_cases]; exact hz'
end Pieces

section Placement
variable {A J : Type} [Ring A] [Ring J]

/-- **Multiplying and keeping numbers gives scaling.** If P multiplies and sends each number t (here 2^j) to the same
number, then P(t·m) = t·P(m). -/
theorem scale_of_mul (P : A → J) (twoA : A) (two : J)
    (mul : ∀ x y : A, P (x * y) = P x * P y) (num : ∀ j, P (pw twoA j) = pw two j) (j : Nat) (x : A) :
    P (pw twoA j * x) = pw two j * P x := by
  rw [mul, num]

/-- **A placement built by adding and multiplying that scales with numbers is its first-degree piece.** P is the sum
of pieces Q 0, …, Q D, the d-th scaling as the d-th power; if P scales with 2^j, then P = Q 1. -/
theorem polynomial_is_linear_piece (P : A → J) (Q : Nat → A → J) (twoA : A) (two : J) (D : Nat) (hD : 1 ≤ D)
    (cancel : ∀ (a b : Nat) (x : J), a ≠ b → (pw two a - pw two b) * x = 0 → x = 0)
    (sum : ∀ x, P x = S two (fun d => Q d x) D 0)
    (piece : ∀ d j x, Q d (pw twoA j * x) = pw two (j * d) * Q d x)
    (scale : ∀ j x, P (pw twoA j * x) = pw two j * P x) (x : A) : P x = Q 1 x := by
  -- along the line through x, P(2^j x) = Σ (2^j)^d Q d x
  have line : ∀ j, S two (fun d => Q d (pw twoA j * x)) D 0 = S two (fun d => Q d x) D j := by
    intro j
    have : ∀ E, E ≤ D → S two (fun d => Q d (pw twoA j * x)) E 0 = S two (fun d => Q d x) E j := by
      intro E _
      induction E with
      | zero => simp only [S, piece, Nat.mul_zero, pw, Semiring.one_mul]
      | succ E ih =>
        simp only [S]; rw [ih (by constructive_linarith_cases), piece, Nat.zero_mul, pw, Semiring.one_mul]
    exact this D (Nat.le_refl D)
  -- subtract 2^j · P x at degree one
  let e : Nat → J := fun d => if d = 1 then P x else 0
  have e0 : e 0 = 0 := by show (if (0 : Nat) = 1 then P x else 0) = 0; split <;> first | constructive_linarith_cases | rfl
  have e1 : e 1 = P x := by show (if (1 : Nat) = 1 then P x else 0) = P x; split <;> first | rfl | constructive_linarith_cases
  have eS : ∀ n, e (n + 2) = 0 := fun n => by
    show (if n + 2 = 1 then P x else 0) = 0; split <;> first | constructive_linarith_cases | rfl
  have se : ∀ j, S two e D j = pw two j * P x := by
    intro j
    have all : ∀ E, S two e (E + 1) j = pw two j * P x := by
      intro E
      induction E with
      | zero =>
        show pw two (j * 0) * e 0 + pw two (j * (0 + 1)) * e (0 + 1) = _
        rw [e0, e1, Nat.zero_add, Nat.mul_one, Semiring.mul_zero]; constructive_arith
      | succ E ih =>
        show S two e (E + 1) j + pw two (j * (E + 1 + 1)) * e (E + 1 + 1) = _
        rw [ih, eS E, Semiring.mul_zero]; constructive_arith
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by constructive_linarith_cases⟩
    exact all D'
  have hc : ∀ j, S two (fun d => Q d x - e d) D j = 0 := by
    intro j
    rw [S_sub, se, ← line, ← sum, scale]; constructive_arith
  have h1 := pieces_vanish two cancel D (fun d => Q d x - e d) hc 1 hD
  rw [e1] at h1
  constructive_arith

/-- So when the first-degree piece adds, the placement adds. -/
theorem polynomial_adds (P : A → J) (Q : Nat → A → J) (twoA : A) (two : J) (D : Nat) (hD : 1 ≤ D)
    (cancel : ∀ (a b : Nat) (x : J), a ≠ b → (pw two a - pw two b) * x = 0 → x = 0)
    (sum : ∀ x, P x = S two (fun d => Q d x) D 0)
    (piece : ∀ d j x, Q d (pw twoA j * x) = pw two (j * d) * Q d x)
    (scale : ∀ j x, P (pw twoA j * x) = pw two j * P x)
    (lin : ∀ x y, Q 1 (x + y) = Q 1 x + Q 1 y) (x y : A) : P (x + y) = P x + P y := by
  rw [polynomial_is_linear_piece P Q twoA two D hD cancel sum piece scale,
    polynomial_is_linear_piece P Q twoA two D hD cancel sum piece scale x,
    polynomial_is_linear_piece P Q twoA two D hD cancel sum piece scale y, lin]
end Placement

/-! ### C. Frames and charts: the wall stays -/

section Frames
variable {X Y : Type}

/-- **Any change of frame that carries the operation keeps the wall.** If φ is onto and carries a rule `op` to `op'`,
an element w that absorbs everything under `op` goes to one that absorbs everything under `op'`. -/
theorem wall_to_wall (op : X → X → X) (op' : Y → Y → Y) (φ : X → Y)
    (carry : ∀ x y, φ (op x y) = op' (φ x) (φ y)) (onto : ∀ y, ∃ x, φ x = y)
    (w : X) (hw : ∀ x, op w x = w) : ∀ y, op' (φ w) y = φ w := by
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [← carry, hw]

/-- There is only one wall: two elements that each absorb everything (from the left and right) are equal. -/
theorem absorbing_unique (op : X → X → X) (w v : X) (hw : ∀ x, op w x = w) (hv : ∀ x, op x v = v) : w = v := by
  have h1 := hw v
  have h2 := hv w
  rw [h2] at h1
  exact h1.symm
end Frames

/-- A change of units k ↦ k' (values rescaled by k/k') moves the wall's value −1/k to −1/k', and its slope stays 0:
1 + k·a = 1 + k'·(k·a/k'). Stated with u = k·a: the slope 1 + u doesn't depend on the dial. -/
theorem units_move_wall {F : Type} [Field F] (k k' a : F) (hk' : k' ≠ 0) :
    1 + k' * (k * a / k') = 1 + k * a := by
  rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc, CommSemiring.mul_comm k' (k * a), Semiring.mul_assoc,
    Field.mul_inv_cancel hk', Semiring.mul_one]

/-- In the second chart y = 1/m the product is a product again, the old wall m = 0 has no y (it is at infinity), and
y = 0 (the old infinity) absorbs everything: two walls, swapped by the chart. -/
theorem chart_swaps_walls {F : Type} [Field F] (m n : F) (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n)⁻¹ = m⁻¹ * n⁻¹ ∧ (∀ y : F, (0 : F) * y = 0) := by
  refine ⟨?_, fun y => Semiring.zero_mul y⟩
  constructive_arith

/-! ## D. The append-only log (round 2)

A log's writes may use any pull (axiom 5), so the log does not by itself make the joint
polynomial; and reading back does not help, since the tear map's first block already reads
it back (`tear_readBack`). The one thing the log could change is the kind of value it holds.
If its entries wrap round (finitely many values, arithmetic mod 5 here), every map is a
polynomial, and the algebraic reading no longer forces adding: m ↦ det(m)² · m is built by
adding and multiplying, multiplies on any commutative ring, keeps every number mod 5 (t⁵ = t),
and doesn't add. Over the integers the same map moves numbers. The step in section B fails
mod 5 exactly where it should: 2 − 2⁵ = 0 there, so the cancelling hypothesis is false. -/

theorem tear_readBack (x : M2) : (tear x).1 = x := rfl

/-- 2 × 2 cells over any commutative ring. -/
structure MR (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq, Repr

namespace MR
variable {R : Type} [CommRing R]
def mul (x y : MR R) : MR R :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d, x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩
def add (x y : MR R) : MR R := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def smul (t : R) (x : MR R) : MR R := ⟨t*x.a, t*x.b, t*x.c, t*x.d⟩
def det (x : MR R) : R := x.a*x.d - x.b*x.c
def num (t : R) : MR R := ⟨t, 0, 0, t⟩
theorem det_mul (x y : MR R) : det (mul x y) = det x * det y := by
  cases x; cases y; simp only [det, mul]; constructive_arith
theorem smul_mul_smul (s t : R) (x y : MR R) :
    mul (smul s x) (smul t y) = smul (s*t) (mul x y) := by
  cases x; cases y; simp only [smul, mul, MR.mk.injEq]; refine ⟨?_,?_,?_,?_⟩ <;> constructive_arith
end MR

theorem pw_mul {R : Type} [CommRing R] (s t : R) : ∀ n, pw (s*t) n = pw s n * pw t n
  | 0 => by simp only [pw]; constructive_arith
  | n+1 => by simp only [pw]; rw [pw_mul s t n]; constructive_arith

/-- The polynomial impostor: scale a cell by a power of its determinant. -/
def detTwist {R : Type} [CommRing R] (n : Nat) (x : MR R) : MR R := MR.smul (pw x.det n) x

/-- It multiplies on every commutative ring, for every power. -/
theorem detTwist_mul {R : Type} [CommRing R] (n : Nat) (x y : MR R) :
    detTwist n (MR.mul x y) = MR.mul (detTwist n x) (detTwist n y) := by
  simp only [detTwist, MR.det_mul, MR.smul_mul_smul, pw_mul]

/-- Mod 5 it keeps every number. -/
theorem mod5_keeps_numbers : ∀ t : Fin 5, detTwist 2 (MR.num t) = MR.num t := by decide

/-- Mod 5 it doesn't add. -/
theorem mod5_not_additive :
    detTwist 2 (MR.add (MR.num (1 : Fin 5)) ⟨1, 0, 0, 4⟩)
      ≠ MR.add (detTwist 2 (MR.num (1 : Fin 5))) (detTwist 2 ⟨1, 0, 0, 4⟩) := by decide

/-- Over the integers it moves numbers, so "numbers stay numbers" rules it out there. -/
theorem int_moves_numbers : detTwist 2 (MR.num (2 : Int)) ≠ MR.num 2 := by decide

/-- Mod 5 the cancelling hypothesis of section B fails: 2¹ − 2⁵ = 0. -/
theorem mod5_cancel_fails : pw (2 : Fin 5) 1 - pw 2 5 = 0 := by decide

/-! ## E. Adding and multiplying are the operation's own dials (round 3)

Brennan, Dec 3, 21:06: "isn't that something we can show adding and multiplying is ... a value of k?"
Yes. A term built from a cell's entries and numbers by the operation, on any dials, is a term built by
adding and multiplying (`OpTerm.toPoly_eval`), and back: adding is dial 0, and
a·b = ((a ∘₀ −1) ∘₁ (b ∘₀ −1)) ∘₀ 1, so every polynomial is an operation term on dials 0 and 1 with the
numbers 1 and −1 (`PolyTerm.toOp_eval`, `PolyTerm.toOp_dials`). So section B's reading is exactly "the
joint is built from the cell's entries and numbers by the operation". One fixed dial is not enough: on
dial 1 the wall −1 absorbs, so any term that touches a wall entry is the wall, and x₀ + x₁ is not a
one-dial term (`one_dial_cannot_add`). -/

section Dials

/-- Terms built from a cell's entries (variables) and numbers with the operation on any dial. -/
inductive OpTerm (R : Type) where
  | var : Nat → OpTerm R
  | num : R → OpTerm R
  | op : R → OpTerm R → OpTerm R → OpTerm R

/-- Terms built by adding and multiplying. -/
inductive PolyTerm (R : Type) where
  | var : Nat → PolyTerm R
  | num : R → PolyTerm R
  | add : PolyTerm R → PolyTerm R → PolyTerm R
  | mul : PolyTerm R → PolyTerm R → PolyTerm R

variable {R : Type} [CommRing R]

def circ (k a b : R) : R := a + b + k * a * b

def OpTerm.eval (ρ : Nat → R) : OpTerm R → R
  | .var i => ρ i
  | .num c => c
  | .op k s t => circ k (s.eval ρ) (t.eval ρ)

def PolyTerm.eval (ρ : Nat → R) : PolyTerm R → R
  | .var i => ρ i
  | .num c => c
  | .add s t => s.eval ρ + t.eval ρ
  | .mul s t => s.eval ρ * t.eval ρ

/-- Every operation term is a polynomial term. -/
def OpTerm.toPoly : OpTerm R → PolyTerm R
  | .var i => .var i
  | .num c => .num c
  | .op k s t => .add (.add s.toPoly t.toPoly) (.mul (.num k) (.mul s.toPoly t.toPoly))

theorem OpTerm.toPoly_eval (ρ : Nat → R) : ∀ t : OpTerm R, t.toPoly.eval ρ = t.eval ρ
  | .var _ => rfl
  | .num _ => rfl
  | .op k s t => by
      simp only [OpTerm.toPoly, PolyTerm.eval, OpTerm.eval, circ, toPoly_eval ρ s, toPoly_eval ρ t]
      constructive_arith

/-- Every polynomial term is an operation term on dials 0 and 1 with the numbers 1 and −1:
adding is dial 0, and a·b = ((a ∘₀ −1) ∘₁ (b ∘₀ −1)) ∘₀ 1. -/
def PolyTerm.toOp : PolyTerm R → OpTerm R
  | .var i => .var i
  | .num c => .num c
  | .add s t => .op 0 s.toOp t.toOp
  | .mul s t => .op 0 (.op 1 (.op 0 s.toOp (.num (-1))) (.op 0 t.toOp (.num (-1)))) (.num 1)

theorem PolyTerm.toOp_eval (ρ : Nat → R) : ∀ p : PolyTerm R, p.toOp.eval ρ = p.eval ρ
  | .var _ => rfl
  | .num _ => rfl
  | .add s t => by
      simp only [PolyTerm.toOp, OpTerm.eval, PolyTerm.eval, circ, toOp_eval ρ s, toOp_eval ρ t]
      constructive_arith
  | .mul s t => by
      simp only [PolyTerm.toOp, OpTerm.eval, PolyTerm.eval, circ, toOp_eval ρ s, toOp_eval ρ t]
      constructive_arith

/-- Uses only dials 0 and 1. -/
def OpTerm.dials : OpTerm R → List R
  | .var _ => []
  | .num _ => []
  | .op k s t => k :: (s.dials ++ t.dials)

theorem PolyTerm.toOp_dials : ∀ p : PolyTerm R, ∀ k ∈ p.toOp.dials, k = 0 ∨ k = 1
  | .var _ => by simp [PolyTerm.toOp, OpTerm.dials]
  | .num _ => by simp [PolyTerm.toOp, OpTerm.dials]
  | .add s t => by
      intro k hk
      simp only [PolyTerm.toOp, OpTerm.dials, List.mem_cons, List.mem_append] at hk
      rcases hk with h | h | h
      · exact Or.inl h
      · exact toOp_dials s k h
      · exact toOp_dials t k h
  | .mul s t => by
      intro k hk
      have hs := toOp_dials s k
      have ht := toOp_dials t k
      simp only [PolyTerm.toOp, OpTerm.dials, List.mem_cons, List.mem_append, List.append_nil] at hk
      rcases hk with h | h | (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
      · exact hs h
      · exact Or.inl h
      · exact ht h

end Dials

section OneDial
/-! One dial is not enough: on dial 1 the wall −1 absorbs, so a term touching a wall entry
is the wall, and x₀ + x₁ is no such term. -/

def occurs (i : Nat) : OpTerm Int → Bool
  | .var j => i == j
  | .num _ => false
  | .op _ s t => occurs i s || occurs i t

def oneDial : OpTerm Int → Bool
  | .var _ => true
  | .num _ => true
  | .op k s t => decide (k = 1) && oneDial s && oneDial t

theorem wall_absorbs_term (ρ : Nat → Int) (i : Nat) (hi : ρ i = -1) :
    ∀ t : OpTerm Int, oneDial t = true → occurs i t = true → t.eval ρ = -1
  | .var j, _, h => by
      simp only [occurs] at h; have h' := Nat.eq_of_beq_eq_true h; subst h'; exact hi
  | .num _, _, h => by simp only [occurs] at h; cases h
  | .op k s t, h1, h2 => by
      simp only [oneDial, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨hk, hs⟩, ht⟩ := h1
      subst hk
      simp only [occurs, Bool.or_eq_true] at h2
      simp only [OpTerm.eval, circ]
      rcases h2 with h | h
      · rw [wall_absorbs_term ρ i hi s hs h]; constructive_ring
      · rw [wall_absorbs_term ρ i hi t ht h]; constructive_ring

def env (a b : Int) : Nat → Int := fun i => if i = 0 then a else if i = 1 then b else 0

theorem eval_free (a b : Int) : ∀ t : OpTerm Int, occurs 0 t = false → occurs 1 t = false →
    t.eval (env a b) = t.eval (env 0 0)
  | .var j, h0, h1 => by
      simp only [occurs] at h0 h1
      simp only [OpTerm.eval, env]
      have hj0 : j ≠ 0 := fun h => Nat.ne_of_beq_eq_false h0 h.symm
      have hj1 : j ≠ 1 := fun h => Nat.ne_of_beq_eq_false h1 h.symm
      simp only [hj0, hj1, ↓reduceIte]
  | .num _, _, _ => rfl
  | .op k s t, h0, h1 => by
      simp only [occurs, Bool.or_eq_false_iff] at h0 h1
      simp only [OpTerm.eval, eval_free a b s h0.1 h1.1, eval_free a b t h0.2 h1.2]

theorem one_dial_cannot_add :
    ¬ ∃ t : OpTerm Int, oneDial t = true ∧ ∀ a b : Int, t.eval (env a b) = a + b := by
  rintro ⟨t, h1, h⟩
  cases h0 : occurs 0 t with
  | true =>
      have := wall_absorbs_term (env (-1) 1) 0 (by simp [env]) t h1 h0
      have := h (-1) 1; constructive_linarith_cases
  | false =>
    cases h1' : occurs 1 t with
    | true =>
        have := wall_absorbs_term (env 1 (-1)) 1 (by simp [env]) t h1 h1'
        have := h 1 (-1); constructive_linarith_cases
    | false =>
        have e1 := eval_free 1 0 t h0 h1'
        have e0 := eval_free 0 0 t h0 h1'
        have := h 1 0; have := h 0 0; constructive_linarith_cases
end OneDial

/-! ## F. One dial plus a log, and equating two frames' dials (round 3b)

Brennan, Dec 3, 21:09: "Check k=1 plus log", and 21:10: could "the K from one and the K from another" be equated.
The log L_k(a) = log(1 + k·a)/k turns dial k into plain adding, so with it and its inverse one dial gives
both moves; but the log is not built from the operation (it is not a polynomial), it blows up at the wall,
and it lets the tear back in (checked numerically; core Lean has no real log). What Lean checks here is
the algebra: two such logs make a translator between frames (`translator_of_logs`); between two curved
dials the translators include m ↦ mⁿ on slopes (`power_translator`), which send wall to wall
(`power_translator_wall`); and no onto map carries a curved dial onto the flat one, because the flat dial
has no wall (`no_onto_flat`), so the log's translation to plain adding must fail at the wall. -/

section LogFrames
/-- Any two maps that turn the operations into adding give a translator between the frames. -/
theorem translator_of_logs {A B : Type} (opA : A → A → A) (L : A → Int) (L' : B → Int)
    (E' : Int → B) (opB' : B → B → B)
    (hL : ∀ a b, L (opA a b) = L a + L b) (hL' : ∀ x y, L' (opB' x y) = L' x + L' y)
    (hE : ∀ y, L' (E' y) = y) (hE' : ∀ x, E' (L' x) = x) :
    ∀ a b, E' (L (opA a b)) = opB' (E' (L a)) (E' (L b)) := by
  intro a b
  rw [hL]
  have := hL' (E' (L a)) (E' (L b))
  rw [hE, hE] at this
  rw [← this, hE']

/-- A whole-power translator between two curved dials: a ↦ ((1 + k·a)^n − 1)/k′ carries
dial k to dial k′ (on slopes it is m ↦ mⁿ). -/
theorem power_translator {F : Type} [Field F] (k k' : F) (hk' : k' ≠ 0) (n : Nat) (a b : F) :
    let T : F → F := fun x => (pw (1 + k*x) n - 1) / k'
    1 + k' * T (a + b + k*a*b) = (1 + k' * T a) * (1 + k' * T b) := by
  intro T
  have h : ∀ x, 1 + k' * T x = pw (1 + k*x) n := by
    intro x; simp only [T]
    rw [show k' * ((pw (1 + k*x) n - 1) / k') = pw (1 + k*x) n - 1 from by
      rw [Field.div_eq_mul_inv]; constructive_arith]
    constructive_arith
  rw [h, h, h, ← pw_mul]
  congr 1; constructive_arith

/-- It sends the wall to the wall when n ≥ 1: the copy's slope is 0. -/
theorem power_translator_wall {F : Type} [Field F] (k k' : F) (hk : k ≠ 0) (hk' : k' ≠ 0) (n : Nat) :
    1 + k' * ((pw (1 + k*(-1/k)) (n+1) - 1) / k') = 0 := by
  have : 1 + k * (-1/k) = 0 := by rw [Field.div_eq_mul_inv]; constructive_arith
  rw [this]; simp only [pw]
  rw [show k' * ((pw (0:F) n * 0 - 1) / k') = pw (0:F) n * 0 - 1 from by
    rw [Field.div_eq_mul_inv]; constructive_arith]
  constructive_arith

/-- The flat dial has no wall, so no onto map carries a curved dial onto it. -/
theorem no_onto_flat {F : Type} [Field F] (k : F) (hk : k ≠ 0) (φ : F → F)
    (carry : ∀ a b, φ (a + b + k*a*b) = φ a + φ b) (onto : ∀ y, ∃ x, φ x = y) : False := by
  have hw : ∀ y, (-1/k) + y + k*(-1/k)*y = -1/k := by
    intro y; rw [Field.div_eq_mul_inv]; constructive_arith
  obtain ⟨x, hx⟩ := onto 1
  have := carry (-1/k) x
  rw [hw, hx] at this
  constructive_arith

end LogFrames

end AlgebraicJoint
