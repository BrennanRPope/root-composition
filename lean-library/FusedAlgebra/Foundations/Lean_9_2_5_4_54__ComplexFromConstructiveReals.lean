/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals: complex numbers built from the
  constructive reals (tree 9.2.5.4.54)

  **The picture.** Take the constructive reals of page 9.2.5.4.53, built on the fractions of page 9.2.5.7, and
  the flat plane of pairs of them. Turning the plane a quarter turn, (x, y) ↦ (−y, x), is a map J with J·J = −1.
  The maps of the plane that commute with that quarter turn are exactly the turn-and-stretch maps
  [[a, −b], [b, a]], and multiplying two of them is multiplying a + bi by c + di. So the complex numbers are not a
  new kind of number laid over the reals: they are the reals' own plane, read as the maps that keep the quarter
  turn. Every number that is apart from zero has an inverse, built from its fractions step by step, and so does
  every complex number whose size is apart from zero.

  What is here, all free of `Classical.choice`:
  - `ConstructiveReal`: brackets of our own fractions, glued (page 9.2.5.4.53 at `Fraction`); `ConstructiveComplex`:
    pairs of them (page 9.2.5.4.53's `BracketConstructiveComplex` at `Fraction`), a commutative ring (page 7.2.2's
    `ComplexNumber.instCommutativeRing`) with i·i = −1.
  - No constructive real squares to −1 (`mul_self_ne_neg_one`), for brackets over any ordered field: a square's
    bracket always reaches 0 or above, −1's never does, and the bracket narrows.
  - Halves: 2·½ = 1 among constructive reals (`two_mul_half`), so an equation whose sides differ by twice a number
    forces it to 0 (`eq_zero_of_sub_eq_two_mul`), and 4x = 0 forces x = 0 (`eq_zero_of_four_mul_eq_zero`).
  - Inverses: a bracket whose lower ends rise above 0 has a reciprocal bracket (`recipOfPos`), and the number times
    its reciprocal is 1 (`mul_recipOfPos`); every constructive real apart from 0 has an inverse
    (`exists_mul_eq_one_of_apart`); every complex number whose squared size is apart from 0 has one too
    (`ConstructiveComplex.exists_mul_eq_one`).
  - A shared quarter turn makes every value complex, over any ring: if J commutes with every value and J·J = −1, then
    a + bi ↦ a + b·J keeps sums and products and commutes with every value (`complex_scalars_of_central_quarter_turn`).
  - The bridge to the plane, over any commutative ring: `turnStretch` sends a complex number to its 2×2 map,
    turns sums into sums and products into products, sends i to the quarter turn, and is one to one; the maps that
    commute with the quarter turn are exactly its values (`commutes_with_quarter_turn_iff_turn_stretch`).

  Known math: the complex numbers as pairs of reals (Hamilton 1837) and as the 2×2 real matrices commuting with a
  complex structure J (the standard matrix representation); the inverse of a constructive real apart from zero
  (Bishop 1967, Constructive Analysis; Bridges and Richman 1987); the constructive reals as a Heyting field. Ours:
  the build on brackets of choice-free fractions in core Lean, with no Mathlib, no Lean `Real` and no choice.
  Reframing, not new math. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals
import FusedAlgebra.Topics.Lean_7_1_2__LinearAlgebra

namespace Moves.Limits.ComplexFromConstructiveReals

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals
open CircleOp (ComplexNumber)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## No number squares to −1 -/

/-- **No constructive real squares to −1.**
    Plain words: a number times itself is never −1. The square's bracket always holds a point at or above 0 (the
    lower end times itself), and if the square were −1 it would hold −1 too at every step, so it could never
    narrow below a width of 1.
    Formal: for brackets over any ordered field, x·x ≠ −1 among constructive reals. -/
theorem mul_self_ne_neg_one (x : BracketConstructiveReal α) : x * x ≠ -1 := by
  induction x using BracketConstructiveReal.ind with
  | h b =>
  intro h
  have e := BracketConstructiveReal.exact h
  have e2 : mul b b ≈ ofRat (-1 : α) :=
    equal_trans e (equal_of_points fun n => ⟨-1, -1, neg_holds (ofRat_holds 1 n), ofRat_holds _ n, rfl⟩)
  have hold := (equal_ofRat_iff _ _).1 e2
  have half : (0 : α) < 1 / 2 := OrderedFieldFacts.one_div_pos (by constructive_linarith)
  obtain ⟨n, hn⟩ := (mul b b).narrows (1 / 2) half
  have h1 := (hold n).1
  have h2 := (mul_holds (holds_lo b n) (holds_lo b n)).2
  have h3 := OrderedFieldFacts.mul_self_nonneg (b.lo n)
  have h4 : (1 : α) / 2 < 1 := by
    have := OrderedFieldFacts.mul_one_div_cancel (a := (2 : α)) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    constructive_linarith
  constructive_linarith

/-! ## Halves -/

/-- **Two halves make one** among constructive reals: 2·½ = 1. -/
theorem two_mul_half : (2 : BracketConstructiveReal α) * BracketConstructiveReal.ofQ (1 / 2) = 1 := by
  show BracketConstructiveReal.mk (mul (ofRat (2 : α)) (ofRat (1 / 2))) = BracketConstructiveReal.mk (ofRat (1 : α))
  apply BracketConstructiveReal.sound
  refine equal_trans (mul_ofRat_equal _ _) (equal_of_points fun n => ⟨_, _, ofRat_holds _ n, ofRat_holds _ n, ?_⟩)
  exact OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt (by constructive_linarith))

/-- **Halving a difference**: where 2 has a half, if l = r and l − r = 2a, then a = 0.
    Plain words: an equation whose two sides differ by twice a number forces that number to 0. -/
theorem eq_zero_of_sub_eq_two_mul {R : Type} [CommRing R] {h a l r : R} (h2 : 2 * h = 1) (E : l = r)
    (hd : l - r = 2 * a) : a = 0 :=
  calc a = a * (2 * h) := by rw [h2]; constructive_ring
    _ = (2 * a) * h := by constructive_ring
    _ = (l - r) * h := by rw [hd]
    _ = (r - r) * h := by rw [E]
    _ = 0 := by constructive_ring

/-- **Quartering**: where 2 has a half, 4x = 0 forces x = 0. -/
theorem eq_zero_of_four_mul_eq_zero {R : Type} [CommRing R] {h x : R} (h2 : 2 * h = 1) (hx : 4 * x = 0) :
    x = 0 :=
  calc x = x * (2 * h) * (2 * h) := by rw [h2]; constructive_ring
    _ = (4 * x) * (h * h) := by constructive_ring
    _ = 0 := by rw [hx]; constructive_ring

/-! ## Reciprocals of numbers apart from zero -/

/-- **The reciprocal of a positive bracket.** If the lower end at step `n` is above 0, the reciprocal's bracket at
    step `k` runs from 1/hi to 1/lo at step `n + k`.
    Plain words: once a number is pinned above 0, flipping each end of its bracket pins its reciprocal.
    Formal: lo′ k = (hi (n + k))⁻¹, hi′ k = (lo (n + k))⁻¹; it narrows because 1/a − 1/b = (b − a)/(ab) and
    ab ≥ (lo n)². Standard terms: the reciprocal in interval arithmetic; the inverse of a constructive real apart
    from zero (Bishop). -/
def recipOfPos (x : Bracket α) (n : Nat) (hpos : 0 < x.lo n) : Bracket α where
  lo k := (x.hi (n + k))⁻¹
  hi k := (x.lo (n + k))⁻¹
  lo_le_hi k := by
    have hl : 0 < x.lo (n + k) := OrderedFieldFacts.lt_of_lt_of_le hpos (lo_mono x (Nat.le_add_right n k))
    have hh : x.lo (n + k) ≤ x.hi (n + k) := x.lo_le_hi _
    exact OrderedFieldFacts.inv_le_inv_of_le hl hh
  lo_up k := by
    have hl : 0 < x.lo (n + (k + 1)) := OrderedFieldFacts.lt_of_lt_of_le hpos (lo_mono x (Nat.le_add_right n _))
    have hh : x.hi (n + (k + 1)) ≤ x.hi (n + k) := x.hi_down _
    exact OrderedFieldFacts.inv_le_inv_of_le (OrderedFieldFacts.lt_of_lt_of_le hl (x.lo_le_hi _)) hh
  hi_down k := by
    have hl : 0 < x.lo (n + k) := OrderedFieldFacts.lt_of_lt_of_le hpos (lo_mono x (Nat.le_add_right n k))
    exact OrderedFieldFacts.inv_le_inv_of_le hl (x.lo_up _)
  narrows ε hε := by
    have hsq : 0 < x.lo n * x.lo n := OrderedFieldFacts.mul_pos hpos hpos
    obtain ⟨m, hm⟩ := x.narrows (ε * (x.lo n * x.lo n)) (OrderedFieldFacts.mul_pos hε hsq)
    refine ⟨m, ?_⟩
    have hl : 0 < x.lo (n + m) := OrderedFieldFacts.lt_of_lt_of_le hpos (lo_mono x (Nat.le_add_right n m))
    have hln : x.lo n ≤ x.lo (n + m) := lo_mono x (Nat.le_add_right n m)
    have hlh : x.lo (n + m) ≤ x.hi (n + m) := x.lo_le_hi _
    have hh : 0 < x.hi (n + m) := OrderedFieldFacts.lt_of_lt_of_le hl hlh
    have hgap : x.hi (n + m) - x.lo (n + m) ≤ ε * (x.lo n * x.lo n) :=
      OrderedFieldFacts.le_trans (gap_anti x (Nat.le_add_left m n)) hm
    -- 1/lo − 1/hi = (hi − lo)·(1/lo)·(1/hi), and (1/lo)·(1/hi) ≤ 1/(lo n)²
    have il := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hl)
    have ih := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hh)
    have key : (x.lo (n + m))⁻¹ - (x.hi (n + m))⁻¹ =
        (x.hi (n + m) - x.lo (n + m)) * ((x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹) :=
      calc (x.lo (n + m))⁻¹ - (x.hi (n + m))⁻¹
          = (x.hi (n + m) * (x.hi (n + m))⁻¹) * (x.lo (n + m))⁻¹
            - (x.lo (n + m) * (x.lo (n + m))⁻¹) * (x.hi (n + m))⁻¹ := by rw [il, ih]; constructive_ring
        _ = (x.hi (n + m) - x.lo (n + m)) * ((x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹) := by constructive_ring
    have hprod : (x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹ ≤ (x.lo n * x.lo n)⁻¹ := by
      have hsq' : x.lo n * x.lo n ≤ x.lo (n + m) * x.hi (n + m) :=
        OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right hln (OrderedFieldFacts.le_of_lt hpos))
          (OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans hln hlh)
            (OrderedFieldFacts.le_of_lt hl))
      have hsq'' : x.lo n * x.lo n ≤ x.hi (n + m) * x.lo (n + m) := by
        rw [OrderedFieldFacts.mul_comm (x.hi (n + m))]; exact hsq'
      rw [← OrderedFieldFacts.inv_mul_rev]
      exact OrderedFieldFacts.inv_le_inv_of_le hsq hsq''
    have hinvsq : 0 ≤ (x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹ :=
      OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (OrderedFieldFacts.inv_pos_of_pos hl)
        (OrderedFieldFacts.inv_pos_of_pos hh))
    have hgap0 : 0 ≤ x.hi (n + m) - x.lo (n + m) := by constructive_linarith
    have step1 : (x.hi (n + m) - x.lo (n + m)) * ((x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹)
        ≤ (ε * (x.lo n * x.lo n)) * ((x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹) :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right hgap hinvsq
    have step2 : (ε * (x.lo n * x.lo n)) * ((x.lo (n + m))⁻¹ * (x.hi (n + m))⁻¹)
        ≤ (ε * (x.lo n * x.lo n)) * (x.lo n * x.lo n)⁻¹ :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_left hprod
        (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hε hsq))
    have isq := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hsq)
    have step3 : (ε * (x.lo n * x.lo n)) * (x.lo n * x.lo n)⁻¹ = ε := by
      rw [show (ε * (x.lo n * x.lo n)) * (x.lo n * x.lo n)⁻¹ = ε * ((x.lo n * x.lo n) * (x.lo n * x.lo n)⁻¹) by
        constructive_ring, isq]
      constructive_ring
    show (x.lo (n + m))⁻¹ - (x.hi (n + m))⁻¹ ≤ ε
    rw [key]; rw [← step3]
    exact OrderedFieldFacts.le_trans step1 step2

/-- **A positive number times its reciprocal is 1.** At step k the number holds its own lower end at step n + k
    and the reciprocal holds that end's inverse, whose product is exactly 1. -/
theorem mul_recipOfPos (x : Bracket α) (n : Nat) (hpos : 0 < x.lo n) :
    mul x (recipOfPos x n hpos) ≈ ofRat (1 : α) := by
  refine equal_of_points fun k => ?_
  have hl : 0 < x.lo (n + k) := OrderedFieldFacts.lt_of_lt_of_le hpos (lo_mono x (Nat.le_add_right n k))
  have hx : x.Holds k (x.lo (n + k)) := holds_lo_later x (Nat.le_add_left k n)
  have hr : (recipOfPos x n hpos).Holds k (x.lo (n + k))⁻¹ :=
    ⟨OrderedFieldFacts.inv_le_inv_of_le hl (x.lo_le_hi _), OrderedFieldFacts.le_refl⟩
  exact ⟨_, _, mul_holds hx hr, ofRat_holds _ k, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hl)⟩

/-- **Apart from zero**: a constructive real is apart from 0 when some bracket for it has a step whose whole
    interval lies above 0 or below 0. This is the constructive form of x ≠ 0 (Bishop): it carries where the
    number leaves 0 behind. -/
def Apart (a : BracketConstructiveReal α) : Prop :=
  ∃ (x : Bracket α) (n : Nat), BracketConstructiveReal.mk x = a ∧ (0 < x.lo n ∨ x.hi n < 0)

/-- **Every constructive real apart from zero has an inverse.**
    Plain words: if a number is pinned above 0 (or below), flip its bracket's ends and you pin a number that
    multiplies it to 1.
    Formal: Apart a → ∃ b, a·b = 1. Standard terms: constructive reals form a Heyting field (Bishop 1967). -/
theorem exists_mul_eq_one_of_apart {a : BracketConstructiveReal α} (h : Apart a) :
    ∃ b, a * b = 1 := by
  obtain ⟨x, n, rfl, hx | hx⟩ := h
  · exact ⟨BracketConstructiveReal.mk (recipOfPos x n hx), BracketConstructiveReal.sound (mul_recipOfPos x n hx)⟩
  · have hpos : 0 < (neg x).lo n := by show 0 < -x.hi n; constructive_linarith
    refine ⟨-BracketConstructiveReal.mk (recipOfPos (neg x) n hpos), ?_⟩
    have e : BracketConstructiveReal.mk (neg x) * BracketConstructiveReal.mk (recipOfPos (neg x) n hpos) = 1 :=
      BracketConstructiveReal.sound (mul_recipOfPos (neg x) n hpos)
    rw [← BracketConstructiveReal.mk_neg] at e
    calc BracketConstructiveReal.mk x * -BracketConstructiveReal.mk (recipOfPos (neg x) n hpos)
        = -BracketConstructiveReal.mk x * BracketConstructiveReal.mk (recipOfPos (neg x) n hpos) := by
          constructive_ring
      _ = 1 := e

end Generic

/-! ## The bridge to the plane, over any commutative ring -/

section Plane
open Lean.Grind CircleOp
variable {R : Type} [CommRing R]

/-- **turn-and-stretch map**: a complex number a + bi as the map of the plane [[a, −b], [b, a]].
    Plain words: multiplying by a + bi turns the plane and stretches it; this is that map, written as a 2×2 table.
    Formal: turnStretch ⟨a, b⟩ = [[a, −b], [b, a]]. Standard terms: the matrix representation of ℂ in M₂(ℝ);
    a rotation-scaling (similarity) matrix in graphics. -/
def turnStretch (z : ComplexNumber R) : TwoByTwoMatrix R := ⟨z.re, -z.im, z.im, z.re⟩

/-- **The quarter turn** of the plane, (x, y) ↦ (−y, x): the table [[0, −1], [1, 0]]. -/
def quarterTurn : TwoByTwoMatrix R := ⟨0, -1, 1, 0⟩

/-- i is the quarter turn. -/
theorem turnStretch_imaginaryUnit : turnStretch (ComplexNumber.imaginaryUnit : ComplexNumber R) = quarterTurn := rfl

/-- The quarter turn done twice is −1: J·J = −1. -/
theorem quarterTurn_mul_self : TwoByTwoMatrix.mul (quarterTurn : TwoByTwoMatrix R) quarterTurn = TwoByTwoMatrix.smul (-1) TwoByTwoMatrix.one := by
  apply TwoByTwoMatrix.ext <;> show (_ : R) = _ <;> simp only [quarterTurn, TwoByTwoMatrix.mul, TwoByTwoMatrix.smul, TwoByTwoMatrix.one] <;> constructive_ring

/-- Products of complex numbers are products of their maps. -/
theorem turnStretch_mul (z w : ComplexNumber R) : turnStretch (z * w) = TwoByTwoMatrix.mul (turnStretch z) (turnStretch w) := by
  apply TwoByTwoMatrix.ext <;> simp only [turnStretch, TwoByTwoMatrix.mul, ComplexNumber.re_mul, ComplexNumber.im_mul] <;> constructive_ring

/-- Sums of complex numbers are sums of their maps. -/
theorem turnStretch_add (z w : ComplexNumber R) : turnStretch (z + w) = TwoByTwoMatrix.add (turnStretch z) (turnStretch w) := by
  apply TwoByTwoMatrix.ext <;> simp only [turnStretch, TwoByTwoMatrix.add, ComplexNumber.re_add, ComplexNumber.im_add] <;> constructive_ring

/-- 1 is the map that does nothing. -/
theorem turnStretch_one : turnStretch (1 : ComplexNumber R) = TwoByTwoMatrix.one :=
  TwoByTwoMatrix.ext rfl (show -(0 : R) = 0 by constructive_ring) rfl rfl

/-- Different complex numbers give different maps: the map's first column is the number. -/
theorem turnStretch_injective {z w : ComplexNumber R} (h : turnStretch z = turnStretch w) : z = w :=
  ComplexNumber.ext (congrArg TwoByTwoMatrix.topLeft h) (congrArg TwoByTwoMatrix.bottomLeft h)

/-- **Every turn-and-stretch map commutes with the quarter turn.** -/
theorem turnStretch_commutes (z : ComplexNumber R) :
    TwoByTwoMatrix.mul (turnStretch z) quarterTurn = TwoByTwoMatrix.mul quarterTurn (turnStretch z) := by
  apply TwoByTwoMatrix.ext <;> simp only [turnStretch, quarterTurn, TwoByTwoMatrix.mul] <;> constructive_ring

/-- **A map that commutes with the quarter turn is a turn and a stretch.**
    Plain words: if doing a map and then a quarter turn is the same as a quarter turn and then the map, the map
    can only turn and stretch the plane, never shear or squash one direction: it is multiplication by a
    complex number.
    Formal: A·J = J·A → A = turnStretch ⟨A₁₁, A₂₁⟩. -/
theorem eq_turnStretch_of_commutes (A : TwoByTwoMatrix R) (h : TwoByTwoMatrix.mul A quarterTurn = TwoByTwoMatrix.mul quarterTurn A) :
    A = turnStretch ⟨A.topLeft, A.bottomLeft⟩ := by
  have hb := congrArg TwoByTwoMatrix.topLeft h
  have hd := congrArg TwoByTwoMatrix.bottomLeft h
  simp only [TwoByTwoMatrix.mul, quarterTurn] at hb hd
  apply TwoByTwoMatrix.ext
  · rfl
  · show A.topRight = -A.bottomLeft
    calc A.topRight = A.topLeft * 0 + A.topRight * 1 := by constructive_ring
      _ = 0 * A.topLeft + -1 * A.bottomLeft := hb
      _ = -A.bottomLeft := by constructive_ring
  · rfl
  · show A.bottomRight = A.topLeft
    calc A.bottomRight = A.bottomLeft * 0 + A.bottomRight * 1 := by constructive_ring
      _ = 1 * A.topLeft + 0 * A.bottomLeft := hd
      _ = A.topLeft := by constructive_ring

/-- **The complex numbers are the maps of the plane that keep the quarter turn.**
    Plain words: among all 2×2 maps of the plane of numbers, the ones that commute with the quarter turn are
    exactly the turn-and-stretch maps, one for each complex number, and they add and multiply as complex numbers
    do. So the complex numbers are built from the plane of numbers and one quarter turn, nothing else.
    Formal: A·J = J·A ↔ ∃ z, A = turnStretch z; with `turnStretch_mul`, `turnStretch_add` and
    `turnStretch_injective`, ℂ ≅ the commutant of J in M₂(R). Standard terms: the centralizer of a complex
    structure J; ℂ as the algebra of similarity matrices. -/
theorem commutes_with_quarter_turn_iff_turn_stretch (A : TwoByTwoMatrix R) :
    TwoByTwoMatrix.mul A quarterTurn = TwoByTwoMatrix.mul quarterTurn A ↔ ∃ z : ComplexNumber R, A = turnStretch z :=
  ⟨fun h => ⟨_, eq_turnStretch_of_commutes A h⟩, fun ⟨z, hz⟩ => hz ▸ turnStretch_commutes z⟩

/-- **A complex number with an inverse size has an inverse**: if |z|²·s = 1 then z·(s·z̄) = 1. -/
theorem mul_ofReal_mul_conjugate_eq_one_of_squaredNorm_mul_eq_one {z : ComplexNumber R} {s : R} (inverse_size : ComplexNumber.squaredNorm z * s = 1) :
    z * (ComplexNumber.ofReal s * ComplexNumber.conjugate z) = 1 := by
  have e : z * (ComplexNumber.ofReal s * ComplexNumber.conjugate z) = ComplexNumber.ofReal s * (z * ComplexNumber.conjugate z) := by constructive_ring
  rw [e, ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm]
  apply ComplexNumber.ext
  · show s * ComplexNumber.squaredNorm z - 0 * 0 = 1; rw [← inverse_size]; constructive_ring
  · show s * 0 + 0 * ComplexNumber.squaredNorm z = 0; constructive_ring

end Plane

/-! ## A shared quarter turn makes every value complex, over any ring -/

section SharedQuarterTurn
open Lean.Grind
variable {R A : Type} [CommRing R] [Ring A]

/-- **The action of complex numbers through a quarter turn**: a + bi acts on the values A as f a + f b · J, where f
    puts plain numbers among the values and J is a quarter turn. -/
def quarterTurnAction (f : R → A) (J : A) (z : ComplexNumber R) : A := f z.re + f z.im * J

/-- **A shared quarter turn makes every value complex.**
    Plain words: take any system of values that multiply in order (they need not commute), with the plain numbers
    among them, and a quarter turn J that commutes with every value and squares to −1. Then the numbers a + bJ add and
    multiply exactly like complex numbers, i becomes J, and they commute with every value: the values carry the
    complex numbers as their scalars. No list of candidate number systems is needed; the shared quarter turn alone
    does it.
    Formal: for a ring A, a map f : R → A that keeps sums, differences and products, sends 0 to 0 and 1 to 1 and lands
    in the centre, and a central J with J·J = −1, the map a + bi ↦ f a + f b·J keeps products and sums, sends i to J,
    and lands in the centre. Standard terms: a complex structure; A becomes a ℂ-algebra (an algebra over the
    complex numbers) once a central square root of −1 is fixed. -/
theorem complex_scalars_of_central_quarter_turn (f : R → A) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsub : ∀ a b, f (a - b) = f a - f b) (hmul : ∀ a b, f (a * b) = f a * f b) (hzero : f 0 = 0) (hone : f 1 = 1)
    (hcen : ∀ r x, f r * x = x * f r) (J : A) (hJ : ∀ x, J * x = x * J) (hJJ : J * J = -1) :
    (∀ z w : ComplexNumber R, quarterTurnAction f J (z * w) = quarterTurnAction f J z * quarterTurnAction f J w) ∧
    (∀ z w : ComplexNumber R, quarterTurnAction f J (z + w) = quarterTurnAction f J z + quarterTurnAction f J w) ∧
    quarterTurnAction f J ComplexNumber.imaginaryUnit = J ∧
    (∀ (z : ComplexNumber R) (x : A), quarterTurnAction f J z * x = x * quarterTurnAction f J z) := by
  refine ⟨fun z w => ?_, fun z w => ?_, ?_, fun z x => ?_⟩
  · show f (z.re * w.re - z.im * w.im) + f (z.re * w.im + z.im * w.re) * J = _
    rw [hsub, hadd, hmul, hmul, hmul, hmul]
    have e1 : f z.re * (f w.im * J) = f z.re * f w.im * J := (Semiring.mul_assoc _ _ _).symm
    have e2 : f z.im * J * f w.re = f z.im * f w.re * J := by
      rw [Semiring.mul_assoc, hJ, ← Semiring.mul_assoc]
    have e3 : f z.im * J * (f w.im * J) = -(f z.im * f w.im) := by
      rw [Semiring.mul_assoc, ← Semiring.mul_assoc J, hJ, Semiring.mul_assoc, hJJ, ← Semiring.mul_assoc,
        OrderedFieldFacts.mul_neg, Semiring.mul_one]
    have expand : (f z.re + f z.im * J) * (f w.re + f w.im * J) =
        f z.re * f w.re + f z.re * (f w.im * J) + (f z.im * J * f w.re + f z.im * J * (f w.im * J)) := by
      rw [Semiring.left_distrib, Semiring.right_distrib, Semiring.right_distrib]
      constructive_ac
    show _ = (f z.re + f z.im * J) * (f w.re + f w.im * J)
    rw [expand, e1, e2, e3, Semiring.right_distrib, Ring.sub_eq_add_neg]
    constructive_ac
  · show f (z.re + w.re) + f (z.im + w.im) * J = (f z.re + f z.im * J) + (f w.re + f w.im * J)
    rw [hadd, hadd, Semiring.right_distrib]
    constructive_ac
  · show f 0 + f 1 * J = J
    rw [hzero, hone, Semiring.one_mul, Semiring.add_comm, Semiring.add_zero]
  · show (f z.re + f z.im * J) * x = x * (f z.re + f z.im * J)
    rw [Semiring.right_distrib, Semiring.left_distrib, hcen, Semiring.mul_assoc, hJ, ← Semiring.mul_assoc, hcen,
      Semiring.mul_assoc]

end SharedQuarterTurn

/-! ## The constructive reals and complex numbers on our own fractions -/

/-- **The constructive reals**: brackets of the fractions of page 9.2.5.7 (pairs of whole numbers compared by
    cross-multiplying), glued. Built this way, the numbers and everything proved about them generically are free
    of `Classical.choice`; core Lean's `Rat` would bring it in through its lowest-terms lemmas. -/
abbrev ConstructiveReal : Type := BracketConstructiveReal Moves.Fraction

/-- **The complex numbers from the constructive reals**: pairs of constructive reals, a commutative ring with
    i·i = −1. -/
abbrev ConstructiveComplex : Type := BracketConstructiveComplex Moves.Fraction

namespace ConstructiveComplex

/-- i·i = −1 for complex numbers built from the constructive reals. -/
theorem imaginaryUnit_mul_self_eq_neg_one : (ComplexNumber.imaginaryUnit : ConstructiveComplex) * ComplexNumber.imaginaryUnit = -1 := ComplexNumber.imaginaryUnit_mul_self_eq_neg_one

/-- **Every complex number whose squared size is apart from zero has an inverse.** -/
theorem exists_mul_eq_one {z : ConstructiveComplex} (h : Apart (ComplexNumber.squaredNorm z)) : ∃ w, z * w = 1 := by
  obtain ⟨s, hs⟩ := exists_mul_eq_one_of_apart h
  exact ⟨_, mul_ofReal_mul_conjugate_eq_one_of_squaredNorm_mul_eq_one hs⟩

end ConstructiveComplex

end Moves.Limits.ComplexFromConstructiveReals
