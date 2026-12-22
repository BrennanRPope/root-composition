/-
  FusedAlgebra.Topics.Lean_7_2_12__ChebyshevFromTheCircle: compose n times, look from the side (tree 7.2.12)
  ===========================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/7__pure-math/7_2_12__chebyshev-real-zeros/README.md.

  **The view.** Put an arrow (u, y) on the unit circle and turn it n times by its own angle. Its shadow on the floor, which
  started at u, is now at Tₙ(u): Chebyshev's polynomial is "compose n times, look from the side". The height is y times the
  running count Uₙ(u), Lucas's sequence with P = 2u, Q = 1 (`powOnDials_unit`). An arrow is a pair (re, im) on the dials
  k = 0, d, and "on the circle" means its norm re² + d·im² is 1; nothing needs a square root or an angle, so the view
  works over every commutative ring.

  **1. Composition.** Turning n times and then m times is turning n·m times, and the shadow after a turn depends only on
  the shadow before it. So Tₘ(Tₙ(u)) = Tₙₘ(u) (`cheb_cheb`).

  **2. Real zeros, and real levels.** Let x = a + b·i be complex. Walk along T₀, T₁, T₂, … and watch how far each arrow
  Tⱼ₊₁(x) has turned from the one before (`crossIm`). Each step turns it the same way, by b times a sum of squares
  (`crossIm_cheb`): the arrows wind one way when b > 0 and the other when b < 0. A zero, or any level c with −1 ≤ c ≤ 1,
  would need the winding to undo itself, and a sum of squares that starts at 1 can't. So b = 0: every solution of
  Tₙ(x) = c is real (`level_real`), and it lies between −1 and 1 (`level_between`).

  **What replaced what.** The earlier proof (Mathlib, `Lean_7_2_12__ChebyshevView.lean` in the page's folder) wrote x as
  the side view (z + z⁻¹)/2 of a complex z, which takes a square root of a complex number, and sizes of complex numbers.
  This one never leaves whole-number combinations of a, b and squares. It holds over any commutative ring with a notion of
  "not negative" (`NonnegPart`): every ordered field, and the constructive reals, where nobody can always decide a sign.

  Known: Chebyshev 1854; composition is textbook (Rivlin 1990); the turning count is the Christoffel–Darboux sum, used for
  real zeros in the theory of orthogonal polynomials and Sturm sequences. Ours: the pair-on-dials reading, the certificate
  for every level c at once, and the choice-free proofs.
-/
import FusedAlgebra.Topics.Lean_7_2_6__Dynamics
import FusedAlgebra.Topics.Lean_9_2_4__Patterns
import FusedAlgebra.Foundations.Lean_0_1_9__Aggregate
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals

namespace ChebyshevCircle

open CircleOp CircleOp.QuadraticPair CircleOp.E Lean.Grind Dynamics Patterns ComplexAnalysis

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## 1. Turn n times, look from the side -/

section Ring
variable {R : Type} [CommRing R]

/-- A pair multiplied by itself n times on dials k and d. -/
def powOnDials (k d : R) (w : QuadraticPair R) : Nat → QuadraticPair R
  | 0 => one
  | n + 1 => mulOnDials k d (powOnDials k d w n) w

theorem powOnDials_add (k d : R) (w : QuadraticPair R) (m : Nat) : ∀ n,
    powOnDials k d w (m + n) = mulOnDials k d (powOnDials k d w m) (powOnDials k d w n)
  | 0 => by show powOnDials k d w m = mulOnDials k d _ one; rw [mulOnDials_comm, one_mulOnDials]
  | n + 1 => by
    show mulOnDials k d (powOnDials k d w (m + n)) w = mulOnDials k d _ (mulOnDials k d _ w)
    rw [powOnDials_add k d w m n, mulOnDials_assoc]

/-- Turning n times, m times over, is turning n·m times. -/
theorem powOnDials_mul (k d : R) (w : QuadraticPair R) (n : Nat) : ∀ m,
    powOnDials k d (powOnDials k d w n) m = powOnDials k d w (n * m)
  | 0 => rfl
  | m + 1 => by
    show mulOnDials k d (powOnDials k d (powOnDials k d w n) m) _ = _
    rw [powOnDials_mul k d w n m, Nat.mul_succ, powOnDials_add]

/-- The two running counts step together: Tₙ₊₁ = u·Tₙ − (1 − u²)·Uₙ and Uₙ₊₁ = u·Uₙ + Tₙ, with U Lucas's sequence at
    P = 2u, Q = 1. Shape: one more turn, read on the floor and on the wall. -/
theorem cheb_lucas_step (u : R) : ∀ n, cheb u (n + 1) = u * cheb u n - (1 - u * u) * lucas (2 * u) 1 n ∧
    lucas (2 * u) 1 (n + 1) = u * lucas (2 * u) 1 n + cheb u n
  | 0 => ⟨by show u = u * 1 - _ * 0; constructive_ring, by show (1 : R) = u * 0 + 1; constructive_ring⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cheb_lucas_step u n
    constructor
    · show 2 * u * cheb u (n + 1) - cheb u n = _
      rw [h2]
      calc 2 * u * cheb u (n + 1) - cheb u n
          = u * cheb u (n + 1) + u * cheb u (n + 1) - cheb u n := by constructive_ring
        _ = u * cheb u (n + 1) + u * (u * cheb u n - (1 - u * u) * lucas (2 * u) 1 n) - cheb u n := by rw [← h1]
        _ = _ := by constructive_ring
    · show 2 * u * lucas (2 * u) 1 (n + 1) - 1 * lucas (2 * u) 1 n = _
      rw [h1]
      calc 2 * u * lucas (2 * u) 1 (n + 1) - 1 * lucas (2 * u) 1 n
          = u * lucas (2 * u) 1 (n + 1) + u * lucas (2 * u) 1 (n + 1) - lucas (2 * u) 1 n := by constructive_ring
        _ = u * lucas (2 * u) 1 (n + 1) + u * (u * lucas (2 * u) 1 n + cheb u n) - lucas (2 * u) 1 n := by rw [← h2]
        _ = _ := by constructive_ring

/-- **Turn an arrow on the circle n times and look from the side**: the shadow u goes to Tₙ(u), and the height y to
    y·Uₙ(u).
    Plain words: the shadow after n turns depends only on the shadow at the start.
    Formal: if re² + d·im² = 1 then (re, im)ⁿ = (Tₙ(re), im·Uₙ(re)) on dials 0 and d, in any commutative ring.
    Standard terms: Tₙ(cos θ) = cos nθ and sin nθ = sin θ·Uₙ₋₁(cos θ); de Moivre's formula at d = 1; solutions of Pell's
    equation at negative d. -/
theorem powOnDials_unit (d : R) (w : QuadraticPair R) (hw : normOnDials 0 d w = 1) : ∀ n,
    powOnDials 0 d w n = ⟨cheb w.re n, w.im * lucas (2 * w.re) 1 n⟩
  | 0 => QuadraticPair.ext rfl (by show (0 : R) = w.im * 0; constructive_ring)
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cheb_lucas_step w.re n
    have hd : d * w.im * w.im = 1 - w.re * w.re := by
      calc d * w.im * w.im = normOnDials 0 d w - w.re * w.re := by unfold normOnDials; constructive_ring
        _ = _ := by rw [hw]
    show mulOnDials 0 d (powOnDials 0 d w n) w = _
    rw [powOnDials_unit d w hw n, h1, h2]
    refine QuadraticPair.ext ?_ (by simp only [mulOnDials]; constructive_ring)
    show cheb w.re n * w.re - d * (w.im * lucas (2 * w.re) 1 n) * w.im =
      w.re * cheb w.re n - (1 - w.re * w.re) * lucas (2 * w.re) 1 n
    rw [← hd]; constructive_ring

/-- The arrow with shadow u and height 1, on the dial d = 1 − u² that puts it on the circle. -/
theorem normOnDials_shadow (u : R) : normOnDials 0 (1 - u * u) ⟨u, 1⟩ = 1 := by
  show u * u + 0 * u * 1 + (1 - u * u) * 1 * 1 = 1; constructive_ring

/-- Turning keeps the arrow on the circle. -/
theorem normOnDials_powOnDials_shadow (u : R) : ∀ n, normOnDials 0 (1 - u * u) (powOnDials 0 (1 - u * u) ⟨u, 1⟩ n) = 1
  | 0 => by show (1 : R) * 1 + 0 * 1 * 0 + (1 - u * u) * 0 * 0 = 1; constructive_ring
  | n + 1 => by
    show normOnDials _ _ (mulOnDials _ _ _ _) = _
    rw [normOnDials_mulOnDials, normOnDials_powOnDials_shadow u n, normOnDials_shadow]; constructive_ring

/-- **The circle after n turns**: Tₙ(u)² + (1 − u²)·Uₙ(u)² = 1. The arrow never leaves the circle.
    Standard terms: Pell's equation for polynomials; cos² + sin² = 1. -/
theorem cheb_sq_add (u : R) (n : Nat) :
    cheb u n * cheb u n + (1 - u * u) * (lucas (2 * u) 1 n * lucas (2 * u) 1 n) = 1 := by
  have h := normOnDials_powOnDials_shadow u n
  rw [powOnDials_unit _ _ (normOnDials_shadow u) n] at h
  refine Eq.trans ?_ h; unfold normOnDials; dsimp only; constructive_ring

/-- **Chebyshev's polynomials compose by multiplying their numbers**: Tₘ(Tₙ(u)) = Tₙₘ(u), for all m and n, in any
    commutative ring.
    Plain words: turn n times, look from the side, then turn that n-fold turn m times: it is n·m turns.
    Formal: cheb (cheb u n) m = cheb u (n·m) for the values of the polynomials at any u.
    Shape: zⁿ and then ()ᵐ is zⁿᵐ, seen in shadow. (Mathlib `Polynomial.Chebyshev.T_mul`; before this, core had
    T₂ ∘ T₃ = T₆, `Dynamics.cheb_comp`.) -/
theorem cheb_cheb (u : R) (m n : Nat) : cheb (cheb u n) m = cheb u (n * m) := by
  have h := powOnDials_mul 0 (1 - u * u) ⟨u, 1⟩ n m
  rw [powOnDials_unit _ _ (normOnDials_shadow u) (n * m), powOnDials_unit _ _ ?_ m] at h
  · rw [powOnDials_unit _ _ (normOnDials_shadow u) n] at h
    exact congrArg QuadraticPair.re h
  · exact normOnDials_powOnDials_shadow u n

/-- The heights compose along: Uₙₘ(u) = Uₙ(u)·Uₘ(Tₙ(u)). -/
theorem lucas_cheb (u : R) (m n : Nat) :
    lucas (2 * u) 1 (n * m) = lucas (2 * u) 1 n * lucas (2 * cheb u n) 1 m := by
  have h := powOnDials_mul 0 (1 - u * u) ⟨u, 1⟩ n m
  rw [powOnDials_unit _ _ (normOnDials_shadow u) (n * m), powOnDials_unit _ _ ?_ m] at h
  · rw [powOnDials_unit _ _ (normOnDials_shadow u) n] at h
    have h := congrArg QuadraticPair.im h
    dsimp only at h
    calc lucas (2 * u) 1 (n * m) = 1 * lucas (2 * u) 1 (n * m) := by constructive_ring
      _ = _ := by rw [← h]; constructive_ring
  · exact normOnDials_powOnDials_shadow u n

/-! ## 2. The arrows wind one way -/

/-- **How far p has turned from q**: Im(p·q̄), the signed area of the box on the arrows q and p. -/
def crossIm (p q : Cx R) : R := p.im * q.re - p.re * q.im

/-- One step of the ladder y ↦ 2x·y − (the one before) turns the arrow by 2b·|y|² more, b = Im x. -/
theorem crossIm_step (x p q : Cx R) :
    crossIm (2 * x * p - q) p = 2 * x.im * Cx.normSq p + crossIm p q := by
  show ((2 * x.re - 0 * x.im) * p.im + (2 * x.im + 0 * x.re) * p.re - q.im) * p.re -
    ((2 * x.re - 0 * x.im) * p.re - (2 * x.im + 0 * x.re) * p.im - q.re) * p.im = _
  unfold crossIm Cx.normSq; constructive_ring

/-- Multiplying by x turns the arrow by b·|p|². -/
theorem crossIm_mul_sub (x p q : Cx R) : crossIm (x * p - q) p = x.im * Cx.normSq p + crossIm p q := by
  show (x.re * p.im + x.im * p.re - q.im) * p.re - (x.re * p.re - x.im * p.im - q.re) * p.im = _
  unfold crossIm Cx.normSq; constructive_ring

/-- The squares gathered on the way from T₁ to Tₙ, counted twice, on top of a first 1. -/
def chebEnergy (x : Cx R) (n : Nat) : R := 1 + rsum (fun j => 2 * Cx.normSq (cheb x (j + 1))) n
/-- The squares gathered on the way from U₁ to Uₙ, counted twice. -/
def lucasEnergy (x : Cx R) (n : Nat) : R := rsum (fun j => 2 * Cx.normSq (lucas (2 * x) 1 (j + 1))) n

/-- **The arrows Tₙ(x) wind one way**: Im(Tₙ₊₁·T̄ₙ) = b·(1 + 2·Σ_{1 ≤ j ≤ n} |Tⱼ|²), with b = Im x.
    Shape: a fan of arrows, each turned from the last to the same side. Known as the Christoffel–Darboux sum. -/
theorem crossIm_cheb (x : Cx R) : ∀ n, crossIm (cheb x (n + 1)) (cheb x n) = x.im * chebEnergy x n
  | 0 => by show x.im * 1 - x.re * 0 = x.im * (1 + 0); constructive_ring
  | n + 1 => by
    show crossIm (2 * x * cheb x (n + 1) - cheb x n) (cheb x (n + 1)) = x.im * (1 + (_ + 2 * _))
    rw [crossIm_step, crossIm_cheb x n]; unfold chebEnergy; constructive_ring

theorem crossIm_lucas (x : Cx R) : ∀ n,
    crossIm (lucas (2 * x) 1 (n + 1)) (lucas (2 * x) 1 n) = x.im * lucasEnergy x n
  | 0 => by show (0 : R) * 0 - 1 * 0 = x.im * 0; constructive_ring
  | n + 1 => by
    show crossIm (2 * x * lucas (2 * x) 1 (n + 1) - 1 * lucas (2 * x) 1 n) (lucas (2 * x) 1 (n + 1)) = x.im * (_ + 2 * _)
    rw [show (1 : Cx R) * lucas (2 * x) 1 n = lucas (2 * x) 1 n from Semiring.one_mul _, crossIm_step,
      crossIm_lucas x n]
    unfold lucasEnergy; constructive_ring

end Ring

/-! ## 3. A notion of "not negative" -/

/-- **A notion of not negative on a commutative ring**: which numbers count as zero or more.
    Plain words: sums, products and squares are never negative, and a number that is not negative either way is zero.
    Formal: a cone P with P + P ⊆ P, P·P ⊆ P, all squares in P, P ∩ −P = {0}, on a ring where x² = 0 forces x = 0. It
    need not decide, for a given x, whether x or −x is in P, so it fits the constructive reals.
    Standard terms: a positive cone, a ring preordering (real algebra). -/
structure NonnegPart (R : Type) [CommRing R] where
  /-- **nonneg**: x counts as zero or more.
      Plain words: x is not below zero.
      Formal: membership in the cone P. -/
  nonneg : R → Prop
  add : ∀ {x y}, nonneg x → nonneg y → nonneg (x + y)
  mul : ∀ {x y}, nonneg x → nonneg y → nonneg (x * y)
  mul_self : ∀ x, nonneg (x * x)
  eq_zero : ∀ {x}, nonneg x → nonneg (-x) → x = 0
  eq_zero_of_mul_self : ∀ {x : R}, x * x = 0 → x = 0

namespace NonnegPart
variable {R : Type} [CommRing R] (P : NonnegPart R)

theorem one : P.nonneg 1 := by have := P.mul_self 1; rwa [show (1 : R) * 1 = 1 from Semiring.one_mul 1] at this
theorem zero : P.nonneg 0 := by have := P.mul_self 0; rwa [show (0 : R) * 0 = 0 from Semiring.zero_mul 0] at this
theorem normSq (z : Cx R) : P.nonneg (Cx.normSq z) := P.add (P.mul_self _) (P.mul_self _)
theorem two_mul {x : R} (h : P.nonneg x) : P.nonneg (2 * x) := by
  have := P.add h h; rwa [show x + x = 2 * x by constructive_ring] at this
theorem natCast : ∀ n : Nat, P.nonneg (n : R)
  | 0 => by rw [Semiring.natCast_zero]; exact P.zero
  | n + 1 => by rw [Semiring.natCast_succ]; exact P.add (natCast n) P.one
theorem rsum {f : Nat → R} (h : ∀ j, P.nonneg (f j)) : ∀ n, P.nonneg (E.rsum f n)
  | 0 => P.zero
  | n + 1 => P.add (rsum h n) (h n)

/-- If two numbers that are not negative add to zero, the first is zero. -/
theorem eq_zero_of_add {x y : R} (hx : P.nonneg x) (hy : P.nonneg y) (h : x + y = 0) : x = 0 :=
  P.eq_zero hx (by rwa [show -x = y by rw [show -x = y - (x + y) by constructive_ring, h]; constructive_ring])

/-- Any linearly ordered field, with its own 0 ≤ x. -/
def ofLinearOrder {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableEq K] [DecidableLE K] : NonnegPart K where
  nonneg x := 0 ≤ x
  add := OrderedFieldFacts.add_nonneg
  mul := OrderedFieldFacts.mul_nonneg
  mul_self := Moves.Missing.sq_nonneg
  eq_zero h1 h2 := Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) h1
  eq_zero_of_mul_self h := (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim (fun h => h) (fun h => h)

/-- Every positive number is two equal positive steps. -/
private theorem exists_half {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [OrderedRing α] [DecidableLE α] {x : α} (h : 0 < x) : ∃ e : α, 0 < e ∧ e + e = x := by
  have two : (0 : α) < 2 := by constructive_linarith
  refine ⟨x * (1 / 2), OrderedFieldFacts.mul_pos h (OrderedFieldFacts.one_div_pos two), ?_⟩
  calc x * (1 / 2) + x * (1 / 2) = x * (2 * (1 / 2)) := by constructive_ring
    _ = x := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt two)]; constructive_ring

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals in
/-- **The constructive reals**, with "no upper cut is below 0". Whether a given number is negative can't always be
    decided, and nothing here asks. -/
def ofConstructiveReals {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    [DecidableLE α] : NonnegPart (BracketConstructiveReal α) where
  nonneg a := ∃ x : Bracket α, BracketConstructiveReal.mk x = a ∧ ∀ n, 0 ≤ x.hi n
  add := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨Bracket.add x y, rfl, fun n => OrderedFieldFacts.add_nonneg (hx n) (hy n)⟩
  mul := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨Bracket.mul x y, rfl, fun n => ?_⟩
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg (hx n) (hy n))
      (mul_holds (x := x) (y := y) ⟨x.lo_le_hi n, OrderedFieldFacts.le_refl⟩ ⟨y.lo_le_hi n, OrderedFieldFacts.le_refl⟩).2
  mul_self a := by
    induction a using BracketConstructiveReal.ind with
    | h x => exact ⟨Bracket.mul x x, rfl, fun n => OrderedFieldFacts.le_trans (Moves.Missing.sq_nonneg (x.lo n))
        (mul_holds (holds_lo x n) (holds_lo x n)).2⟩
  eq_zero := by
    rintro _ ⟨x, rfl, hx⟩ ⟨y, hy, hy0⟩
    refine BracketConstructiveReal.sound ((equal_ofRat_iff x 0).2 fun n => ⟨?_, hx n⟩)
    have e : y ≈ Bracket.neg x := BracketConstructiveReal.exact hy
    refine if h : x.lo n ≤ 0 then h else ?_
    have h := OrderedFieldFacts.lt_of_not_le h
    obtain ⟨e', he, h6⟩ := exists_half h
    obtain ⟨m, hm⟩ := y.narrows e' he
    obtain ⟨p, hp, hq⟩ := shared_point_of_equal e (n + m)
    have h1 : y.lo m ≤ y.lo (n + m) := (holds_lo_later y (Nat.le_add_left m n)).1
    have h2 : x.lo n ≤ x.lo (n + m) := (holds_lo_later x (Nat.le_add_right n m)).1
    have h3 : p ≤ -x.lo (n + m) := hq.2
    have h4 := hy0 m
    have h5 := hp.1
    constructive_linarith
  eq_zero_of_mul_self := by
    intro a
    induction a using BracketConstructiveReal.ind with
    | h x =>
      intro h
      have hold := (equal_ofRat_iff (Bracket.mul x x) 0).1 (BracketConstructiveReal.exact h)
      -- a bracket that stays a distance l from 0 has squares that stay l² from 0, and the squares narrow onto 0
      have far : ∀ n (l : α), 0 < l * l → (∀ p, x.Holds n p → l * l ≤ p * p) → False := by
        intro n l hl hp
        obtain ⟨e, he, h5⟩ := exists_half hl
        obtain ⟨m, hm⟩ := (Bracket.mul x x).narrows e he
        have h1 := hp _ (holds_lo_later x (Nat.le_add_right n m))
        have h2 := mul_holds (holds_lo_later x (Nat.le_add_left m n)) (holds_lo_later x (Nat.le_add_left m n))
        have h3 := (hold m).1
        have h4 := h2.2
        constructive_linarith
      refine BracketConstructiveReal.sound ((equal_ofRat_iff x 0).2 fun n => ⟨?_, ?_⟩)
      · refine if h : x.lo n ≤ 0 then h else ?_
        have h := OrderedFieldFacts.lt_of_not_le h
        exact (far n (x.lo n) (OrderedFieldFacts.mul_pos h h) fun p hp => by
          have := OrderedFieldFacts.mul_nonneg (a := p - x.lo n) (b := p + x.lo n) (by have := hp.1; constructive_linarith)
            (by have := hp.1; constructive_linarith)
          rw [show (p - x.lo n) * (p + x.lo n) = p * p - x.lo n * x.lo n by constructive_ring] at this
          constructive_linarith).elim
      · refine if h : 0 ≤ x.hi n then h else ?_
        have h := OrderedFieldFacts.lt_of_not_le h
        have h' : 0 < -x.hi n := by constructive_linarith
        exact (far n (-x.hi n) (OrderedFieldFacts.mul_pos h' h') fun p hp => by
          have := OrderedFieldFacts.mul_nonneg (a := x.hi n - p) (b := -(p + x.hi n))
            (by have := hp.2; constructive_linarith) (by have := hp.2; constructive_linarith)
          rw [show (x.hi n - p) * -(p + x.hi n) = p * p - -x.hi n * -x.hi n by constructive_ring] at this
          constructive_linarith).elim

end NonnegPart

/-! ## 4. Every solution of Tₙ(x) = c is real, for −1 ≤ c ≤ 1 -/

section Zeros
variable {R : Type} [CommRing R] (P : NonnegPart R)

theorem chebEnergy_eq (x : Cx R) (n : Nat) : ∃ r, P.nonneg r ∧ chebEnergy x n = 1 + r :=
  ⟨_, P.rsum (fun _ => P.two_mul (P.normSq _)) n, rfl⟩

theorem lucasEnergy_eq (x : Cx R) (m : Nat) :
    ∃ r, P.nonneg r ∧ Cx.normSq (lucas (2 * x) 1 (m + 1)) + lucasEnergy x m = 1 + r := by
  match m with
  | 0 => exact ⟨0, P.zero, by show (1 * 1 + 0 * 0 : R) + 0 = 1 + 0; constructive_ring⟩
  | m + 1 =>
    refine ⟨Cx.normSq (lucas (2 * x) 1 (m + 1 + 1)) + (1 + rsum (fun j => 2 * Cx.normSq (lucas (2 * x) 1 (j + 1 + 1))) m),
      P.add (P.normSq _) (P.add P.one (P.rsum (fun _ => P.two_mul (P.normSq _)) m)), ?_⟩
    unfold lucasEnergy
    rw [rsum_shift, show Cx.normSq (lucas (2 * x) 1 (0 + 1)) = 1 by show (1 * 1 + 0 * 0 : R) = 1; constructive_ring]
    constructive_ring

/-- **Every solution of Tₙ(x) = c is real when −1 ≤ c ≤ 1**, looked for among all complex numbers, n ≥ 1.
    Plain words: the curve y = Tₙ(x) crosses every level in the band only on the real line.
    Formal: for a commutative ring R with a notion of not negative, x ∈ R[i], c ∈ R with 1 − c² not negative, and
    Tₙ₊₁(x) = c, the imaginary part of x is 0.
    Shape: write b for the imaginary part. The arrows T, U wind one way by S₂ and S₁, sums of squares from 1 up. Meeting the
    level c forces b⁴·S₁·S₂² + b²·c²·S₁·r² + b²·S₂·c²·(1 − c²) = 0. Nothing there is negative, so b⁴ = 0. At c = 0 this is
    "all zeros of Tₙ are real". -/
theorem level_real (m : Nat) (x : Cx R) (c : R) (hc : P.nonneg (1 - c * c)) (hx : cheb x (m + 1) = ⟨c, 0⟩) :
    x.im = 0 := by
  obtain ⟨r1, h1, e1⟩ := lucasEnergy_eq P x m
  obtain ⟨r2, h2, e2⟩ := chebEnergy_eq P x m
  obtain ⟨q, hq⟩ : ∃ q, q = lucas (2 * x) 1 (m + 1) := ⟨_, rfl⟩
  -- the first winding: T against U
  have E1 : -(c * q.im) = x.im * (1 + r1) := by
    have h := crossIm_mul_sub x (lucas (2 * x) 1 (m + 1)) (lucas (2 * x) 1 m)
    rw [show x * lucas (2 * x) 1 (m + 1) - lucas (2 * x) 1 m = ⟨c, 0⟩ from ?_, crossIm_lucas] at h
    · rw [← hq] at h e1
      calc -(c * q.im) = crossIm ⟨c, 0⟩ q := by unfold crossIm; dsimp only; constructive_ring
        _ = x.im * (Cx.normSq q + lucasEnergy x m) := by rw [h]; constructive_ring
        _ = _ := by rw [e1]
    · rw [← hx, (cheb_lucas_step x m).1, (cheb_lucas_step x m).2]; constructive_ring
  -- the second winding: (x² − 1)·U against T
  obtain ⟨r, hr⟩ : ∃ r, r = x * cheb x (m + 1) - cheb x m := ⟨_, rfl⟩
  have E2 : r.im * c = x.im * (Cx.normSq (⟨c, 0⟩ : Cx R) + (1 + r2)) := by
    have h := crossIm_mul_sub x (cheb x (m + 1)) (cheb x m)
    rw [← hr, crossIm_cheb, e2, hx] at h
    calc r.im * c = crossIm r ⟨c, 0⟩ := by unfold crossIm; dsimp only; constructive_ring
      _ = _ := by rw [h]; constructive_ring
  -- on the circle: r·U = T² − 1
  have E3 : r * q = ⟨c * c - 1, 0⟩ := by
    have hrU : r = (x * x - 1) * q := by
      rw [hr, hq, (cheb_lucas_step x m).1, (cheb_lucas_step x m).2]; constructive_ring
    have h := cheb_sq_add x (m + 1)
    rw [← hq, hx] at h
    calc r * q = ⟨c, 0⟩ * ⟨c, 0⟩ - (⟨c, 0⟩ * ⟨c, 0⟩ + (1 - x * x) * (q * q)) := by rw [hrU]; constructive_ring
      _ = ⟨c, 0⟩ * ⟨c, 0⟩ - 1 := by rw [h]
      _ = _ := Cx.ext' (by show c * c - 0 * 0 - 1 = c * c - 1; constructive_ring)
          (by show c * 0 + 0 * c - 0 = 0; constructive_ring)
  have re3 : r.re * q.re - r.im * q.im = c * c - 1 := congrArg Cx.re E3
  have im3 : r.re * q.im + r.im * q.re = 0 := congrArg Cx.im E3
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = Cx.normSq (⟨c, 0⟩ : Cx R) + r2 := ⟨_, rfl⟩
  have hs2n : P.nonneg s2 := hs2 ▸ P.add (P.normSq _) h2
  have E2' : r.im * c = x.im * (1 + s2) := by rw [E2, hs2]; constructive_ring
  clear E2 E3 hr hq hx hs2 e1 e2
  revert E1 E2' re3 im3
  generalize x.im = b; generalize r.re = u; generalize r.im = v; generalize q.re = p; generalize q.im = w
  intro E1 re3 im3 E2'
  -- what the two windings and the circle say together
  have key : b * b * (b * b) * (1 + r1) * ((1 + s2) * (1 + s2)) + (b * b * (c * c) * (1 + r1) * (u * u)
      + b * b * (1 + s2) * (c * c) * (1 - c * c)) = 0 := by
    have k1 : b * (1 + r1) * u = b * (1 + s2) * p := by
      calc b * (1 + r1) * u = -(c * (u * w + v * p)) + v * c * p := by rw [← E1]; constructive_ring
        _ = v * c * p := by rw [im3]; constructive_ring
        _ = _ := by rw [E2']
    have k2 : c * c * (u * p) = -(c * c * (1 - c * c)) - b * b * (1 + r1) * (1 + s2) := by
      calc c * c * (u * p) = c * c * (u * p - v * w) + (v * c) * (c * w) := by constructive_ring
        _ = c * c * (c * c - 1) + (v * c) * -(-(c * w)) := by rw [re3]; constructive_ring
        _ = _ := by rw [E2', E1]; constructive_ring
    calc _ = b * b * (b * b) * (1 + r1) * ((1 + s2) * (1 + s2)) + (c * c * u * b * (b * (1 + r1) * u)
            + b * b * (1 + s2) * (c * c) * (1 - c * c)) := by constructive_ring
      _ = b * b * (b * b) * (1 + r1) * ((1 + s2) * (1 + s2)) + (b * b * (1 + s2) * (c * c * (u * p))
            + b * b * (1 + s2) * (c * c) * (1 - c * c)) := by rw [k1]; constructive_ring
      _ = 0 := by rw [k2]; constructive_ring
  have sq := P.mul_self b
  have t1 : P.nonneg ((1 + r1) * ((1 + s2) * (1 + s2)) - 1) := by
    have := P.add h1 (P.mul (P.add P.one h1) (P.add (P.two_mul hs2n) (P.mul hs2n hs2n)))
    rwa [show r1 + (1 + r1) * (2 * s2 + s2 * s2) = (1 + r1) * ((1 + s2) * (1 + s2)) - 1 by constructive_ring] at this
  have t2 := P.mul (P.mul (P.mul sq (P.mul_self c)) (P.add P.one h1)) (P.mul_self u)
  have t3 := P.mul (P.mul (P.mul sq (P.add P.one hs2n)) (P.mul_self c)) hc
  exact P.eq_zero_of_mul_self (P.eq_zero_of_mul_self (x := b * b)
    (P.eq_zero_of_add (P.mul_self (b * b)) (P.add (P.mul (P.mul_self (b * b)) t1) (P.add t2 t3))
      (by rw [← key]; constructive_ring)))

/-! ## 5. … and lies between −1 and 1 -/

/-- The room left on the floor, 1 − u², in terms of the counts: Uₙ² = n² − 4(1 − u²)·Σ_{j<n} (n − j)·Uⱼ². Its two parts,
    the running total and the step between neighbours, are proved together. -/
theorem lucas_sq (u : R) : ∀ n : Nat, ∃ F G : R,
    (F = rsum (fun j => ((n - j : Nat) : R) * (lucas (2 * u) 1 j * lucas (2 * u) 1 j)) n) ∧
    (G = rsum (fun j => lucas (2 * u) 1 j * lucas (2 * u) 1 j) n) ∧
    lucas (2 * u) 1 n * lucas (2 * u) 1 n = (n : R) * n - 4 * (1 - u * u) * F ∧
    lucas (2 * u) 1 (n + 1) * lucas (2 * u) 1 (n + 1) - lucas (2 * u) 1 n * lucas (2 * u) 1 n =
      2 * n + 1 - 4 * (1 - u * u) * (G + lucas (2 * u) 1 n * lucas (2 * u) 1 n)
  | 0 => ⟨0, 0, rfl, rfl, by
      rw [Semiring.natCast_zero]; show (0 : R) * 0 = 0 * 0 - _; constructive_ring, by
      rw [Semiring.natCast_zero]; show (1 : R) * 1 - 0 * 0 = 2 * 0 + 1 - _ * (0 + 0 * 0); constructive_ring⟩
  | n + 1 => by
    obtain ⟨F, G, hF, hG, h1, h2⟩ := lucas_sq u n
    obtain ⟨a, ha⟩ : ∃ a, a = lucas (2 * u) 1 n := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = lucas (2 * u) 1 (n + 1) := ⟨_, rfl⟩
    refine ⟨F + G + a * a, G + a * a, ?_, ?_, ?_, ?_⟩
    · rw [hF, hG, ha]
      show _ = rsum (fun j => ((n + 1 - j : Nat) : R) * _) n + ((n + 1 - n : Nat) : R) * _
      rw [Nat.add_sub_cancel_left, ← rsum_add, Semiring.natCast_one, Semiring.one_mul]
      congr 1
      refine Moves.Limits.SeriesProduct.rsum_congr n fun j hj => ?_
      rw [Nat.succ_sub (Nat.le_of_lt hj), Semiring.natCast_succ]; constructive_ring
    · rw [hG, ha]; rfl
    · rw [← ha, ← hb] at h2
      rw [← hb, Semiring.natCast_succ]
      rw [← ha] at h1
      calc b * b = (b * b - a * a) + a * a := by constructive_ring
        _ = _ := by rw [h2, h1]; constructive_ring
    · rw [← ha, ← hb] at h2
      have hc : lucas (2 * u) 1 (n + 1 + 1) = 2 * u * b - a := by
        rw [ha, hb]; show 2 * u * _ - 1 * _ = _; constructive_ring
      -- neighbours on the circle: a² + b² − 2u·a·b = 1
      have cas : a * a + b * b - 2 * u * a * b = 1 := by
        have := cheb_sq_add u n
        rw [show cheb u n = b - u * a by rw [hb, ha, (cheb_lucas_step u n).2]; constructive_ring, ← ha] at this
        rw [← this]; constructive_ring
      rw [hc, ← hb, Semiring.natCast_succ]
      calc (2 * u * b - a) * (2 * u * b - a) - b * b
          = (b * b - a * a) + 2 * (a * a + b * b - 2 * u * a * b) - 4 * (1 - u * u) * (b * b) := by constructive_ring
        _ = _ := by rw [cas, h2]; constructive_ring

/-- **A real solution of Tₙ(a) = c with −1 ≤ c ≤ 1 has −1 ≤ a ≤ 1** (n ≥ 1 and n has an undo).
    Plain words: outside the band from −1 to 1 the curve has left the band of heights too.
    Formal: n²·(1 − a²) = (1 − c²) + 4(1 − a²)²·Σ (n − j)·Uⱼ(a)², and nothing on the right is negative.
    Shape: how much room is left on the floor, written as a sum of squares. -/
theorem level_between (n : Nat) (v a c : R) (hv : (n : R) * v = 1) (hc : P.nonneg (1 - c * c)) (ha : cheb a n = c) :
    P.nonneg (1 - a * a) := by
  obtain ⟨F, _, hF, _, h1, _⟩ := lucas_sq a n
  have hFn : P.nonneg F := hF ▸ P.rsum (fun j => P.mul (P.natCast _) (P.mul_self _)) n
  have hs := cheb_sq_add a n
  rw [ha, h1] at hs
  have hroom : 1 - a * a = v * v * ((1 - c * c) + 2 * (2 * ((1 - a * a) * (1 - a * a) * F))) := by
    calc 1 - a * a = (n * v) * (n * v) * (1 - a * a) := by rw [hv]; constructive_ring
      _ = v * v * ((c * c + (1 - a * a) * (n * n - 4 * (1 - a * a) * F)) - c * c
            + 2 * (2 * ((1 - a * a) * (1 - a * a) * F))) := by constructive_ring
      _ = _ := by rw [hs]
  rw [hroom]
  exact P.mul (P.mul_self v) (P.add hc (P.two_mul (P.two_mul (P.mul (P.mul_self _) hFn))))

/-- **All zeros of Tₙ are real and strictly inside (−1, 1)**, n ≥ 1, looked for among all complex numbers.
    Plain words: Chebyshev's curve has all its zeros on the real line, between −1 and 1 and never at the ends.
    Formal: Tₙ₊₁(x) = 0 in R[i] gives Im x = 0, 1 − (Re x)² not negative, and (1 − (Re x)²)·U² = 1 for a U in R, so the room
    1 − (Re x)² is never 0: it is 1/U².
    Shape: at a zero the arrow stands straight up, so its shadow is strictly inside the circle. -/
theorem zeros_real_inside (m : Nat) (x : Cx R) (hx : cheb x (m + 1) = 0) :
    x.im = 0 ∧ P.nonneg (1 - x.re * x.re) ∧ ∃ U, (1 - x.re * x.re) * (U * U) = 1 := by
  have him := level_real P m x 0 (by rw [show (1 : R) - 0 * 0 = 1 by constructive_ring]; exact P.one) hx
  -- on the real line the ladder over R[i] is the ladder over R
  have real : ∀ (a : R) n, cheb (⟨a, 0⟩ : Cx R) n = ⟨cheb a n, 0⟩ ∧ cheb (⟨a, 0⟩ : Cx R) (n + 1) = ⟨cheb a (n + 1), 0⟩ := by
    intro a n; induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * (⟨a, 0⟩ : Cx R) * cheb _ (n + 1) - cheb _ n = _
      rw [ih.1, ih.2]
      exact Cx.ext' (by show (2 * a - 0 * 0) * _ - (2 * 0 + 0 * a) * 0 - _ = 2 * a * _ - _; constructive_ring)
        (by show (2 * a - 0 * 0) * 0 + (2 * 0 + 0 * a) * _ - 0 = 0; constructive_ring)
  have hre : cheb x.re (m + 1) = 0 := by
    have h := (real x.re m).2
    rw [show (⟨x.re, 0⟩ : Cx R) = x from Cx.ext' rfl him.symm, hx] at h
    exact (congrArg Cx.re h).symm
  have hs := cheb_sq_add x.re (m + 1)
  rw [hre] at hs
  have hu : (1 - x.re * x.re) * (lucas (2 * x.re) 1 (m + 1) * lucas (2 * x.re) 1 (m + 1)) = 1 := by
    refine Eq.trans ?_ hs; constructive_ring
  refine ⟨him, ?_, _, hu⟩
  rw [show 1 - x.re * x.re = (1 - x.re * x.re) * (1 - x.re * x.re) *
      (lucas (2 * x.re) 1 (m + 1) * lucas (2 * x.re) 1 (m + 1)) by
    rw [Semiring.mul_assoc, hu]; constructive_ring]
  exact P.mul (P.mul_self _) (P.mul_self _)

end Zeros

end ChebyshevCircle
