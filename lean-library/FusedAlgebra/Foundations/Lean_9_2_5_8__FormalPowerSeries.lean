/-
  FusedAlgebra.Foundations.Lean_9_2_5_8__FormalPowerSeries: formal power series over any commutative ring (tree 9.2.5.8)
  ===================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_8__formal-power-series/README.md. Core Lean 4 only, no
  `sorry`, no choice, no real numbers.

  The picture. A formal power series is an endless list of coefficients c₀, c₁, c₂, …, read as c₀ + c₁·q + c₂·q² + ⋯;
  nothing is ever summed to a number, so nothing has to converge. Two series add coefficient by coefficient. They
  multiply like polynomials: the coefficient of qⁿ in f·g collects the products fᵢ·gⱼ along the staircase i + j = n
  (the Cauchy product).

  The one idea behind every law here: **a series is its constant term plus q times its tail**, f = f₀ + q·(tail f),
  where the tail is the list shifted one place to the left (`tail`). Peeling the constant term off the left factor
  gives (f·g)ₙ₊₁ = f₀·gₙ₊₁ + (tail f · g)ₙ (`coeff_mul_succ_peel_left`); peeling the last term off the staircase gives
  (f·g)ₙ₊₁ = (f · tail g)ₙ + fₙ₊₁·g₀ (`coeff_mul_succ_peel_right`). Commutativity and associativity then follow by one
  induction on n each, for every n at once and over every commutative ring: no case split, no reindexing of double sums.

  With those laws the series form a commutative ring (`commRing`), so the choice-free ring prover
  `constructive_ring` proves identities between series exactly as it does between numbers. That is what the Tate curve's
  invariants need (page 7.4.2.2), and the series already used on page 7.4.2.1 (coefficients n ↦ cₙ) are this object's
  coefficient lists.

  Standard terms: formal power series (algebra; Mathlib `PowerSeries`, written R⟦X⟧), the Cauchy product (analysis),
  generating function (combinatorics), an infinite stream with convolution (computer science; the z-transform of a
  causal signal in engineering). The tail is "divide by X after dropping the constant term" (Mathlib has no single
  name for it; it is the shift operator on sequences).

  Known math throughout; the peel-off proofs are the textbook induction for the Cauchy product. Nothing here is new.
-/

import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_0_3_1__E



open Lean.Grind

/-- **A formal power series** over R: its coefficients c₀, c₁, c₂, …, read as c₀ + c₁·q + c₂·q² + ⋯.
    Plain words: an endless list of numbers, one for each power of the variable.
    Formal: a function ℕ → R; equal when every coefficient is equal (`FormalPowerSeries.ext`).
    Standard terms: formal power series (algebra; Mathlib `PowerSeries`, R⟦X⟧); generating function (combinatorics);
    stream or infinite sequence (computer science). -/
structure FormalPowerSeries (R : Type) where
  /-- **coeff**: the coefficient of qⁿ. Standard terms: `PowerSeries.coeff` (Mathlib); the n-th term (sequences). -/
  coeff : Nat → R

namespace FormalPowerSeries

open CircleOp.E

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-- Two series are equal when every coefficient is. -/
theorem ext {f g : FormalPowerSeries R} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

/-! ## 1. Finite sums over any commutative ring

  The staircase sums use `CircleOp.E.rsum` (Σ over k < m). The page 9.2.5.4.4 versions of the facts below are stated
  for ordered fields; these hold in every commutative ring. -/

/-- Terms that agree below m give the same sum below m. -/
theorem sum_congr_below {f g : Nat → R} : ∀ m, (∀ k, k < m → f k = g k) → rsum f m = rsum g m
  | 0, _ => rfl
  | m + 1, h => by
    show rsum f m + f m = rsum g m + g m
    rw [sum_congr_below m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

/-- A sum of zeros is zero. -/
theorem sum_of_zeros (m : Nat) : rsum (fun _ => (0 : R)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => show rsum (fun _ => (0 : R)) m + 0 = 0; rw [ih]; exact OrderedFieldFacts.add_zero 0

/-! ## 2. The series operations -/

/-- **The constant series** c + 0·q + 0·q² + ⋯. Mathlib: `PowerSeries.C`. -/
def constant (c : R) : FormalPowerSeries R := ⟨fun n => match n with | 0 => c | _ + 1 => 0⟩

/-- **The variable** q = 0 + 1·q + 0·q² + ⋯. Mathlib: `PowerSeries.X`. -/
def indeterminate : FormalPowerSeries R := ⟨fun n => match n with | 1 => 1 | _ => 0⟩

/-- **The tail**: drop the constant term and shift every coefficient one place down, (f₀, f₁, f₂, …) ↦ (f₁, f₂, …).
    So f = f₀ + q·(tail f) (`constant_add_indeterminate_mul_tail`). Standard terms: the left shift (sequences, signal
    processing); (f − f₀)/X (Mathlib writes it with `PowerSeries.X` division). -/
def tail (f : FormalPowerSeries R) : FormalPowerSeries R := ⟨fun n => f.coeff (n + 1)⟩

/-- Coefficientwise sum. -/
def add (f g : FormalPowerSeries R) : FormalPowerSeries R := ⟨fun n => f.coeff n + g.coeff n⟩

/-- Coefficientwise negative. -/
def neg (f : FormalPowerSeries R) : FormalPowerSeries R := ⟨fun n => -f.coeff n⟩

/-- Coefficientwise difference. -/
def sub (f g : FormalPowerSeries R) : FormalPowerSeries R := ⟨fun n => f.coeff n - g.coeff n⟩

/-- **The Cauchy product**: the coefficient of qⁿ in f·g is Σ_{i ≤ n} fᵢ·gₙ₋ᵢ, the products along the staircase
    i + j = n. Mathlib: `PowerSeries` multiplication (`PowerSeries.coeff_mul`). -/
def mul (f g : FormalPowerSeries R) : FormalPowerSeries R :=
  ⟨fun n => rsum (fun i => f.coeff i * g.coeff (n - i)) (n + 1)⟩

instance : Add (FormalPowerSeries R) := ⟨add⟩
instance : Neg (FormalPowerSeries R) := ⟨neg⟩
instance : Sub (FormalPowerSeries R) := ⟨sub⟩
instance : Mul (FormalPowerSeries R) := ⟨mul⟩
instance : NatCast (FormalPowerSeries R) := ⟨fun n => constant (n : R)⟩
instance (n : Nat) : OfNat (FormalPowerSeries R) n := ⟨constant (n : R)⟩
instance : IntCast (FormalPowerSeries R) := ⟨fun i => constant (i : R)⟩
instance : SMul Nat (FormalPowerSeries R) := ⟨fun n f => mul (constant (n : R)) f⟩
instance : SMul Int (FormalPowerSeries R) := ⟨fun i f => mul (constant (i : R)) f⟩

/-- Powers by repeated multiplication: f⁰ = 1, fⁿ⁺¹ = fⁿ·f. -/
def pow (f : FormalPowerSeries R) : Nat → FormalPowerSeries R
  | 0 => 1
  | n + 1 => mul (pow f n) f

instance : HPow (FormalPowerSeries R) Nat (FormalPowerSeries R) := ⟨pow⟩

theorem coeff_add (f g : FormalPowerSeries R) (n : Nat) : (f + g).coeff n = f.coeff n + g.coeff n := rfl
theorem coeff_neg (f : FormalPowerSeries R) (n : Nat) : (-f).coeff n = -f.coeff n := rfl
theorem coeff_sub (f g : FormalPowerSeries R) (n : Nat) : (f - g).coeff n = f.coeff n - g.coeff n := rfl
theorem coeff_tail (f : FormalPowerSeries R) (n : Nat) : (tail f).coeff n = f.coeff (n + 1) := rfl
theorem coeff_mul (f g : FormalPowerSeries R) (n : Nat) :
    (f * g).coeff n = rsum (fun i => f.coeff i * g.coeff (n - i)) (n + 1) := rfl
theorem coeff_constant_zero (c : R) : (constant c).coeff 0 = c := rfl
theorem coeff_constant_succ (c : R) (n : Nat) : (constant c).coeff (n + 1) = 0 := rfl

/-- The numeral m as a series is the constant m. -/
theorem ofNat_eq_constant (m : Nat) : (OfNat.ofNat m : FormalPowerSeries R) = constant (m : R) := rfl

/-- The coefficients of the series 0 are all zero. -/
theorem coeff_zero_series (n : Nat) : (0 : FormalPowerSeries R).coeff n = 0 := by
  cases n with
  | zero => exact Semiring.natCast_zero
  | succ n => rfl

/-- The series 1 is 1 + 0·q + ⋯. -/
theorem coeff_one_series_zero : (1 : FormalPowerSeries R).coeff 0 = 1 := Semiring.natCast_one

theorem coeff_one_series_succ (n : Nat) : (1 : FormalPowerSeries R).coeff (n + 1) = 0 := rfl

/-- The tail of a constant is 0. -/
theorem tail_constant (c : R) : tail (constant c) = 0 :=
  ext fun n => (coeff_zero_series n).symm

/-! ## 3. Peeling the staircase -/

/-- The constant term of a product: (f·g)₀ = f₀·g₀. -/
theorem coeff_mul_zero (f g : FormalPowerSeries R) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  show (0 : R) + f.coeff 0 * g.coeff (0 - 0) = f.coeff 0 * g.coeff 0
  exact OrderedFieldFacts.zero_add _

/-- **Peel the left factor**: (f·g)ₙ₊₁ = f₀·gₙ₊₁ + (tail f · g)ₙ. In the picture: the first step of the staircase
    uses f's constant term; the rest is the same staircase for the shifted list. -/
theorem coeff_mul_succ_peel_left (f g : FormalPowerSeries R) (n : Nat) :
    (f * g).coeff (n + 1) = f.coeff 0 * g.coeff (n + 1) + (tail f * g).coeff n := by
  rw [coeff_mul, rsum_shift, coeff_mul]
  have e : (fun k => f.coeff (k + 1) * g.coeff (n + 1 - (k + 1))) = (fun k => (tail f).coeff k * g.coeff (n - k)) := by
    funext k; rw [Nat.add_sub_add_right]; rfl
  rw [e]; rfl

/-- **Peel the last step**: (f·g)ₙ₊₁ = (f · tail g)ₙ + fₙ₊₁·g₀. The last step of the staircase uses g's constant
    term; the rest is the staircase of f against the shifted g. -/
theorem coeff_mul_succ_peel_right (f g : FormalPowerSeries R) (n : Nat) :
    (f * g).coeff (n + 1) = (f * tail g).coeff n + f.coeff (n + 1) * g.coeff 0 := by
  rw [coeff_mul, coeff_mul]
  show rsum (fun i => f.coeff i * g.coeff (n + 1 - i)) (n + 1) + f.coeff (n + 1) * g.coeff (n + 1 - (n + 1)) =
    rsum (fun i => f.coeff i * g.coeff (n - i + 1)) (n + 1) + f.coeff (n + 1) * g.coeff 0
  rw [Nat.sub_self]
  congr 1
  apply sum_congr_below
  intro k hk
  rw [Nat.succ_sub (Nat.le_of_lt_succ hk)]

/-! ## 4. The ring laws, each by one induction or none -/

theorem add_zero (f : FormalPowerSeries R) : f + 0 = f :=
  ext fun n => by rw [coeff_add, coeff_zero_series]; exact OrderedFieldFacts.add_zero _

theorem add_comm (f g : FormalPowerSeries R) : f + g = g + f :=
  ext fun _ => OrderedFieldFacts.add_comm _ _

theorem add_assoc (f g h : FormalPowerSeries R) : f + g + h = f + (g + h) :=
  ext fun _ => Semiring.add_assoc _ _ _

theorem neg_add_cancel (f : FormalPowerSeries R) : -f + f = 0 :=
  ext fun n => by rw [coeff_add, coeff_neg, coeff_zero_series]; exact Ring.neg_add_cancel _

theorem sub_eq_add_neg (f g : FormalPowerSeries R) : f - g = f + -g :=
  ext fun _ => Ring.sub_eq_add_neg _ _

/-- **Commutativity**: f·g = g·f. One induction on n for all f, g: peel f off the left of f·g and off the right of
    g·f, and the two leftover staircases agree by the step before. -/
theorem mul_comm (f g : FormalPowerSeries R) : f * g = g * f := by
  apply ext
  intro n
  induction n generalizing f g with
  | zero => rw [coeff_mul_zero, coeff_mul_zero]; exact CommSemiring.mul_comm _ _
  | succ n ih =>
    rw [coeff_mul_succ_peel_left, coeff_mul_succ_peel_right, ih (tail f) g]
    constructive_ring

/-- **Distributivity**: f·(g + h) = f·g + f·h, term by term along the staircase. -/
theorem left_distrib (f g h : FormalPowerSeries R) : f * (g + h) = f * g + f * h := by
  apply ext; intro n
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, ← rsum_add]
  congr 1; funext i; rw [coeff_add]; exact Semiring.left_distrib _ _ _

theorem right_distrib (f g h : FormalPowerSeries R) : (f + g) * h = f * h + g * h := by
  rw [mul_comm, left_distrib, mul_comm h f, mul_comm h g]

theorem zero_mul (f : FormalPowerSeries R) : 0 * f = 0 := by
  apply ext; intro n
  rw [coeff_mul, coeff_zero_series]
  have e : (fun i => (0 : FormalPowerSeries R).coeff i * f.coeff (n - i)) = (fun _ => (0 : R)) := by
    funext i; rw [coeff_zero_series]; exact Semiring.zero_mul _
  rw [e]; exact sum_of_zeros _

theorem mul_zero (f : FormalPowerSeries R) : f * 0 = 0 := by rw [mul_comm]; exact zero_mul f

/-- **A constant times a series** scales every coefficient: (c·f)ₙ = c·fₙ. Peel the constant off: its tail is 0. -/
theorem coeff_constant_mul (c : R) (f : FormalPowerSeries R) (n : Nat) :
    (constant c * f).coeff n = c * f.coeff n := by
  cases n with
  | zero => rw [coeff_mul_zero]; rfl
  | succ n =>
    rw [coeff_mul_succ_peel_left, tail_constant, zero_mul, coeff_zero_series, coeff_constant_zero]
    exact OrderedFieldFacts.add_zero _

theorem one_mul (f : FormalPowerSeries R) : 1 * f = f := by
  apply ext; intro n
  rw [ofNat_eq_constant, coeff_constant_mul, Semiring.natCast_one]
  exact OrderedFieldFacts.one_mul _

theorem mul_one (f : FormalPowerSeries R) : f * 1 = f := by rw [mul_comm]; exact one_mul f

/-- Multiplying by a constant commutes with any product: (c·f)·g = c·(f·g). -/
theorem coeff_constant_mul_mul (c : R) (f g : FormalPowerSeries R) (n : Nat) :
    (constant c * f * g).coeff n = c * (f * g).coeff n := by
  rw [coeff_mul, coeff_mul, ← rsum_mul]
  congr 1; funext i; rw [coeff_constant_mul]; exact OrderedFieldFacts.mul_assoc _ _ _

/-- The tail of a product: tail (f·g) = f₀·(tail g) + (tail f)·g. -/
theorem tail_mul (f g : FormalPowerSeries R) : tail (f * g) = constant (f.coeff 0) * tail g + tail f * g := by
  apply ext; intro n
  rw [coeff_tail, coeff_mul_succ_peel_left, coeff_add, coeff_constant_mul, coeff_tail]

/-- **Associativity**: (f·g)·h = f·(g·h). One induction on n for all f: peel f off both sides; what is left on the
    left is the tail of f·g, which `tail_mul` splits into f₀·(tail g) and (tail f)·g, and the step before finishes. -/
theorem mul_assoc (f g h : FormalPowerSeries R) : f * g * h = f * (g * h) := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => rw [coeff_mul_zero, coeff_mul_zero, coeff_mul_zero, coeff_mul_zero]; exact Semiring.mul_assoc _ _ _
  | succ n ih =>
    rw [coeff_mul_succ_peel_left, tail_mul, right_distrib, coeff_add, coeff_constant_mul_mul, ih (tail f),
      coeff_mul_succ_peel_left (g := g * h), coeff_mul_succ_peel_left (f := g), coeff_mul_zero]
    constructive_ring

/-! ## 5. Numbers inside the series, and the commutative ring -/

theorem ofNat_succ (m : Nat) :
    (OfNat.ofNat (m + 1) : FormalPowerSeries R) = OfNat.ofNat m + 1 := by
  apply ext; intro n
  cases n with
  | zero =>
    show ((m + 1 : Nat) : R) = (m : R) + ((1 : Nat) : R)
    rw [Semiring.natCast_add]
  | succ n => show (0 : R) = 0 + 0; exact (OrderedFieldFacts.add_zero 0).symm

theorem neg_smul_int (i : Int) (f : FormalPowerSeries R) : (-i) • f = -(i • f) := by
  apply ext; intro n
  show (constant ((-i : Int) : R) * f).coeff n = -(constant (i : R) * f).coeff n
  rw [coeff_constant_mul, coeff_constant_mul, Ring.intCast_neg]
  exact OrderedFieldFacts.neg_mul _ _

theorem intCast_natCast_smul (m : Nat) (f : FormalPowerSeries R) : ((m : Int) : Int) • f = m • f := by
  show mul (constant ((m : Int) : R)) f = mul (constant (m : R)) f
  rw [OrderedFieldFacts.intCast_natCast]

theorem intCast_ofNat (m : Nat) :
    (Int.cast (OfNat.ofNat (α := Int) m) : FormalPowerSeries R) = OfNat.ofNat m := by
  show constant ((((m : Nat) : Int)) : R) = constant (m : R)
  rw [OrderedFieldFacts.intCast_natCast]

theorem intCast_neg (i : Int) : (Int.cast (-i) : FormalPowerSeries R) = -(Int.cast i) := by
  apply ext; intro n
  cases n with
  | zero => show ((-i : Int) : R) = -((i : Int) : R); exact Ring.intCast_neg i
  | succ n =>
    show (0 : R) = -0
    exact (OrderedFieldFacts.eq_neg_of_add_eq_zero (OrderedFieldFacts.add_zero 0))

/-- **The formal power series over a commutative ring form a commutative ring.** So `constructive_ring` proves
    identities between series. Mathlib: `PowerSeries.instCommRing`. -/
instance commRing : CommRing (FormalPowerSeries R) where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := ofNat_succ
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := neg_smul_int
  zsmul_natCast_eq_nsmul := intCast_natCast_smul
  intCast_ofNat := intCast_ofNat
  intCast_neg := intCast_neg
  mul_comm := mul_comm

example (f g : FormalPowerSeries R) : (f + g) ^ 2 = f ^ 2 + 2 * f * g + g ^ 2 := by constructive_ring

/-! ## 6. The variable and the tail -/

/-- Multiplying by q shifts every coefficient up one place: (q·f)₀ = 0 and (q·f)ₙ₊₁ = fₙ. -/
theorem coeff_indeterminate_mul_zero (f : FormalPowerSeries R) : (indeterminate * f).coeff 0 = 0 := by
  rw [coeff_mul_zero]; exact Semiring.zero_mul _

theorem coeff_indeterminate_mul_succ (f : FormalPowerSeries R) (n : Nat) :
    (indeterminate * f).coeff (n + 1) = f.coeff n := by
  rw [coeff_mul_succ_peel_left]
  have ht : tail (indeterminate : FormalPowerSeries R) = 1 := by
    apply ext; intro m
    cases m with
    | zero => exact (coeff_one_series_zero).symm
    | succ m => rfl
  rw [ht, one_mul]
  show (0 : R) * f.coeff (n + 1) + f.coeff n = f.coeff n
  rw [Semiring.zero_mul]; exact OrderedFieldFacts.zero_add _

/-- **A series is its constant term plus q times its tail**: f = f₀ + q·(tail f). -/
theorem constant_add_indeterminate_mul_tail (f : FormalPowerSeries R) :
    f = constant (f.coeff 0) + indeterminate * tail f := by
  apply ext; intro n
  cases n with
  | zero => rw [coeff_add, coeff_indeterminate_mul_zero]; exact (OrderedFieldFacts.add_zero _).symm
  | succ n => rw [coeff_add, coeff_indeterminate_mul_succ, coeff_constant_succ]; exact (OrderedFieldFacts.zero_add _).symm

/-- **q divides a series exactly when its constant term is 0**: then f = q·(tail f). Mathlib: `PowerSeries.X_dvd_iff`. -/
theorem eq_indeterminate_mul_tail_of_coeff_zero {f : FormalPowerSeries R} (h : f.coeff 0 = 0) :
    f = indeterminate * tail f := by
  conv => lhs; rw [constant_add_indeterminate_mul_tail f]
  apply ext; intro n
  rw [coeff_add, h]
  cases n with
  | zero => exact OrderedFieldFacts.zero_add _
  | succ n => rw [coeff_constant_succ]; exact OrderedFieldFacts.zero_add _

theorem coeff_zero_indeterminate_mul_eq (f : FormalPowerSeries R) : (indeterminate * f).coeff 0 = 0 :=
  coeff_indeterminate_mul_zero f

/-! ## 7. Setting q = 0 -/

/-- Setting q = 0 keeps the constant term: it respects sums and products. Mathlib: `PowerSeries.constantCoeff`. -/
theorem coeff_zero_add (f g : FormalPowerSeries R) : (f + g).coeff 0 = f.coeff 0 + g.coeff 0 := rfl
theorem coeff_zero_mul (f g : FormalPowerSeries R) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := coeff_mul_zero f g

/-- A whole number times a series scales every coefficient: (m·f)ₙ = m·fₙ. -/
theorem coeff_ofNat_mul (m : Nat) (f : FormalPowerSeries R) (n : Nat) :
    ((OfNat.ofNat m : FormalPowerSeries R) * f).coeff n = (m : R) * f.coeff n :=
  coeff_constant_mul (m : R) f n

/-! ## 8. Inverses: a series whose constant term has an inverse has one

  Picture: build the inverse g one coefficient at a time. The constant term of f·g must be 1, so g₀ is the inverse u
  of f₀. Each later coefficient of f·g must be 0; peeling f off the left, (f·g)ₙ₊₁ = f₀·gₙ₊₁ + (tail f · g)ₙ, and the
  second part only uses g₀, …, gₙ, which are already built, so gₙ₊₁ = −u·(tail f · g)ₙ. -/

/-- The inverse's coefficients up to step n (zero past n): step n + 1 adds gₙ₊₁ = −u·Σ_{i ≤ n} fᵢ₊₁·gₙ₋ᵢ. -/
def inverse_prefix (f : FormalPowerSeries R) (u : R) : Nat → Nat → R
  | 0 => fun k => match k with | 0 => u | _ + 1 => 0
  | n + 1 => fun k =>
      if k = n + 1 then -(u * rsum (fun i => f.coeff (i + 1) * inverse_prefix f u n (n - i)) (n + 1))
      else inverse_prefix f u n k

/-- **The inverse** of a series whose constant term has the inverse u (`mul_inverse_equal_one`). Its coefficient k is
    the one built at step k. Standard terms: the multiplicative inverse of a power series (Mathlib
    `PowerSeries.invOfUnit`); long division of series. -/
def inverse (f : FormalPowerSeries R) (u : R) : FormalPowerSeries R := ⟨fun k => inverse_prefix f u k k⟩

/-- A later step keeps every coefficient an earlier step built. -/
theorem inverse_prefix_succ_of_le (f : FormalPowerSeries R) (u : R) {n k : Nat} (h : k ≤ n) :
    inverse_prefix f u (n + 1) k = inverse_prefix f u n k := by
  show (if k = n + 1 then _ else inverse_prefix f u n k) = inverse_prefix f u n k
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))]

theorem inverse_prefix_of_le (f : FormalPowerSeries R) (u : R) {n k : Nat} (h : k ≤ n) :
    ∀ m, inverse_prefix f u (n + m) k = inverse_prefix f u n k
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, inverse_prefix_succ_of_le f u (Nat.le_trans h (Nat.le_add_right n m))]
    exact inverse_prefix_of_le f u h m

/-- A product's coefficient k only reads the right factor's coefficients up to k. -/
theorem coeff_mul_congr_right (f g h : FormalPowerSeries R) (k : Nat) (e : ∀ j, j ≤ k → g.coeff j = h.coeff j) :
    (f * g).coeff k = (f * h).coeff k := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr_below
  intro i _
  rw [e (k - i) (Nat.sub_le k i)]

/-- Every coefficient of f·(the prefix at step n), up to n, is that of the series 1. -/
theorem coeff_mul_inverse_prefix (f : FormalPowerSeries R) (u : R) (hu : f.coeff 0 * u = 1) :
    ∀ n k, k ≤ n → (f * ⟨inverse_prefix f u n⟩).coeff k = (1 : FormalPowerSeries R).coeff k
  | 0, k, h => by
    rw [Nat.le_zero.mp h, coeff_mul_zero, coeff_one_series_zero]
    exact hu
  | n + 1, k, h => by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · rw [coeff_mul_congr_right f _ ⟨inverse_prefix f u n⟩ k
        (fun j hj => inverse_prefix_succ_of_le f u (Nat.le_trans hj (Nat.le_of_lt_succ hlt)))]
      exact coeff_mul_inverse_prefix f u hu n k (Nat.le_of_lt_succ hlt)
    · rw [heq, coeff_mul_succ_peel_left, coeff_one_series_succ]
      have hS : (tail f * ⟨inverse_prefix f u (n + 1)⟩).coeff n
          = rsum (fun i => f.coeff (i + 1) * inverse_prefix f u n (n - i)) (n + 1) := by
        rw [coeff_mul]
        apply sum_congr_below
        intro i _
        show f.coeff (i + 1) * inverse_prefix f u (n + 1) (n - i) = f.coeff (i + 1) * inverse_prefix f u n (n - i)
        rw [inverse_prefix_succ_of_le f u (Nat.sub_le n i)]
      have hG : (⟨inverse_prefix f u (n + 1)⟩ : FormalPowerSeries R).coeff (n + 1)
          = -(u * rsum (fun i => f.coeff (i + 1) * inverse_prefix f u n (n - i)) (n + 1)) := by
        show (if n + 1 = n + 1 then _ else _) = _
        rw [ite_eq_left rfl]
      rw [hS, hG]
      apply Moves.ConstructiveRing.eq_of_sub_eq_mul_sub
        (-(rsum (fun i => f.coeff (i + 1) * inverse_prefix f u n (n - i)) (n + 1))) hu
      constructive_ring

/-- **A series whose constant term has an inverse has an inverse**: f·(inverse f u) = 1 when f₀·u = 1. One
    induction, every coefficient at once. Mathlib: `PowerSeries.mul_invOfUnit`, `PowerSeries.isUnit_iff_constantCoeff`. -/
theorem mul_inverse_equal_one (f : FormalPowerSeries R) (u : R) (hu : f.coeff 0 * u = 1) : f * inverse f u = 1 := by
  apply ext; intro k
  rw [coeff_mul_congr_right f (inverse f u) ⟨inverse_prefix f u k⟩ k (fun j hj => by
    show inverse_prefix f u j j = inverse_prefix f u k j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (inverse_prefix_of_le f u (Nat.le_refl j) m).symm)]
  exact coeff_mul_inverse_prefix f u hu k k (Nat.le_refl k)

end FormalPowerSeries
