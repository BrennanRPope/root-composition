/-
  FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction: fractions without choice (tree 9.2.5.7)

  The project requires every proof to be constructive, without the axiom of choice (docs/CHOICE-FREE.md). Core
  Lean's fractions (`Rat`) keep every fraction in lowest terms, and the proofs inside
  `Rat`'s own addition and multiplication lean on the greatest common divisor, whose lemmas reach `Classical.choice`
  (`Nat.gcd` is defined by well-founded recursion). So every page that adds or multiplies a core fraction reaches
  choice, however its own proof is written (docs/CHOICE-FREE.md, step 3).

  **The picture.** A fraction is a pair of whole numbers, top over a positive bottom. Two pairs name the same fraction
  when they cross-multiply to the same whole number: 1/2 and 2/4, since 1·4 = 2·2. Gluing such pairs into one thing
  (Lean's quotient, `Quot.sound`) gives a fraction with plain `=`, and lowest terms are never needed for a fact to be
  true. Every law below comes down to a law of whole numbers, and core Lean's whole-number laws (`Int`) use only
  `propext`; the ring identities are done by the choice-free ring prover of page 9.2.5.

  **What is here.** `Fraction` with addition, multiplication, negation, subtraction, the inverse (0 has inverse 0, as
  in core Lean), division, order (≤ and <, both decidable), the commutative ring laws (as a `Lean.Grind.CommRing`, so
  `constructive_ring` works on it), the order laws the number pages lean on most, and a whole number at or above each
  fraction (`ceilNat`, the top divided by the bottom and rounded up), so whole numbers are unbounded in the fractions (the Archimedean property). The worked
  values of the limit pages (e, exp, log, cos, sin, the areas under x and x²) are stated on these fractions; brackets
  of fractions move onto it in later pieces, so the constructive reals (page 9.2.5.4.53) stop depending on core `Rat`.

  Known math: the field of fractions of the integers built as pairs modulo cross-multiplication (the standard
  construction of ℚ; Bishop works with fractions the same way). New here: only that the whole layer is checked free of
  choice on every build. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves

/-- A fraction written as a pair: a whole-number top over a positive whole-number bottom. Many pairs name the same
fraction (1/2, 2/4, −3/−6 is not allowed since the bottom is positive). -/
structure FractionPair where
  num : Int
  den : Int
  den_pos : 0 < den

namespace FractionPair

/-- Two pairs name the same fraction when they cross-multiply to the same whole number. -/
def Same (p q : FractionPair) : Prop := p.num * q.den = q.num * p.den

theorem same_refl (p : FractionPair) : Same p p := rfl

theorem same_symm {p q : FractionPair} (h : Same p q) : Same q p := h.symm

theorem same_trans {p q r : FractionPair} (h1 : Same p q) (h2 : Same q r) : Same p r := by
  unfold Same at *
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt q.den_pos)
  calc q.den * (p.num * r.den) = (p.num * q.den) * r.den := by constructive_ring
    _ = (q.num * p.den) * r.den := by rw [h1]
    _ = (q.num * r.den) * p.den := by constructive_ring
    _ = (r.num * q.den) * p.den := by rw [h2]
    _ = q.den * (r.num * p.den) := by constructive_ring

instance setoid : Setoid FractionPair := ⟨Same, ⟨same_refl, same_symm, same_trans⟩⟩

theorem one_pos : (0 : Int) < 1 := by decide

def add (p q : FractionPair) : FractionPair :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def mul (p q : FractionPair) : FractionPair :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def neg (p : FractionPair) : FractionPair := ⟨-p.num, p.den, p.den_pos⟩

/-- The inverse swaps top and bottom, moving the sign to the top; 0 goes to 0. -/
def inv (p : FractionPair) : FractionPair :=
  if h : 0 < p.num then ⟨p.den, p.num, h⟩
  else if h' : p.num < 0 then ⟨-p.den, -p.num, Int.neg_pos_of_neg h'⟩
  else ⟨0, 1, one_pos⟩

def ofInt (n : Int) : FractionPair := ⟨n, 1, one_pos⟩

/-- Cross-multiplied order: a/b ≤ c/d when a·d ≤ c·b. -/
def Le (p q : FractionPair) : Prop := p.num * q.den ≤ q.num * p.den

def Lt (p q : FractionPair) : Prop := p.num * q.den < q.num * p.den

theorem add_same {p p' q q' : FractionPair} (hp : Same p p') (hq : Same q q') : Same (add p q) (add p' q') := by
  unfold Same at *
  show (p.num * q.den + q.num * p.den) * (p'.den * q'.den) = (p'.num * q'.den + q'.num * p'.den) * (p.den * q.den)
  calc (p.num * q.den + q.num * p.den) * (p'.den * q'.den)
        = (p.num * p'.den) * (q.den * q'.den) + (q.num * q'.den) * (p.den * p'.den) := by constructive_ring
    _ = (p'.num * p.den) * (q.den * q'.den) + (q'.num * q.den) * (p.den * p'.den) := by rw [hp, hq]
    _ = (p'.num * q'.den + q'.num * p'.den) * (p.den * q.den) := by constructive_ring

theorem mul_same {p p' q q' : FractionPair} (hp : Same p p') (hq : Same q q') : Same (mul p q) (mul p' q') := by
  unfold Same at *
  show (p.num * q.num) * (p'.den * q'.den) = (p'.num * q'.num) * (p.den * q.den)
  calc (p.num * q.num) * (p'.den * q'.den) = (p.num * p'.den) * (q.num * q'.den) := by constructive_ring
    _ = (p'.num * p.den) * (q'.num * q.den) := by rw [hp, hq]
    _ = (p'.num * q'.num) * (p.den * q.den) := by constructive_ring

theorem neg_same {p p' : FractionPair} (hp : Same p p') : Same (neg p) (neg p') := by
  unfold Same at *
  show (-p.num) * p'.den = (-p'.num) * p.den
  calc (-p.num) * p'.den = -(p.num * p'.den) := by constructive_ring
    _ = -(p'.num * p.den) := by rw [hp]
    _ = (-p'.num) * p.den := by constructive_ring

/-- Same fractions have tops of the same sign (bottoms are positive). -/
theorem pos_of_same {p q : FractionPair} (h : Same p q) (hp : 0 < p.num) : 0 < q.num := by
  have h1 : 0 < p.num * q.den := Int.mul_pos hp q.den_pos
  rw [show p.num * q.den = q.num * p.den from h] at h1
  exact Int.pos_of_mul_pos_left h1 p.den_pos

theorem neg_of_same {p q : FractionPair} (h : Same p q) (hp : p.num < 0) : q.num < 0 := by
  have h' : Same (neg p) (neg q) := neg_same h
  have := pos_of_same h' (Int.neg_pos_of_neg hp)
  exact Int.neg_of_neg_pos this

theorem inv_same {p q : FractionPair} (h : Same p q) : Same (inv p) (inv q) := by
  unfold inv
  by_cases hp : 0 < p.num
  · have hq := pos_of_same h hp
    rw [dite_eq_left hp, dite_eq_left hq]
    show p.den * q.num = q.den * p.num
    calc p.den * q.num = q.num * p.den := Int.mul_comm _ _
      _ = p.num * q.den := h.symm
      _ = q.den * p.num := Int.mul_comm _ _
  · by_cases hn : p.num < 0
    · have hq := neg_of_same h hn
      have hq' : ¬ 0 < q.num := fun h0 => Int.lt_irrefl _ (Int.lt_trans h0 hq)
      rw [dite_eq_right hp, dite_eq_left hn, dite_eq_right hq', dite_eq_left hq]
      show (-p.den) * (-q.num) = (-q.den) * (-p.num)
      calc (-p.den) * (-q.num) = q.num * p.den := by constructive_ring
        _ = p.num * q.den := h.symm
        _ = (-q.den) * (-p.num) := by constructive_ring
    · have hq1 : ¬ 0 < q.num := fun h0 => hp (pos_of_same (same_symm h) h0)
      have hq2 : ¬ q.num < 0 := fun h0 => hn (neg_of_same (same_symm h) h0)
      rw [dite_eq_right hp, dite_eq_right hn, dite_eq_right hq1, dite_eq_right hq2]
      exact same_refl _

/-- Multiplying both sides by a positive whole number keeps the order and can be undone. -/
theorem le_mul_pos_iff {a b k : Int} (hk : 0 < k) : a * k ≤ b * k ↔ a ≤ b :=
  ⟨fun h => Int.le_of_mul_le_mul_right h hk, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)⟩

theorem le_same {p p' q q' : FractionPair} (hp : Same p p') (hq : Same q q') : Le p q ↔ Le p' q' := by
  unfold Le Same at *
  have hk : 0 < p.den * q.den := Int.mul_pos p.den_pos q.den_pos
  have hk' : 0 < p'.den * q'.den := Int.mul_pos p'.den_pos q'.den_pos
  rw [← le_mul_pos_iff hk', ← le_mul_pos_iff (a := p'.num * q'.den) hk]
  have e1 : p.num * q.den * (p'.den * q'.den) = (p'.num * q'.den) * (p.den * q.den) := by
    calc p.num * q.den * (p'.den * q'.den) = (p.num * p'.den) * (q.den * q'.den) := by constructive_ring
      _ = (p'.num * p.den) * (q.den * q'.den) := by rw [hp]
      _ = (p'.num * q'.den) * (p.den * q.den) := by constructive_ring
  have e2 : q.num * p.den * (p'.den * q'.den) = (q'.num * p'.den) * (p.den * q.den) := by
    calc q.num * p.den * (p'.den * q'.den) = (q.num * q'.den) * (p.den * p'.den) := by constructive_ring
      _ = (q'.num * q.den) * (p.den * p'.den) := by rw [hq]
      _ = (q'.num * p'.den) * (p.den * q.den) := by constructive_ring
  rw [e1, e2]

theorem lt_same {p p' q q' : FractionPair} (hp : Same p p') (hq : Same q q') : Lt p q ↔ Lt p' q' := by
  have h1 := le_same hq hp
  unfold Le Lt at *
  constructor
  · intro h; exact Int.lt_of_not_ge (fun h' => Int.not_le.mpr h (h1.mpr h'))
  · intro h; exact Int.lt_of_not_ge (fun h' => Int.not_le.mpr h (h1.mp h'))

end FractionPair

/-- A fraction: pairs that cross-multiply alike, glued into one. -/
def Fraction : Type := Quotient FractionPair.setoid

namespace Fraction

open FractionPair

/-- The fraction a pair names. -/
def mk (p : FractionPair) : Fraction := Quotient.mk _ p

theorem mk_eq_mk {p q : FractionPair} : mk p = mk q ↔ Same p q :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem ind {motive : Fraction → Prop} (h : ∀ p, motive (mk p)) (x : Fraction) : motive x :=
  Quotient.ind h x

def ofInt (n : Int) : Fraction := mk (FractionPair.ofInt n)

instance : IntCast Fraction := ⟨ofInt⟩
instance : NatCast Fraction := ⟨fun n => ofInt n⟩
instance (n : Nat) : OfNat Fraction n := ⟨ofInt n⟩

def add (x y : Fraction) : Fraction :=
  Quotient.lift₂ (fun p q => mk (FractionPair.add p q)) (fun _ _ _ _ hp hq => Quotient.sound (add_same hp hq)) x y

def mul (x y : Fraction) : Fraction :=
  Quotient.lift₂ (fun p q => mk (FractionPair.mul p q)) (fun _ _ _ _ hp hq => Quotient.sound (mul_same hp hq)) x y

def neg (x : Fraction) : Fraction :=
  Quotient.lift (fun p => mk (FractionPair.neg p)) (fun _ _ h => Quotient.sound (neg_same h)) x

def inv (x : Fraction) : Fraction :=
  Quotient.lift (fun p => mk (FractionPair.inv p)) (fun _ _ h => Quotient.sound (inv_same h)) x

instance : Add Fraction := ⟨add⟩
instance : Mul Fraction := ⟨mul⟩
instance : Neg Fraction := ⟨neg⟩
instance : Sub Fraction := ⟨fun x y => x + -y⟩
instance : Inv Fraction := ⟨inv⟩
instance : Div Fraction := ⟨fun x y => x * y⁻¹⟩

/-- Whole-number powers by repeated multiplication. -/
def pow (x : Fraction) : Nat → Fraction
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow Fraction Nat Fraction := ⟨pow⟩
instance : SMul Nat Fraction := ⟨fun n x => (n : Fraction) * x⟩
instance : SMul Int Fraction := ⟨fun n x => (n : Fraction) * x⟩

def Le (x y : Fraction) : Prop :=
  Quotient.liftOn₂ x y FractionPair.Le (fun _ _ _ _ hp hq => propext (le_same hp hq))

def Lt (x y : Fraction) : Prop :=
  Quotient.liftOn₂ x y FractionPair.Lt (fun _ _ _ _ hp hq => propext (lt_same hp hq))

instance : LE Fraction := ⟨Le⟩
instance : LT Fraction := ⟨Lt⟩

instance decLe (x y : Fraction) : Decidable (x ≤ y) :=
  Quotient.recOnSubsingleton₂ x y (fun p q => inferInstanceAs (Decidable (p.num * q.den ≤ q.num * p.den)))

instance decLt (x y : Fraction) : Decidable (x < y) :=
  Quotient.recOnSubsingleton₂ x y (fun p q => inferInstanceAs (Decidable (p.num * q.den < q.num * p.den)))

instance decEq (x y : Fraction) : Decidable (x = y) :=
  Quotient.recOnSubsingleton₂ x y (fun p q =>
    if h : p.num * q.den = q.num * p.den then isTrue (Quotient.sound h)
    else isFalse (fun e => h (Quotient.exact e)))

/-! ## Unfolding on pairs -/

@[simp] theorem mk_add (p q : FractionPair) : mk p + mk q = mk (FractionPair.add p q) := rfl
@[simp] theorem mk_mul (p q : FractionPair) : mk p * mk q = mk (FractionPair.mul p q) := rfl
@[simp] theorem mk_neg (p : FractionPair) : -mk p = mk (FractionPair.neg p) := rfl
@[simp] theorem mk_le (p q : FractionPair) : (mk p ≤ mk q) = (p.num * q.den ≤ q.num * p.den) := rfl
@[simp] theorem mk_lt (p q : FractionPair) : (mk p < mk q) = (p.num * q.den < q.num * p.den) := rfl
theorem ofInt_eq (n : Int) : (n : Fraction) = mk ⟨n, 1, one_pos⟩ := rfl
theorem ofNat_eq (n : Nat) : (OfNat.ofNat n : Fraction) = mk ⟨n, 1, one_pos⟩ := rfl
theorem natCast_eq (n : Nat) : ((n : Nat) : Fraction) = mk ⟨n, 1, one_pos⟩ := rfl

/-- Proves an equation of fractions built from pairs: glue, cross-multiply, unfold the pair arithmetic, then the
choice-free ring prover on whole numbers. -/
macro "fraction_ring" : tactic => `(tactic| (
  apply Quotient.sound; show _ * _ = _ * _
  simp only [FractionPair.add, FractionPair.mul, FractionPair.neg, FractionPair.ofInt, Int.natCast_zero,
    Int.natCast_one]
  constructive_ring))

/-! ## Ring laws, each a whole-number identity after cross-multiplying -/

theorem add_comm (x y : Fraction) : x + y = y + x := by
  induction x using ind; induction y using ind
  fraction_ring

theorem add_assoc (x y z : Fraction) : x + y + z = x + (y + z) := by
  induction x using ind; induction y using ind; induction z using ind
  fraction_ring

theorem add_zero (x : Fraction) : x + 0 = x := by
  induction x using ind
  fraction_ring

theorem neg_add_cancel (x : Fraction) : -x + x = 0 := by
  induction x using ind
  fraction_ring

theorem mul_comm (x y : Fraction) : x * y = y * x := by
  induction x using ind; induction y using ind
  fraction_ring

theorem mul_assoc (x y z : Fraction) : x * y * z = x * (y * z) := by
  induction x using ind; induction y using ind; induction z using ind
  fraction_ring

theorem mul_one (x : Fraction) : x * 1 = x := by
  induction x using ind
  fraction_ring

theorem one_mul (x : Fraction) : 1 * x = x := by rw [mul_comm, mul_one]

theorem mul_zero (x : Fraction) : x * 0 = 0 := by
  induction x using ind
  fraction_ring

theorem zero_mul (x : Fraction) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (x y z : Fraction) : x * (y + z) = x * y + x * z := by
  induction x using ind; induction y using ind; induction z using ind
  fraction_ring

theorem right_distrib (x y z : Fraction) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z, mul_comm z]

theorem natCast_succ (n : Nat) : ((n + 1 : Nat) : Fraction) = (n : Fraction) + 1 := by
  apply Quotient.sound; show _ * _ = _ * _; dsimp only [FractionPair.add, FractionPair.ofInt]
  rw [Int.natCast_add]; constructive_ring

theorem intCast_neg (n : Int) : ((-n : Int) : Fraction) = -(n : Fraction) := rfl

theorem intCast_natCast (n : Nat) : ((n : Int) : Fraction) = (n : Fraction) := rfl

theorem neg_smul_int (i : Int) (x : Fraction) : (-i) • x = -(i • x) := by
  induction x using ind
  fraction_ring

instance commRing : Lean.Grind.CommRing Fraction where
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
  ofNat_succ := natCast_succ
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := neg_smul_int
  mul_comm := mul_comm

example (a b : Fraction) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by constructive_ring

/-! ## Order -/

theorem le_refl (x : Fraction) : x ≤ x := by
  induction x using ind; exact Int.le_refl _

theorem le_trans {x y z : Fraction} : x ≤ y → y ≤ z → x ≤ z := by
  induction x using ind; induction y using ind; induction z using ind
  rename_i p q r
  simp only [mk_le]
  intro h1 h2
  refine Int.le_of_mul_le_mul_right (?_ : p.num * r.den * q.den ≤ r.num * p.den * q.den) q.den_pos
  have a1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt r.den_pos)
  have a2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt p.den_pos)
  calc p.num * r.den * q.den = p.num * q.den * r.den := by constructive_ring
    _ ≤ q.num * p.den * r.den := a1
    _ = q.num * r.den * p.den := by constructive_ring
    _ ≤ r.num * q.den * p.den := a2
    _ = r.num * p.den * q.den := by constructive_ring

theorem le_total (x y : Fraction) : x ≤ y ∨ y ≤ x := by
  induction x using ind; induction y using ind
  exact Int.le_total _ _

theorem le_antisymm {x y : Fraction} : x ≤ y → y ≤ x → x = y := by
  induction x using ind; induction y using ind
  intro h1 h2; exact Quotient.sound (Int.le_antisymm h1 h2)

theorem lt_iff_le_not_le {x y : Fraction} : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  induction x using ind; induction y using ind
  exact Int.lt_iff_le_and_not_ge

theorem not_le {x y : Fraction} : ¬ x ≤ y ↔ y < x := by
  induction x using ind; induction y using ind
  exact Int.not_le

theorem le_of_lt {x y : Fraction} (h : x < y) : x ≤ y := (lt_iff_le_not_le.mp h).1

theorem add_le_add_left {x y : Fraction} (h : x ≤ y) (z : Fraction) : z + x ≤ z + y := by
  induction x using ind; induction y using ind; induction z using ind
  rename_i p q r
  simp only [mk_add, mk_le] at h ⊢
  dsimp only [FractionPair.add]
  have k : 0 ≤ r.den * r.den := Int.le_of_lt (Int.mul_pos r.den_pos r.den_pos)
  have a := Int.mul_le_mul_of_nonneg_right h k
  have e1 : (r.num * p.den + p.num * r.den) * (r.den * q.den)
      = r.num * r.den * (p.den * q.den) + p.num * q.den * (r.den * r.den) := by constructive_ring
  have e2 : (r.num * q.den + q.num * r.den) * (r.den * p.den)
      = r.num * r.den * (p.den * q.den) + q.num * p.den * (r.den * r.den) := by constructive_ring
  rw [e1, e2]; exact Int.add_le_add_left a _

theorem mul_nonneg {x y : Fraction} : 0 ≤ x → 0 ≤ y → 0 ≤ x * y := by
  induction x using ind; induction y using ind
  rename_i p q
  simp only [mk_mul, ofNat_eq, mk_le]
  dsimp only [FractionPair.mul]
  intro h1 h2
  have h1' : 0 ≤ p.num := by
    have : 0 * p.den ≤ p.num * 1 := h1
    rw [Int.zero_mul, Int.mul_one] at this; exact this
  have h2' : 0 ≤ q.num := by
    have : 0 * q.den ≤ q.num * 1 := h2
    rw [Int.zero_mul, Int.mul_one] at this; exact this
  rw [Int.natCast_zero, Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg h1' h2'

/-! ## Inverses, powers by whole numbers, and the ordered-field classes -/

theorem inv_zero : (0 : Fraction)⁻¹ = 0 := rfl

theorem num_eq_zero_of_mk_eq_zero {p : FractionPair} (h : mk p = 0) : p.num = 0 := by
  have h' : p.num * 1 = 0 * p.den := Quotient.exact h
  rw [Int.mul_one, Int.zero_mul] at h'; exact h'

/-- Whole numbers sit in the fractions without two landing on one: a whole number is the fraction a/1, and a/1 = b/1
only when a = b. -/
theorem intCast_inj {a b : Int} (h : (a : Fraction) = (b : Fraction)) : a = b := by
  have h' : a * 1 = b * 1 := Quotient.exact h
  rwa [Int.mul_one, Int.mul_one] at h'

/-- A fraction times its bottom is its top: (a/b)·b = a, for the pair a/b. -/
theorem mk_mul_den (p : FractionPair) : mk p * (p.den : Fraction) = (p.num : Fraction) :=
  Quotient.sound (show p.num * p.den * 1 = p.num * (p.den * 1) by
    rw [Int.mul_one, Int.mul_one])

/-- Every fraction is named by some pair (the pair it was built from). -/
theorem exists_mk (x : Fraction) : ∃ p, mk p = x :=
  ind (motive := fun x => ∃ p, mk p = x) (fun p => ⟨p, rfl⟩) x

/-- A whole-number power, read as a fraction, is the power of the fraction. -/
theorem intCast_pow (t : Int) : ∀ n : Nat, ((t ^ n : Int) : Fraction) = (t : Fraction) ^ n
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    rw [Int.pow_succ, OrderedFieldFacts.intCast_mul, intCast_pow t n]; rfl

theorem mul_inv_cancel {x : Fraction} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  induction x using ind
  rename_i p
  have hn : p.num ≠ 0 := fun h0 => hx (Quotient.sound (show p.num * 1 = 0 * p.den by
    rw [h0, Int.zero_mul, Int.zero_mul]))
  show mk (FractionPair.mul p (FractionPair.inv p)) = mk ⟨1, 1, one_pos⟩
  apply Quotient.sound
  unfold FractionPair.inv
  by_cases hp : 0 < p.num
  · rw [dite_eq_left hp]; show p.num * p.den * 1 = 1 * (p.den * p.num); constructive_ring
  · by_cases hm : p.num < 0
    · rw [dite_eq_right hp, dite_eq_left hm]
      show p.num * -p.den * 1 = 1 * (p.den * -p.num); constructive_ring
    · exact absurd (Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hm)) hn

theorem inv_one : (1 : Fraction)⁻¹ = 1 := rfl

theorem inv_inv (x : Fraction) : x⁻¹⁻¹ = x := by
  induction x using ind
  rename_i p
  show mk (FractionPair.inv (FractionPair.inv p)) = mk p
  apply Quotient.sound
  unfold FractionPair.inv
  by_cases hp : 0 < p.num
  · rw [dite_eq_left hp, dite_eq_left p.den_pos]; show p.num * p.den = p.num * p.den; rfl
  · by_cases hm : p.num < 0
    · rw [dite_eq_right hp, dite_eq_left hm]
      have h1 : ¬ 0 < -p.den := fun h => Int.lt_irrefl _ (Int.lt_trans (Int.neg_neg_of_pos p.den_pos) h)
      have h2 : -p.den < 0 := Int.neg_neg_of_pos p.den_pos
      rw [dite_eq_right h1, dite_eq_left h2]
      show (- -p.num) * p.den = p.num * (- -p.den); constructive_ring
    · have h0 : p.num = 0 := Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hm)
      rw [dite_eq_right hp, dite_eq_right hm]
      show (0 : Int) * p.den = p.num * 1; rw [h0, Int.zero_mul, Int.zero_mul]

/-- Powers by a whole number of any sign. -/
def zpow (x : Fraction) : Int → Fraction
  | .ofNat n => x ^ n
  | .negSucc n => (x ^ (n + 1))⁻¹

instance : HPow Fraction Int Fraction := ⟨zpow⟩

/-- Adding fractions groups any way and has 0 on the left: what core Lean's list sums ask for (`List.sum_append`). -/
instance : Std.Associative (α := Fraction) (· + ·) := ⟨fun a b c => by constructive_ring⟩

instance : Std.LawfulLeftIdentity (α := Fraction) (· + ·) 0 where
  left_id a := by constructive_ring

theorem zero_ne_one : (0 : Fraction) ≠ 1 := by
  intro h
  have h' : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
  exact absurd h' (by decide)

instance field : Lean.Grind.Field Fraction where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    cases n with
    | ofNat n =>
      cases n with
      | zero => show x ^ 0 = (x ^ 0)⁻¹; rfl
      | succ n => rfl
    | negSucc n => show x ^ (n + 1) = (x ^ (n + 1))⁻¹⁻¹; rw [inv_inv]

theorem add_le_left_iff {a b : Fraction} (c : Fraction) : a ≤ b ↔ a + c ≤ b + c := by
  constructor
  · intro h; rw [add_comm a, add_comm b]; exact add_le_add_left h c
  · intro h
    have := add_le_add_left h (-c)
    have e : ∀ x : Fraction, -c + (x + c) = x := fun x => by constructive_ring
    rwa [e, e] at this

theorem mul_lt_mul_of_pos_left {a b c : Fraction} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  induction a using ind; induction b using ind; induction c using ind
  rename_i p q r
  simp only [mk_mul, mk_lt, ofNat_eq] at h hc ⊢
  dsimp only [FractionPair.mul]
  have hr : 0 < r.num := by
    have : 0 * r.den < r.num * 1 := hc
    rwa [Int.zero_mul, Int.mul_one] at this
  have k : 0 < r.num * r.den := Int.mul_pos hr r.den_pos
  have a1 := Int.mul_lt_mul_of_pos_right h k
  calc r.num * p.num * (r.den * q.den) = p.num * q.den * (r.num * r.den) := by constructive_ring
    _ < q.num * p.den * (r.num * r.den) := a1
    _ = r.num * q.num * (r.den * p.den) := by constructive_ring

theorem mul_lt_mul_of_pos_right {a b c : Fraction} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_lt_mul_of_pos_left h hc

instance : Std.IsLinearOrder Fraction where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := le_total

instance : Std.LawfulOrderLT Fraction where
  lt_iff _ _ := lt_iff_le_not_le

instance : Lean.Grind.OrderedAdd Fraction where
  add_le_left_iff := add_le_left_iff

instance : Lean.Grind.OrderedRing Fraction where
  zero_lt_one := by decide
  mul_lt_mul_of_pos_left := mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := mul_lt_mul_of_pos_right

end Fraction

namespace FractionPair

/-! ## A whole number at or above every fraction (the Archimedean property) -/

/-- The ceiling of a pair as a whole number: the least j with num ≤ j · den (0 when num ≤ 0). With den = d + 1 and
    num = n ≥ 0 it is (n + d)/(d + 1), whole-number division rounding down. -/
def ceilPair (p : FractionPair) : Nat :=
  match p.num with
  | .ofNat n => (n + (p.den.toNat - 1)) / p.den.toNat
  | .negSucc _ => 0

/-- Whole-number ceiling, read off: (n + d)/(d + 1) ≤ j exactly when n ≤ j · (d + 1). -/
theorem nat_ceil_le_iff (n d j : Nat) : (n + d) / (d + 1) ≤ j ↔ n ≤ j * (d + 1) := by
  have key : (n + d) / (d + 1) < j + 1 ↔ n + d < (j + 1) * (d + 1) := Nat.div_lt_iff_lt_mul (Nat.succ_pos d)
  rw [Nat.succ_mul, ← Nat.add_assoc] at key
  exact ⟨fun h => Nat.le_of_add_le_add_right (Nat.le_of_lt_succ (key.1 (Nat.lt_succ_of_le h))),
    fun h => Nat.le_of_lt_succ (key.2 (Nat.lt_succ_of_le (Nat.add_le_add_right h d)))⟩

/-- The ceiling of a pair is at most j exactly when the pair is at most j: num ≤ j · den. -/
theorem ceilPair_le_iff (p : FractionPair) (j : Nat) : ceilPair p ≤ j ↔ p.num ≤ (j : Int) * p.den := by
  have hD : ((p.den.toNat : Nat) : Int) = p.den := Int.toNat_of_nonneg (Int.le_of_lt p.den_pos)
  have hjd : 0 ≤ (j : Int) * p.den := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt p.den_pos)
  unfold ceilPair
  generalize hn : p.num = m
  cases m with
  | ofNat n =>
    obtain ⟨d, hd⟩ : ∃ d, p.den.toNat = d + 1 := match h : p.den.toNat with
      | 0 => absurd (show p.den ≤ 0 by rw [← hD, h]; exact Int.le_refl 0) (Int.not_le.2 p.den_pos)
      | d + 1 => ⟨d, rfl⟩
    show (n + (p.den.toNat - 1)) / p.den.toNat ≤ j ↔ ((n : Nat) : Int) ≤ (j : Int) * p.den
    rw [hd, Nat.add_sub_cancel, nat_ceil_le_iff, ← hD, hd, ← Int.natCast_mul]
    exact Int.ofNat_le.symm
  | negSucc n =>
    exact ⟨fun _ => Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) hjd, fun _ => Nat.zero_le j⟩

/-- Pairs that name the same fraction have the same ceiling. -/
theorem ceilPair_same {p q : FractionPair} (h : Same p q) : ceilPair p = ceilPair q := by
  have iff : ∀ j : Nat, ceilPair p ≤ j ↔ ceilPair q ≤ j := fun j => by
    rw [ceilPair_le_iff, ceilPair_le_iff, ← le_mul_pos_iff (k := q.den) q.den_pos,
      ← le_mul_pos_iff (a := q.num) (k := p.den) p.den_pos]
    unfold Same at h
    rw [h, show (j : Int) * p.den * q.den = (j : Int) * q.den * p.den by constructive_ring]
  exact Nat.le_antisymm ((iff _).2 (Nat.le_refl _)) ((iff _).1 (Nat.le_refl _))

end FractionPair

namespace Fraction

/-- The ceiling of a fraction as a whole number (0 for fractions at or below 0). -/
def ceilNat (x : Fraction) : Nat := Quotient.liftOn x FractionPair.ceilPair fun _ _ h => FractionPair.ceilPair_same h

/-- **Whole numbers unbounded** in our fractions (the Archimedean property): the whole number at or above x is its ceiling, read off the pair by
    whole-number division (no choice, no lowest terms). -/
instance : OrderedFieldFacts.WholeNumbersUnbounded Fraction where
  wholeAbove := ceilNat
  le_wholeAbove x := Fraction.ind (motive := fun x => x ≤ ((ceilNat x : Nat) : Fraction)) (fun p => by
    show p.num * 1 ≤ ((FractionPair.ceilPair p : Nat) : Int) * p.den
    rw [Int.mul_one]; exact (FractionPair.ceilPair_le_iff p _).1 (Nat.le_refl _)) x

/-- The ceiling of a fraction is the least whole number at or above it. -/
instance : OrderedFieldFacts.WholeCeiling Fraction where
  wholeAbove_le x n := Fraction.ind (motive := fun x => x ≤ ((n : Nat) : Fraction) →
      OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove x ≤ n) (fun p h => by
    show FractionPair.ceilPair p ≤ n
    have h' : p.num * 1 ≤ (n : Int) * p.den := h
    rw [Int.mul_one] at h'
    exact (FractionPair.ceilPair_le_iff p n).2 h') x

/-! ## Fractions inside any ordered field

Every ordered field holds a copy of the fractions: the pair (top, bottom) goes to top · bottom⁻¹, and pairs that
name the same fraction land on the same point. The map keeps sums, products, negatives, inverses, powers and order,
so a fact about particular fractions checked here by computation (`decide +kernel`) holds of the same fractions in
any ordered field. On the number line: the fraction points sit where they always sit, whatever the field.
Standard terms: the canonical embedding of ℚ, `Rat.cast` in Mathlib. -/

section Cast
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The point a pair names in α: top times the inverse of the bottom. -/
def castPair (p : FractionPair) : α := (p.num : α) * (p.den : α)⁻¹

theorem den_cast_pos (p : FractionPair) : (0 : α) < (p.den : α) := by
  have := OrderedFieldFacts.intCast_lt_intCast_of_lt (α := α) p.den_pos
  rwa [Ring.intCast_zero] at this

theorem den_cast_ne (p : FractionPair) : (p.den : α) ≠ 0 := OrderedFieldFacts.ne_of_gt (den_cast_pos p)

private theorem mul_inv_self (p : FractionPair) : (p.den : α) * (p.den : α)⁻¹ = 1 :=
  OrderedFieldFacts.mul_inv_cancel _ (den_cast_ne p)

theorem castPair_same {p q : FractionPair} (h : FractionPair.Same p q) : castPair (α := α) p = castPair q := by
  have e : (p.num : α) * (q.den : α) = (q.num : α) * (p.den : α) := by
    rw [← OrderedFieldFacts.intCast_mul, ← OrderedFieldFacts.intCast_mul]; exact congrArg _ h
  unfold castPair
  calc (p.num : α) * (p.den : α)⁻¹ = (p.num : α) * ((q.den : α) * (q.den : α)⁻¹) * (p.den : α)⁻¹ := by
        rw [mul_inv_self q, Semiring.mul_one]
    _ = ((p.num : α) * (q.den : α)) * (q.den : α)⁻¹ * (p.den : α)⁻¹ := by constructive_ring
    _ = ((q.num : α) * (p.den : α)) * (q.den : α)⁻¹ * (p.den : α)⁻¹ := by rw [e]
    _ = (q.num : α) * (q.den : α)⁻¹ * ((p.den : α) * (p.den : α)⁻¹) := by constructive_ring
    _ = (q.num : α) * (q.den : α)⁻¹ := by rw [mul_inv_self p, Semiring.mul_one]

/-- **A fraction as a point of any ordered field** (the canonical embedding; `Rat.cast` in Mathlib). -/
def cast (x : Fraction) : α := Quotient.lift castPair (fun _ _ h => castPair_same h) x

theorem cast_mk (p : FractionPair) : cast (α := α) (mk p) = castPair p := rfl

theorem cast_add (x y : Fraction) : cast (α := α) (x + y) = cast x + cast y := by
  induction x using Fraction.ind; induction y using Fraction.ind; rename_i p q
  show castPair (FractionPair.add p q) = castPair p + castPair q
  unfold castPair FractionPair.add
  simp only []
  rw [OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul,
    OrderedFieldFacts.intCast_mul, OrderedFieldFacts.inv_mul_rev]
  calc ((p.num : α) * (q.den : α) + (q.num : α) * (p.den : α)) * ((q.den : α)⁻¹ * (p.den : α)⁻¹)
      = (p.num : α) * (p.den : α)⁻¹ * ((q.den : α) * (q.den : α)⁻¹)
        + (q.num : α) * (q.den : α)⁻¹ * ((p.den : α) * (p.den : α)⁻¹) := by constructive_ring
    _ = _ := by rw [mul_inv_self p, mul_inv_self q, Semiring.mul_one, Semiring.mul_one]

theorem cast_mul (x y : Fraction) : cast (α := α) (x * y) = cast x * cast y := by
  induction x using Fraction.ind; induction y using Fraction.ind; rename_i p q
  show castPair (FractionPair.mul p q) = castPair p * castPair q
  unfold castPair FractionPair.mul
  simp only []
  rw [OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.inv_mul_rev]
  constructive_ring

theorem cast_neg (x : Fraction) : cast (α := α) (-x) = -cast x := by
  induction x using Fraction.ind; rename_i p
  show castPair (FractionPair.neg p) = -castPair p
  unfold castPair FractionPair.neg
  simp only []
  rw [Ring.intCast_neg, OrderedFieldFacts.neg_mul]

theorem cast_sub (x y : Fraction) : cast (α := α) (x - y) = cast x - cast y := by
  show cast (x + -y) = _
  rw [cast_add, cast_neg, Ring.sub_eq_add_neg]

private theorem neg_zero' : -(0 : α) = 0 := by
  have := Ring.neg_add_cancel (0 : α); rwa [Semiring.add_zero] at this

private theorem inv_neg' (a : α) : (-a)⁻¹ = -a⁻¹ := by
  if h : a = 0 then rw [h, neg_zero', Field.inv_zero, neg_zero']
  else
    have hn : -a ≠ 0 := fun e => h (by rw [← OrderedFieldFacts.neg_neg a, e, neg_zero'])
    exact OrderedFieldFacts.eq_of_mul_eq_one (a := -a) (OrderedFieldFacts.inv_mul_cancel _ hn)
      (by rw [OrderedFieldFacts.neg_mul, OrderedFieldFacts.mul_neg, OrderedFieldFacts.neg_neg,
        OrderedFieldFacts.inv_mul_cancel _ h])

theorem cast_inv (x : Fraction) : cast (α := α) x⁻¹ = (cast x)⁻¹ := by
  induction x using Fraction.ind; rename_i p
  show castPair (FractionPair.inv p) = (castPair p)⁻¹
  unfold FractionPair.inv
  by_cases hp : 0 < p.num
  · simp only [hp, ↓reduceDIte]; unfold castPair; simp only []
    rw [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv, CommSemiring.mul_comm]
  · simp only [hp, ↓reduceDIte]
    by_cases hn : p.num < 0
    · simp only [hn, ↓reduceDIte]; unfold castPair; simp only []
      rw [Ring.intCast_neg, Ring.intCast_neg, inv_neg', OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv,
        OrderedFieldFacts.neg_mul, OrderedFieldFacts.mul_neg, OrderedFieldFacts.neg_neg, CommSemiring.mul_comm]
    · simp only [hn, ↓reduceDIte]; unfold castPair; simp only []
      have h0 : p.num = 0 := Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn)
      rw [h0, Ring.intCast_zero, Semiring.zero_mul, Semiring.zero_mul, Field.inv_zero]

theorem cast_div (x y : Fraction) : cast (α := α) (x / y) = cast x / cast y := by
  show cast (x * y⁻¹) = _
  rw [cast_mul, cast_inv, Field.div_eq_mul_inv]

theorem cast_natCast (n : Nat) : cast (α := α) (n : Fraction) = (n : α) := by
  show castPair (FractionPair.ofInt n) = _
  unfold castPair FractionPair.ofInt
  simp only []
  rw [OrderedFieldFacts.intCast_natCast, Ring.intCast_one, OrderedFieldFacts.inv_one, Semiring.mul_one]

theorem cast_ofNat (n : Nat) : cast (α := α) (OfNat.ofNat n : Fraction) = (OfNat.ofNat n : α) := by
  exact (cast_natCast (α := α) n).trans (Semiring.ofNat_eq_natCast (α := α) n).symm

theorem cast_pow (x : Fraction) : ∀ n : Nat, cast (α := α) (x ^ n) = cast x ^ n
  | 0 => (cast_ofNat (α := α) 1).trans (Semiring.pow_zero (cast x)).symm
  | n + 1 => by
    show cast (x ^ n * x) = _
    rw [cast_mul, cast_pow x n, Semiring.pow_succ]

/-- **The embedding keeps order**: x ≤ y among fractions gives the same in any ordered field. -/
theorem cast_le {x y : Fraction} (h : x ≤ y) : cast (α := α) x ≤ cast y := by
  induction x using Fraction.ind; induction y using Fraction.ind; rename_i p q
  have hi : (p.num : α) * (q.den : α) ≤ (q.num : α) * (p.den : α) := by
    rw [← OrderedFieldFacts.intCast_mul, ← OrderedFieldFacts.intCast_mul]
    exact OrderedFieldFacts.intCast_le_intCast_of_le h
  have hu : (0 : α) ≤ (p.den : α)⁻¹ * (q.den : α)⁻¹ :=
    OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.inv_nonneg_of_nonneg (α := α) (OrderedFieldFacts.le_of_lt (den_cast_pos p)))
      (OrderedFieldFacts.inv_nonneg_of_nonneg (α := α) (OrderedFieldFacts.le_of_lt (den_cast_pos q)))
  have m := OrderedFieldFacts.mul_le_mul_of_nonneg_right (α := α) hi hu
  show castPair p ≤ castPair q
  unfold castPair
  have e1 : (p.num : α) * (q.den : α) * ((p.den : α)⁻¹ * (q.den : α)⁻¹)
      = (p.num : α) * (p.den : α)⁻¹ * ((q.den : α) * (q.den : α)⁻¹) := by constructive_ring
  have e2 : (q.num : α) * (p.den : α) * ((p.den : α)⁻¹ * (q.den : α)⁻¹)
      = (q.num : α) * (q.den : α)⁻¹ * ((p.den : α) * (p.den : α)⁻¹) := by constructive_ring
  rw [e1, e2, mul_inv_self p, mul_inv_self q, Semiring.mul_one, Semiring.mul_one] at m
  exact m

end Cast

/-! ## The linear-arithmetic prover at work on fractions (section 7 of page 9.2.5's prover) -/

example (a b c : Fraction) (h1 : a ≤ b) (h2 : b < c) : a < c := by constructive_linarith
example (x ε : Fraction) (h : 0 < ε) (hx : x ≤ ε / 2) : x < ε := by constructive_linarith
example (a b : Fraction) (h : a / 2 + b / 3 ≤ 1) (ha : 0 ≤ a) : b ≤ 3 := by constructive_linarith
example (a : Fraction) (h : ¬ a < 1 / 3) : 1 ≤ 3 * a := by constructive_linarith
example (x y c : Fraction) (h : c * x ≤ c * y) : 0 ≤ c * (y - x) := by constructive_linarith

end Fraction

end Moves
