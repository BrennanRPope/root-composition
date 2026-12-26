/-
  FermatQuotientWitt: the Fermat quotient on dial p, and the first Witt vector step (tree 7.4.7)
  ===============================================================================================

  Core Lean 4 only (no mathlib, no `sorry`); whole numbers (`Nat`) and integers (`Int`), no fractions or real
  numbers. Page: topics/7__pure-math/7_4_7__fermat-quotient-witt/README.md. One rung above page 7.4.5.

  1. **The Fermat quotient, with no hypothesis left.** For a prime p not dividing a, the repo's own little Fermat
     theorem (necklaces, page 9.2.5.3.6) gives a whole number q(a) with a^(p−1) = 1 + p·q(a)
     (`fermat_quotient_spec`), and q(ab) = q(a) ∘ₚ q(b) for every such a, b (`fermat_quotient_composes_on_dial_of_prime`).
     This discharges the hypothesis page 7.4.5 left open.
  2. **One rung up the tower.** The numbers with p | q(a) (the Wieferich bases of p) are closed under multiplying
     (`wieferich_bases_closed_under_product`), because the multiples of p on dial p are dial p² (page 7.4.6); and
     their second quotient, a^(p−1) = 1 + p²·r(a), composes on dial p² (`second_quotient_composes_on_dial_squared`).
  3. **Witt vectors of length two: the one-units multiply on dial p.** A Witt vector (x₀, x₁) has ghost components
     x₀ and x₀ᵖ + p·x₁, and its product is the one that multiplies ghosts (`ghost_one_of_product_eq_product_of_ghosts`,
     unique: `witt_vector_eq_of_ghosts_eq`). With first coordinate 1, the second ghost component is the slope 1 + p·x
     of x on dial p (`ghost_one_of_one_unit_eq_slope`), and the product is dial p on the second coordinate exactly
     (`one_unit_product_eq_composition_on_dial`). The Fermat quotient is the second coordinate of the one-unit
     whose ghost is a^(p−1) (`fermat_quotient_one_unit_product`), and of a itself up to the factor −a
     (`ghost_one_of_number_with_minus_number_times_fermat_quotient`).
  4. **Where the dial stops and the prime starts.** The multiplication above works on any dial k; the Witt addition's
     carry ((x₀ + y₀)ᵖ − x₀ᵖ − y₀ᵖ)/p is a whole number only because p is prime (`witt_carry_divisible_by_prime`,
     from little Fermat); at k = 4 it is not (`witt_carry_not_divisible_at_four`).

  Moves used: the slopes-multiply fact `CircleOp.slope_of_circK_equal_product_of_slopes` (through page 7.4.5), `view_as_scaled_one_number` (through page 7.4.6).
  Little Fermat: `Moves.ProofGolf.Necklaces.fermat_by_necklaces` (Nat) and `Moves.ProofGolf.Fermat.prime_power_congruence`
  (Int, the proof index's P0646). Euclid: `CircleOp.Cube.euclid`. No new moves or fields.

  Known mathematics throughout (Eisenstein 1850 for the Fermat quotient; Witt 1936 for Witt vectors; the Fermat
  quotient as a Witt coordinate is standard). New here is only the reading on the dial.
-/
import FusedAlgebra.Topics.Lean_7_4_6__CongruenceMonoids
import FusedAlgebra.Foundations.Lean_9_2_5_3_6__Necklaces
import FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FermatQuotientWitt

open CircleOp CircleOp.Cube WholeNumberDial

/-! ## 1. The Fermat quotient, with no hypothesis left -/

/-- **The Fermat quotient** q(a) = (a^(p−1) − 1)/p.
    Plain words: how many steps of p it takes to climb from 1 to a^(p−1); the element whose slope on dial p is a^(p−1).
    Formal: the whole number q with a^(p−1) = 1 + p·q when p is prime and does not divide a (else a floor).
    Standard terms: Fermat quotient q_p(a) (number theory). -/
def fermatQuotient (p a : Nat) : Nat := (a ^ (p - 1) - 1) / p

/-- **Little Fermat lands a^(p−1) on a slope of dial p**: for a prime p not dividing a, a^(p−1) = 1 + p·q(a). -/
theorem fermat_quotient_spec {p a : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) :
    a ^ (p - 1) = 1 + p * fermatQuotient p a := by
  have hp2 : 2 ≤ p := hp.1
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => ha (h ▸ Nat.dvd_zero p))
  have hpow : 1 ≤ a ^ (p - 1) := Nat.pow_pos ha0
  have hsplit : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    have hp' : p = (p - 1) + 1 := by constructive_linarith
    conv => lhs; rw [hp']
    rw [Nat.mul_sub_one, Nat.pow_succ, Nat.mul_comm]
  have hdvd : p ∣ a ^ (p - 1) - 1 :=
    euclid hp ha (hsplit ▸ Moves.ProofGolf.Necklaces.fermat_by_necklaces hp a)
  obtain ⟨q, hq⟩ := hdvd
  unfold fermatQuotient
  rw [hq, Nat.mul_div_cancel_left _ (by constructive_linarith)]
  constructive_linarith

/-- A prime that divides neither a nor b does not divide a·b (Euclid). -/
theorem not_dvd_mul_of_prime {p a b : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b :=
  fun h => hb (euclid hp ha h)

/-- **The Fermat quotient composes on dial p, for every prime p and every a, b it doesn't divide**:
    q(ab) = q(a) ∘ₚ q(b). Page 7.4.5's statement with its hypothesis discharged by little Fermat. -/
theorem fermat_quotient_composes_on_dial_of_prime {p a b : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    fermatQuotient p (a * b) = circK p (fermatQuotient p a) (fermatQuotient p b) :=
  fermat_quotient_composes_on_dial (by have := hp.1; constructive_linarith) (fermat_quotient_spec hp ha)
    (fermat_quotient_spec hp hb) (fermat_quotient_spec hp (not_dvd_mul_of_prime hp ha hb))

/-! ## 2. One rung up the tower: Wieferich bases and dial p² -/

/-- **The Wieferich bases are closed under multiplying**: if p divides q(a) and q(b), it divides q(ab). The multiples
    of p on dial p compose on dial p² (page 7.4.6), so they stay multiples of p. -/
theorem wieferich_bases_closed_under_product {p a b : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (hqa : p ∣ fermatQuotient p a) (hqb : p ∣ fermatQuotient p b) : p ∣ fermatQuotient p (a * b) := by
  obtain ⟨x, hx⟩ := hqa
  obtain ⟨y, hy⟩ := hqb
  rw [fermat_quotient_composes_on_dial_of_prime hp ha hb, hx, hy,
    CongruenceMonoids.multiples_of_dial_compose_on_dial_squared]
  exact Nat.dvd_mul_right p _

/-- **The second quotient composes on dial p²**: on Wieferich bases, a^(p−1) = 1 + p²·r(a), and
    r(ab) = r(a) ∘ₚ² r(b). The same power-quotient rule as the Fermat quotient, one dial up. -/
theorem second_quotient_composes_on_dial_squared {p a b ra rb rab : Nat} (hp : 0 < p)
    (ha : a ^ (p - 1) = 1 + p * p * ra) (hb : b ^ (p - 1) = 1 + p * p * rb)
    (hab : (a * b) ^ (p - 1) = 1 + p * p * rab) : rab = circK (p * p) ra rb :=
  power_quotient_composes_on_dial (Nat.mul_pos hp hp) ha hb hab

/-! ## 3. Witt vectors of length two: the one-units multiply on dial p -/

/-- **A Witt vector of length two**: two whole-number coordinates (x₀, x₁).
    Plain words: a number written as a first digit and a carry-aware second digit, for a fixed prime p.
    Formal: a point of W₂ (p-typical Witt vectors of length two) with coordinates in ℕ. Standard terms: Witt vector
    (Witt 1936; commutative algebra, arithmetic geometry). -/
structure WittVectorLengthTwo where
  x0 : Nat
  x1 : Nat

/-- **The second ghost component** x₀ᵖ + p·x₁ (the first is x₀ itself).
    Plain words: the ordinary number the two digits stand for at the second level.
    Formal: w₁ = x₀ᵖ + p·x₁, the ghost map's second coordinate. Standard terms: ghost component (Witt vectors). -/
def ghostOne (p : Nat) (w : WittVectorLengthTwo) : Nat := w.x0 ^ p + p * w.x1

/-- **The Witt product of length two**: (x₀, x₁)·(y₀, y₁) = (x₀y₀, x₀ᵖy₁ + y₀ᵖx₁ + p·x₁y₁).
    Plain words: multiply first digits; the second digit collects the two cross terms and the corner p·x₁y₁.
    Formal: the multiplication of W₂, the one making both ghost components multiplicative.
    Standard terms: Witt vector multiplication (Witt polynomials). -/
def wittProduct (p : Nat) (v w : WittVectorLengthTwo) : WittVectorLengthTwo :=
  ⟨v.x0 * w.x0, v.x0 ^ p * w.x1 + w.x0 ^ p * v.x1 + p * v.x1 * w.x1⟩

/-- **The Witt product multiplies the second ghost component**: w₁(v·w) = w₁(v)·w₁(w). (The first ghost component
    x₀ multiplies by definition.) -/
theorem ghost_one_of_product_eq_product_of_ghosts (p : Nat) (v w : WittVectorLengthTwo) :
    ghostOne p (wittProduct p v w) = ghostOne p v * ghostOne p w := by
  unfold ghostOne wittProduct; rw [Nat.mul_pow]; constructive_arith

/-- **A Witt vector is fixed by its ghost components** (p ≥ 1), so the product above is the only one that multiplies
    ghosts. -/
theorem witt_vector_eq_of_ghosts_eq {p : Nat} (hp : 0 < p) {v w : WittVectorLengthTwo} (h0 : v.x0 = w.x0)
    (h1 : ghostOne p v = ghostOne p w) : v = w := by
  unfold ghostOne at h1
  rw [h0] at h1
  have : v.x1 = w.x1 := Nat.eq_of_mul_eq_mul_left hp (by constructive_linarith)
  cases v; cases w; simp_all

/-- **On a one-unit the second ghost component is the slope on dial p**: w₁(1, x) = 1 + p·x. -/
theorem ghost_one_of_one_unit_eq_slope (p x : Nat) : ghostOne p ⟨1, x⟩ = 1 + p * x := by
  unfold ghostOne; rw [Nat.one_pow]

/-- **The one-units multiply on dial p, exactly**: (1, x)·(1, y) = (1, x ∘ₚ y). The corner term p·x₁y₁ of the Witt
    product is the corner of the operation. -/
theorem one_unit_product_eq_composition_on_dial (p x y : Nat) :
    wittProduct p ⟨1, x⟩ ⟨1, y⟩ = ⟨1, circK p x y⟩ := by
  unfold wittProduct; rw [Nat.one_pow, circK_def]; simp; constructive_ring

/-- **The Teichmüller digits multiply alone**: (a, 0)·(b, 0) = (ab, 0). -/
theorem teichmuller_product (p a b : Nat) : wittProduct p ⟨a, 0⟩ ⟨b, 0⟩ = ⟨a * b, 0⟩ := by
  unfold wittProduct; simp

/-- **The Fermat quotient is a one-unit's second coordinate, and it multiplies there**: for a prime p and a, b it
    doesn't divide, (1, q(a))·(1, q(b)) = (1, q(ab)), and the ghost component w₁ of (1, q(a)) is a^(p−1). -/
theorem fermat_quotient_one_unit_product {p a b : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    wittProduct p ⟨1, fermatQuotient p a⟩ ⟨1, fermatQuotient p b⟩ = ⟨1, fermatQuotient p (a * b)⟩ ∧
      ghostOne p ⟨1, fermatQuotient p a⟩ = a ^ (p - 1) := by
  refine ⟨?_, ?_⟩
  · rw [one_unit_product_eq_composition_on_dial, fermat_quotient_composes_on_dial_of_prime hp ha hb]
  · rw [ghost_one_of_one_unit_eq_slope, fermat_quotient_spec hp ha]

/-- **The number a as a Witt vector has second coordinate −a·q(a)** (on the integers): with a^(p−1) = 1 + p·q,
    the ghost components of (a, −a·q) are (a, a): aᵖ + p·(−a·q) = a. -/
theorem ghost_one_of_number_with_minus_number_times_fermat_quotient {p a q : Nat} (hp : 0 < p)
    (hq : a ^ (p - 1) = 1 + p * q) : (a : Int) ^ p + (p : Int) * (-((a : Int) * q)) = a := by
  have hcast : (a : Int) ^ (p - 1) = 1 + (p : Int) * q := by exact_mod_cast hq
  have hpow : (a : Int) ^ p = (a : Int) * (a : Int) ^ (p - 1) := by
    rw [← Int.pow_succ', Nat.sub_add_cancel hp]
  rw [hpow, hcast]; constructive_ring

/-! ## 4. Where the dial stops and the prime starts: the Witt carry -/

/-- **The Witt carry is a whole number because p is prime**: p divides (x₀ + y₀)ᵖ − x₀ᵖ − y₀ᵖ. From little Fermat
    three times: each power is its base mod p. (The carry is the second coordinate the Witt sum subtracts.) This is
    the freshman's dream in two variables; the repo's one-variable form (1 + x)ᵖ ≡ 1 + xᵖ is `CircleOp.Cube.frobenius`
    (page 7.3.1, rewritten with the turn in proof golf 9.2.5.3.1), and this form is read off little Fermat (`prime_power_congruence`), not proved a second way. -/
theorem witt_carry_divisible_by_prime {p : Nat} (hp : IsPrime p) (x y : Nat) :
    (p : Int) ∣ ((x : Int) + y) ^ p - (x : Int) ^ p - (y : Int) ^ p := by
  have hxy := Moves.ProofGolf.Fermat.prime_power_congruence hp (x + y)
  have hx := Moves.ProofGolf.Fermat.prime_power_congruence hp x
  have hy := Moves.ProofGolf.Fermat.prime_power_congruence hp y
  unfold MEq at hxy hx hy
  rw [Int.natCast_add] at hxy
  have := Int.dvd_sub (Int.dvd_sub hxy hx) hy
  have e : ((x : Int) + y) ^ p - (x : Int) ^ p - (y : Int) ^ p =
      ((x : Int) + y) ^ p - ((x : Int) + y) - ((x : Int) ^ p - x) - ((y : Int) ^ p - y) := by constructive_ring
  rw [e]; exact this

/-- **On a dial that is not prime the carry breaks**: at k = 4, (1 + 1)⁴ − 1 − 1 = 14 is not a multiple of 4. The
    multiplication of one-units works on every dial; the Witt addition needs p prime. -/
theorem witt_carry_not_divisible_at_four : ¬ (4 : Int) ∣ (1 + 1) ^ 4 - 1 ^ 4 - 1 ^ 4 := by decide

end FermatQuotientWitt
