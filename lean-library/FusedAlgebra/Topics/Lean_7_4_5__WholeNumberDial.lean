/-
  WholeNumberDial: what the dial does on whole numbers (tree 7.4.5)
  ==================================================================

  Core Lean 4 only (no mathlib, no `sorry`), whole numbers (`Nat`) only: no fractions, no real numbers.
  Page: topics/7__pure-math/7_4_5__whole-number-dial/README.md.

  Over fractions every nonzero dial is dial 1 in other units (C03), because k can be divided by. Over whole numbers
  it can't, and the dial carries content. This file proves the page's whole-number facts, every dial in one
  statement wherever the shape allows:

  1. **To first order the operation is addition.** a ∘ₖ b and a + b leave the same remainder mod k
     (`composition_mod_dial_eq_sum_mod_dial`); in slopes, the product of two slopes and the slope of the plain sum
     agree mod k² (`slope_of_composition_mod_dial_squared_eq_slope_of_sum`).
  2. **Unique splitting holds on dials 0, 1 and 2 and fails on every dial from 3 up.** Lean proves "every
     unsplittable value (an atom) is prime" exactly for k ≤ 2 (`every_irreducible_is_prime_on_dial_iff_le_two`).
     The shape that decides it: on dials 1 and 2 every divisor of a slope is again a slope
     (`slopes_closed_under_divisors_iff`, k ≤ 2), and on dial k ≥ 3 the divisor k − 1 of the slope (k − 1)² is not.
     The witness on dial k = n + 3 is one identity for every n, (n + 1) ∘ₖ (4n + 8) = (2n + 3) ∘ₖ (2n + 3)
     (`two_splittings_on_dial`); at k = 4 it is 2 ∘₄ 12 = 5 ∘₄ 5 = 110, Hilbert's 441 = 9·49 = 21·21 in slopes.
     Dial 0 (plain adding) is the one place the slope can't see the element (every slope is 1), so it has its own
     two-line proof; it is the change of shape named on page 0.7.
  3. **The Fermat quotient lands on dial p exactly**: if a^(p−1) = 1 + p·q(a), then q(ab) = q(a) ∘ₚ q(b)
     (`fermat_quotient_composes_on_dial`), so q(ab) ≡ q(a) + q(b) mod p (Eisenstein 1850).
  4. **Dial 2 squares slopes**: a ∘₂ a = 2(a² + a), the slope form of (1 + 2a)² = 1 + 4(a² + a)
     (`self_composition_on_dial_two`).

  Moves used: the slopes-multiply fact for numbers, `CircleOp.slope_of_circK_equal_product_of_slopes` (the move's numbers form, merged into it Dec 17, 2026)
  (page 9.2.5). Euclid's lemma is `CircleOp.Cube.euclid` (page 7.3.1). No new moves or fields.

  Known mathematics throughout: arithmetical congruence monoids (Hilbert's monoid 1 mod 4; Banister, Chaika,
  Chapman and Meyerson 2007; Baginski and Chapman 2014), the Fermat quotient's logarithm rule (Eisenstein 1850).
  New here is only the reading through the dial and the one-identity witness for every dial from 3 up, which we did
  not find written in the sources on the page.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Topics.Topology.Lean_7_3_1__KummerWilson
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace WholeNumberDial

open CircleOp

/-! ## Words: dividing, unsplittable and prime on dial k

  These are the standard words of factorisation in a commutative monoid (here (ℕ, ∘ₖ), identity 0), written on
  the dial. -/

/-- **b divides v on dial k**: some c composes with b to give v, b ∘ₖ c = v.
    Plain words: v can be reached from b by composing one more whole number on dial k.
    Formal: divisibility in the monoid (ℕ, ∘ₖ). Standard terms: divides (monoid theory); on slopes, 1 + k·b divides
    1 + k·v with a quotient that is itself 1 mod k. -/
def DividesOnDial (k b v : Nat) : Prop := ∃ c, circK k b c = v

/-- **v is unsplittable on dial k** (an atom): v is not the identity 0, and every splitting v = b ∘ₖ c has a part
    equal to 0.
    Plain words: v can't be built by composing two smaller nonzero whole numbers on dial k.
    Formal: v is an irreducible element (atom) of (ℕ, ∘ₖ); the only unit is 0. Standard terms: irreducible, atom
    (factorisation theory). -/
def IsIrreducibleOnDial (k v : Nat) : Prop := v ≠ 0 ∧ ∀ b c, circK k b c = v → b = 0 ∨ c = 0

/-- **v is prime on dial k**: v is not 0, and whenever v divides a composition on dial k it divides one of the
    two parts.
    Formal: a prime element of (ℕ, ∘ₖ). In a cancellative atomic monoid with no units but the identity, every atom
    being prime is the same as unique factorisation (standard; not formalised here). -/
def IsPrimeOnDial (k v : Nat) : Prop :=
  v ≠ 0 ∧ ∀ x y, DividesOnDial k v (circK k x y) → DividesOnDial k v x ∨ DividesOnDial k v y

/-! ## 1. To first order the operation is addition -/

/-- **On dial k the operation is addition mod k**: the corner k·a·b is a multiple of k.
    Plain words: composing on dial k and plain adding leave the same remainder when you divide by k.
    Formal: a ↦ a mod k is a monoid map (ℕ, ∘ₖ) → (ℤ/k, +). -/
theorem composition_mod_dial_eq_sum_mod_dial (k a b : Nat) : circK k a b % k = (a + b) % k := by
  rw [circK_eq_add_add_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- **One level down, in slopes**: the product of the slopes of a and b and the slope of a + b agree mod k².
    Plain words: the corner term only shows up when you look at remainders mod k·k.
    Formal: (1 + k·a)(1 + k·b) ≡ 1 + k·(a + b) (mod k²), the first step of the unit filtration 1 + kℤ ⊃ 1 + k²ℤ. -/
theorem slope_of_composition_mod_dial_squared_eq_slope_of_sum (k a b : Nat) :
    ((1 + k * a) * (1 + k * b)) % (k * k) = (1 + k * (a + b)) % (k * k) := by
  have h : (1 + k * a) * (1 + k * b) = 1 + k * (a + b) + k * k * (a * b) := by
    rw [← CircleOp.slope_of_circK_equal_product_of_slopes, circK_eq_add_add_mul]; constructive_ring
  rw [h, Nat.add_mul_mod_self_left]

/-! ## 2. Unique splitting: dials 0, 1, 2 against every dial from 3 up -/

/-- The dial cancels on whole numbers (k ≥ 1): equal slopes give equal elements. This is where whole numbers part
    ways with fractions: the lift a ↦ 1 + k·a is one-to-one onto the slopes 1 + kℕ, and not onto every number. -/
theorem eq_of_slope_eq {k a b : Nat} (hk : 0 < k) (h : 1 + k * a = 1 + k * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left hk (by constructive_linarith)

/-- **The smallest splittable value on dial k is k + 2** (= 1 ∘ₖ 1): composing two nonzero whole numbers gives at
    least k + 2. -/
theorem composition_of_nonzero_ge (k b c : Nat) (hb : b ≠ 0) (hc : c ≠ 0) : k + 2 ≤ circK k b c := by
  have h1 : k * 1 * 1 ≤ k * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hb)) (Nat.pos_of_ne_zero hc)
  rw [circK_eq_add_add_mul]; constructive_linarith_cases

/-- **Every value from 1 to k + 1 is unsplittable on dial k.** -/
theorem irreducible_of_lt {k v : Nat} (hv : v ≠ 0) (hlt : v < k + 2) : IsIrreducibleOnDial k v := by
  refine ⟨hv, fun b c h => ?_⟩
  by_cases hb : b = 0
  · exact Or.inl hb
  · by_cases hc : c = 0
    · exact Or.inr hc
    · have := composition_of_nonzero_ge k b c hb hc; constructive_linarith

/-- **Two splittings of one value, every dial from 3 up** (k = n + 3): (n + 1) ∘ₖ (4n + 8) = (2n + 3) ∘ₖ (2n + 3).
    In slopes: (k − 1)²·(2k − 1)² = ((k − 1)(2k − 1))². At k = 4: 2 ∘₄ 12 = 5 ∘₄ 5 = 110, Hilbert's
    441 = 9·49 = 21·21. -/
theorem two_splittings_on_dial (n : Nat) :
    circK (n + 3) (n + 1) (4 * n + 8) = circK (n + 3) (2 * n + 3) (2 * n + 3) := by
  rw [circK_eq_add_add_mul, circK_eq_add_add_mul]; constructive_ring

/-- n + 1 does not divide 2n + 3 on dial n + 3: in slopes, (k − 1)² does not divide (k − 1)(2k − 1). -/
theorem not_divides_on_dial_witness (n : Nat) : ¬ DividesOnDial (n + 3) (n + 1) (2 * n + 3) := by
  rintro ⟨c, h⟩
  rw [circK_eq_add_add_mul] at h
  by_cases hc : c = 0
  · subst hc; constructive_linarith
  · have h1 : (n + 3) * (n + 1) * 1 ≤ (n + 3) * (n + 1) * c := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
    have h2 : n + 3 ≤ (n + 3) * (n + 1) := Nat.le_mul_of_pos_right _ (by constructive_linarith)
    constructive_linarith

/-- **On every dial from 3 up, an unsplittable value that is not prime** (k = n + 3): n + 1 = k − 2 is
    unsplittable (it is below k + 2), it divides (2n + 3) ∘ₖ (2n + 3) (with 4n + 8), and it divides neither part.
    So splitting into unsplittable pieces is not unique on any dial k ≥ 3. One identity covers every such dial. -/
theorem irreducible_not_prime_on_dial (n : Nat) :
    IsIrreducibleOnDial (n + 3) (n + 1) ∧ ¬ IsPrimeOnDial (n + 3) (n + 1) := by
  refine ⟨irreducible_of_lt (by constructive_linarith) (by constructive_linarith), fun ⟨_, hp⟩ => ?_⟩
  rcases hp (2 * n + 3) (2 * n + 3) ⟨4 * n + 8, two_splittings_on_dial n⟩ with h | h <;>
    exact not_divides_on_dial_witness n h

/-- **The slopes are closed under divisors**: every divisor of a slope 1 + k·m is again a slope 1 + k·j.
    Plain words: on dial k, if a number divides a slope, it is itself a slope.
    Formal: 1 + kℕ is a divisor-closed submonoid of (ℕ, ×). Standard terms: divisor-closed (saturated) submonoid. -/
def SlopesClosedUnderDivisors (k : Nat) : Prop := ∀ d m, d ∣ 1 + k * m → ∃ j, d = 1 + k * j

/-- **The slopes are closed under divisors exactly on dials 0, 1 and 2.** On dial k ≥ 3, k − 1 divides the slope
    (k − 1)² = 1 + k·(k − 2) but leaves remainder k − 1 itself, not 1. -/
theorem slopes_closed_under_divisors_iff (k : Nat) : SlopesClosedUnderDivisors k ↔ k ≤ 2 := by
  constructor
  · intro h
    match k, h with
    | 0, _ => constructive_linarith
    | 1, _ => constructive_linarith
    | 2, _ => constructive_linarith
    | n + 3, h =>
      obtain ⟨j, hj⟩ := h (n + 2) (n + 1) ⟨n + 2, by constructive_ring⟩
      cases j with
      | zero => constructive_linarith
      | succ j =>
        have : (n + 3) * 1 ≤ (n + 3) * (j + 1) := Nat.mul_le_mul_left _ (by constructive_linarith)
        constructive_linarith
  · intro hk d m ⟨e, he⟩
    match k, hk with
    | 0, _ =>
      refine ⟨0, ?_⟩
      have : d * e = 1 := by constructive_linarith
      exact Nat.eq_one_of_mul_eq_one_right this
    | 1, _ =>
      cases d with
      | zero => constructive_linarith
      | succ d => exact ⟨d, by constructive_linarith⟩
    | 2, _ =>
      refine ⟨d / 2, ?_⟩
      have hodd : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · obtain ⟨t, rfl⟩ : ∃ t, d = 2 * t := ⟨d / 2, by constructive_linarith⟩
          rw [Nat.mul_assoc, Nat.add_comm] at he; exact absurd he (WholeNumberFacts.two_mul_add_one_ne_two_mul _ _)
        · exact h1
      constructive_linarith

/-- Turning a slope divisor into a divisor on the dial: on a dial k ≥ 1 whose slopes are closed under divisors, if
    the slope of v divides the slope of x, then v divides x on dial k. -/
theorem divides_on_dial_of_slope_dvd {k v x : Nat} (hk : 0 < k) (hc : SlopesClosedUnderDivisors k)
    (h : 1 + k * v ∣ 1 + k * x) : DividesOnDial k v x := by
  obtain ⟨e, he⟩ := h
  obtain ⟨c, rfl⟩ := hc e x ⟨1 + k * v, by rw [he, Nat.mul_comm]⟩
  exact ⟨c, eq_of_slope_eq hk (by
    rw [CircleOp.slope_of_circK_equal_product_of_slopes]; exact he.symm)⟩

/-- **Where slopes are closed under divisors, every unsplittable value is prime** (k ≥ 1). Read on slopes: the
    slope of an unsplittable v is a prime number (a divisor of it is a slope, so it splits v), and a prime number
    dividing a product of slopes divides one of them (Euclid), which comes back down to the dial.
    One argument for every such dial: the slopes multiply (move), and the dial cancels. -/
theorem irreducible_is_prime_of_slopes_closed {k v : Nat} (hk : 0 < k) (hc : SlopesClosedUnderDivisors k)
    (hv : IsIrreducibleOnDial k v) : IsPrimeOnDial k v := by
  have slope_prime : Cube.IsPrime (1 + k * v) := by
    refine ⟨?_, fun d hd => ?_⟩
    · have : 1 ≤ k * v := Nat.mul_pos hk (Nat.pos_of_ne_zero hv.1)
      constructive_linarith
    · obtain ⟨e, he⟩ := hd
      obtain ⟨j, rfl⟩ := hc d v ⟨e, he⟩
      obtain ⟨i, rfl⟩ := hc e v ⟨1 + k * j, by rw [he, Nat.mul_comm]⟩
      have hvji : v = circK k j i := eq_of_slope_eq hk (by
        rw [CircleOp.slope_of_circK_equal_product_of_slopes]; exact he)
      rcases hv.2 j i hvji.symm with h | h
      · left; subst h; simp
      · right; subst h; rw [he]; simp
  refine ⟨hv.1, fun x y ⟨c, hxy⟩ => ?_⟩
  have hprod : 1 + k * v ∣ (1 + k * x) * (1 + k * y) := ⟨1 + k * c, by
    rw [← CircleOp.slope_of_circK_equal_product_of_slopes,
      ← CircleOp.slope_of_circK_equal_product_of_slopes, hxy]⟩
  by_cases hx : 1 + k * v ∣ 1 + k * x
  · exact Or.inl (divides_on_dial_of_slope_dvd hk hc hx)
  · exact Or.inr (divides_on_dial_of_slope_dvd hk hc (Cube.euclid slope_prime hx hprod))

/-- Dial 0, plain adding, where every slope is 1 and the lift can't see the element: the one unsplittable value
    is 1, and 1 is prime (it divides every nonzero value). -/
theorem irreducible_is_prime_on_dial_zero {v : Nat} (hv : IsIrreducibleOnDial 0 v) : IsPrimeOnDial 0 v := by
  have hv1 : v = 1 := by
    rcases Nat.lt_or_ge v 2 with h | h
    · have := hv.1; constructive_linarith_cases
    · rcases hv.2 1 (v - 1) (by rw [circK_eq_add_add_mul]; constructive_linarith_cases) with h' | h' <;> constructive_linarith
  subst hv1
  refine ⟨by constructive_linarith, fun x y ⟨c, h⟩ => ?_⟩
  rw [circK_eq_add_add_mul, circK_eq_add_add_mul] at h
  by_cases hx : x = 0
  · subst hx
    have hy : 1 ≤ y := by constructive_linarith_cases
    exact Or.inr ⟨y - 1, by rw [circK_eq_add_add_mul, Nat.add_sub_cancel' hy]; constructive_ring⟩
  · exact Or.inl ⟨x - 1, by rw [circK_eq_add_add_mul]; constructive_linarith_cases⟩

/-- **Unique splitting on the dial, decided for every k at once**: every unsplittable value is prime on dial k
    exactly when k ≤ 2. Dials 0, 1, 2 split uniquely (0: plain adding; 1: the fundamental theorem of arithmetic on
    slopes; 2: odd numbers); every dial from 3 up has the unsplittable non-prime k − 2.
    The shape that decides it is `slopes_closed_under_divisors_iff`. -/
theorem every_irreducible_is_prime_on_dial_iff_le_two (k : Nat) :
    (∀ v, IsIrreducibleOnDial k v → IsPrimeOnDial k v) ↔ k ≤ 2 := by
  constructor
  · intro h
    match k, h with
    | 0, _ => constructive_linarith
    | 1, _ => constructive_linarith
    | 2, _ => constructive_linarith
    | n + 3, h =>
      have := irreducible_not_prime_on_dial n
      exact absurd (h _ this.1) this.2
  · intro hk v hv
    cases k with
    | zero => exact irreducible_is_prime_on_dial_zero hv
    | succ k =>
      exact irreducible_is_prime_of_slopes_closed (by constructive_linarith) ((slopes_closed_under_divisors_iff _).2 hk) hv

/-- **Hilbert's example on dial 4**: 2 ∘₄ 12 = 5 ∘₄ 5 = 110, and 2, 5 and 12 are all unsplittable, so 110 has two
    different splittings into unsplittable pieces. In slopes: 441 = 9·49 = 21·21. -/
theorem hilbert_example_on_dial_four :
    circK 4 2 12 = 110 ∧ circK 4 5 5 = 110 ∧ IsIrreducibleOnDial 4 2 ∧ IsIrreducibleOnDial 4 5 ∧
      IsIrreducibleOnDial 4 12 := by
  refine ⟨by decide, by decide, irreducible_of_lt (by constructive_linarith) (by constructive_linarith), irreducible_of_lt (by constructive_linarith) (by constructive_linarith),
    by constructive_linarith, fun b c h => ?_⟩
  have hb : b ≤ 12 := by rw [circK_eq_add_add_mul] at h; constructive_linarith
  have hc : c ≤ 12 := by rw [circK_eq_add_add_mul] at h; constructive_linarith
  have key : ∀ b < 13, ∀ c < 13, circK 4 b c = 12 → b = 0 ∨ c = 0 := by decide
  exact key b (by constructive_linarith) c (by constructive_linarith) h

/-! ## 3. The Fermat quotient lands on dial p -/

/-- **A power quotient composes on the dial**: if aⁿ = 1 + k·qa, bⁿ = 1 + k·qb and (ab)ⁿ = 1 + k·qab, with k ≥ 1,
    then qab = qa ∘ₖ qb exactly.
    Plain words: when a power of a lands on a slope of dial k, the element under it composes on dial k as the
    numbers multiply.
    Formal: on the numbers whose n-th power is 1 mod k, a ↦ (aⁿ − 1)/k is a monoid map from (×) to (ℕ, ∘ₖ).
    Standard terms: the Fermat quotient (n = p − 1, k = p) and its higher versions (k = p², …). -/
theorem power_quotient_composes_on_dial {k n a b qa qb qab : Nat} (hk : 0 < k)
    (ha : a ^ n = 1 + k * qa) (hb : b ^ n = 1 + k * qb) (hab : (a * b) ^ n = 1 + k * qab) :
    qab = circK k qa qb :=
  eq_of_slope_eq hk (by
    rw [CircleOp.slope_of_circK_equal_product_of_slopes, ← ha, ← hb, ← hab, Nat.mul_pow])

/-- **The Fermat quotient composes on dial p**: write a^(p−1) = 1 + p·q(a) (Fermat's little theorem says such a
    whole number q(a) exists when p is prime and does not divide a; that step is discharged on page 7.4.7,
    `FermatQuotientWitt.fermat_quotient_composes_on_dial_of_prime`). Then q(ab) = q(a) ∘ₚ q(b) exactly.
    Plain words: the Fermat quotient turns multiplying into composing on dial p, with nothing left over.
    Formal: q is a monoid map from the numbers prime to p, under ×, to (ℕ, ∘ₚ). -/
theorem fermat_quotient_composes_on_dial {p a b qa qb qab : Nat} (hp : 0 < p)
    (ha : a ^ (p - 1) = 1 + p * qa) (hb : b ^ (p - 1) = 1 + p * qb) (hab : (a * b) ^ (p - 1) = 1 + p * qab) :
    qab = circK p qa qb :=
  power_quotient_composes_on_dial hp ha hb hab

/-- **Eisenstein's logarithm rule** (1850): q(ab) ≡ q(a) + q(b) mod p, because dial p is addition mod p. -/
theorem fermat_quotient_mod_eq_sum_mod {p a b qa qb qab : Nat} (hp : 0 < p)
    (ha : a ^ (p - 1) = 1 + p * qa) (hb : b ^ (p - 1) = 1 + p * qb) (hab : (a * b) ^ (p - 1) = 1 + p * qab) :
    qab % p = (qa + qb) % p := by
  rw [fermat_quotient_composes_on_dial hp ha hb hab, composition_mod_dial_eq_sum_mod_dial]

/-! ## 4. Dial 2 squares slopes -/

/-- **Composing a value with itself on dial 2**: a ∘₂ a = 2(a² + a), the slope form of (1 + 2a)² = 1 + 4(a² + a).
    Taking a square root of a slope is solving a² + a = c for the intercept (the smallest case of the
    Kummer–Artin–Schreier family, review item 4; future work). -/
theorem self_composition_on_dial_two (a : Nat) : circK 2 a a = 2 * (a * a + a) := by
  rw [circK_eq_add_add_mul]; constructive_ring

theorem slope_square_on_dial_two (a : Nat) : (1 + 2 * a) * (1 + 2 * a) = 1 + 4 * (a * a + a) := by
  rw [← CircleOp.slope_of_circK_equal_product_of_slopes, self_composition_on_dial_two]; constructive_ring

end WholeNumberDial
