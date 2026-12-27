/-
  FreyPieces: the elementary pieces of the Wiles route to Fermat's Last Theorem
  ============================================================================

  Core Lean 4 (4.37.0-rc1), no mathlib, no `sorry`, no new axioms. Built on the shared
  library (FusedAlgebra.Lean_0_1__Base for the circle operation (called mult-add before 1.0), CubeProofs for `IsPrime`, Elliptic for the node).

  FLT n says: no x, y ≠ 0 in Nat with x^n + y^n = z^n.

  What is proved here (the deep steps of the route, modularity of semistable curves and
  Ribet's level lowering, are NOT proved here; these are the elementary pieces around them):

  1. Exponent reduction. FLT for d gives FLT for every multiple of d; every n ≥ 3 has 4 or an
     odd prime as a divisor; so FLT 4 plus FLT for odd primes gives all n ≥ 3, and FLT 4,
     FLT 3 plus FLT for primes p ≥ 5 (the Frey range) gives all n ≥ 3.
  2. Normalization. Euclid's lemma (Nat and Int); any solution shrinks to a coprime one;
     in a coprime solution exactly one of x, y, z is even; over Int, a coprime solution for
     odd p ≥ 5 can be re-signed and reordered so that a ≡ 3 mod 4, b even, 32 ∣ b^p.
  3. The Frey curve y² = x(x − A)(x + B) with A + B = C: its 2-torsion, its discriminant, the
     change of variables to the minimal model Y² + XY = X³ + a2·X² + a4·X, the invariants
     c4 = A² + AB + B² and 256·Δ = (ABC)², semistability (no prime divides both Δ and c4,
     including the node at 2), the reduction mod q | A to the node family, whose chord law
     is the circle operation, and 256·Δ = ((abc)²)^p, so every odd prime's exact exponent in Δ is a
     multiple of p.
  4. Circle-operation restatement: x^n + y^n = z^n ⇔ (y/x)^n = mpow (z/x − 1) n over Rat.
  5. Level 2: the counts μ = 3, ν2 = 1, ν3 = 0, ν∞ = 2 for Γ0(2), which put the genus of
     X0(2) at 0 through the (cited, not proved) genus formula.

  LIBRARY NOTE: copied from fermat/lean/FreyPieces.lean (Nov 25) as Topics/Fermat/Lean_6_5_1__FreyPieces.
-/
import FusedAlgebra.Topics.Lean_7_4_2__ChangeOfCoordinates
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_7_4_2__Elliptic
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace FreyPieces
open CircleOp
open CircleOp.Cube (IsPrime MEq)

/-! ## 1. Exponent reduction -/

/-- FLT n: no x, y ≠ 0 and z in Nat with x^n + y^n = z^n. -/
def FLT (n : Nat) : Prop := ∀ x y z : Nat, x ≠ 0 → y ≠ 0 → x ^ n + y ^ n ≠ z ^ n

/-- 1a. FLT for d gives FLT for every multiple n of d (x^n = (x^(n/d))^d). -/
theorem flt_of_dvd {d n : Nat} (hdn : d ∣ n) (hd : FLT d) : FLT n := by
  obtain ⟨k, rfl⟩ := hdn
  intro x y z hx hy h
  apply hd (x ^ k) (y ^ k) (z ^ k) ((Nat.pos_iff_ne_zero.mp (Nat.pow_pos (Nat.pos_of_ne_zero hx)))) ((Nat.pos_iff_ne_zero.mp (Nat.pow_pos (Nat.pos_of_ne_zero hy))))
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k d]
  exact h

/-- A prime other than 2 is odd. -/
theorem prime_ne_two_odd {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · exfalso
    rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · constructive_linarith_cases
    · exact h2 h'.symm
  · exact h

/-- 1b. Every n ≥ 3 is divisible by 4 or by an odd prime. -/
theorem four_or_odd_prime (n : Nat) (hn : 3 ≤ n) :
    4 ∣ n ∨ ∃ p, IsPrime p ∧ p ≠ 2 ∧ p ∣ n := by
  have oddcase : ∀ m, 2 ≤ m → m % 2 = 1 → ∃ p, IsPrime p ∧ p ≠ 2 ∧ p ∣ m := by
    intro m hm hodd
    obtain ⟨p, hp, hpm⟩ := Moves.ProofGolf.yield_prime_factor hm
    refine ⟨p, hp, ?_, hpm⟩
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hpm
    constructive_linarith_cases
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rcases Nat.mod_two_eq_zero_or_one m with h' | h'
    · left
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h'
      exact ⟨k, by constructive_linarith_cases⟩
    · right
      obtain ⟨p, hp, hp2, hpm⟩ := oddcase m (by constructive_linarith_cases) h'
      exact ⟨p, hp, hp2, Nat.dvd_trans hpm (Nat.dvd_mul_left m 2)⟩
  · right; exact oddcase n (by constructive_linarith_cases) h

/-- 1c. FLT 4 and FLT for every odd prime give FLT for every n ≥ 3. -/
theorem flt_reduction (h4 : FLT 4) (hp : ∀ p, IsPrime p → p ≠ 2 → FLT p) :
    ∀ n, 3 ≤ n → FLT n := by
  intro n hn
  rcases four_or_odd_prime n hn with h | ⟨p, hpp, hp2, hpn⟩
  · exact flt_of_dvd h h4
  · exact flt_of_dvd hpn (hp p hpp hp2)

/-- 1d. FLT 4, FLT 3 and FLT for every prime p ≥ 5 (the Frey range) give FLT for every n ≥ 3. -/
theorem flt_reduction_frey (h4 : FLT 4) (h3 : FLT 3) (hp : ∀ p, IsPrime p → 5 ≤ p → FLT p) :
    ∀ n, 3 ≤ n → FLT n := by
  apply flt_reduction h4
  intro p hpp hp2
  have h1 := hpp.1
  rcases (show p = 3 ∨ p = 4 ∨ 5 ≤ p by constructive_linarith_cases) with h | h | h
  · subst h; exact h3
  · subst h
    rcases hpp.2 2 ⟨2, rfl⟩ with h' | h' <;> constructive_linarith_cases
  · exact hp p hpp h

/-! ## 2. Normalization -/

/-! ### 2a. Euclid's lemma -/

/-- 2a. Euclid's lemma on Nat: a prime dividing a product divides a factor. -/
theorem euclid {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (WholeNumberFacts.gcd_dvd_left p a) with h1 | h1
  · right; exact WholeNumberFacts.Coprime.dvd_of_dvd_mul_left h1 h
  · left; rw [← h1]; exact WholeNumberFacts.gcd_dvd_right p a

/-- 2a. Euclid's lemma on Int (through natAbs). -/
theorem euclid_int {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  simp only [Int.natAbs_natCast] at h
  rcases euclid hp h with h' | h'
  · left; rw [← Int.natAbs_dvd_natAbs]; simpa using h'
  · right; rw [← Int.natAbs_dvd_natAbs]; simpa using h'

/-- An odd prime is coprime to 2 (so to every power of 2). -/
theorem odd_prime_coprime_two {q : Nat} (hq : IsPrime q) (h2 : q ≠ 2) : Nat.Coprime q 2 := by
  have := prime_ne_two_odd hq h2
  rcases hq.2 _ (WholeNumberFacts.gcd_dvd_left q 2) with h | h
  · exact h
  · exfalso
    have hd : q ∣ 2 := h ▸ WholeNumberFacts.gcd_dvd_right q 2
    have h3 := Nat.le_of_dvd (by constructive_linarith_cases) hd
    have h4 := hq.1
    constructive_linarith_cases

/-! ### 2b. Coprime reduction -/

/-- 2b. A solution with x, y ≠ 0 shrinks (divide by gcd x y) to one with gcd x' y' = 1. -/
theorem coprime_reduction {n x y z : Nat} (hn : 1 ≤ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ n + y ^ n = z ^ n) :
    ∃ x' y' z', x' ≠ 0 ∧ y' ≠ 0 ∧ Nat.gcd x' y' = 1 ∧ x' ^ n + y' ^ n = z' ^ n
      ∧ x' ∣ x ∧ y' ∣ y := by
  have hg : 0 < Nat.gcd x y := WholeNumberFacts.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx)
  generalize hgd : Nat.gcd x y = g at hg
  obtain ⟨x', hx'⟩ : g ∣ x := hgd ▸ WholeNumberFacts.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ : g ∣ y := hgd ▸ WholeNumberFacts.gcd_dvd_right x y
  have hcop : Nat.gcd x' y' = 1 := by
    have := WholeNumberFacts.gcd_mul_left g x' y'
    rw [← hx', ← hy', hgd] at this
    have h2 : g * 1 = g * Nat.gcd x' y' := by rw [Nat.mul_one]; exact this
    exact (Nat.eq_of_mul_eq_mul_left hg h2).symm
  have hsum : z ^ n = g ^ n * (x' ^ n + y' ^ n) := by
    rw [← h, hx', hy', Nat.mul_pow, Nat.mul_pow, Nat.mul_add]
  have hgz : g ∣ z := by
    rw [← WholeNumberFacts.pow_dvd_pow_iff (show n ≠ 0 by constructive_linarith_cases), hsum]
    exact Nat.dvd_mul_right _ _
  obtain ⟨z', hz'⟩ := hgz
  refine ⟨x', y', z', ?_, ?_, hcop, ?_, ⟨g, by rw [hx', Nat.mul_comm]⟩, ⟨g, by rw [hy', Nat.mul_comm]⟩⟩
  · rintro rfl; simp at hx'; exact hx hx'
  · rintro rfl; simp at hy'; exact hy hy'
  · rw [hz', Nat.mul_pow] at hsum
    exact (Nat.eq_of_mul_eq_mul_left ((Nat.pow_pos hg)) hsum).symm


/-- 2b. So FLT n holds once coprime solutions are ruled out. -/
theorem flt_of_coprime {n : Nat} (hn : 1 ≤ n)
    (h : ∀ x y z : Nat, x ≠ 0 → y ≠ 0 → Nat.gcd x y = 1 → x ^ n + y ^ n ≠ z ^ n) : FLT n := by
  intro x y z hx hy hxyz
  obtain ⟨x', y', z', hx', hy', hc, he, -, -⟩ := coprime_reduction hn hx hy hxyz
  exact h x' y' z' hx' hy' hc he

/-! ### 2c. Parity -/

/-- x^n has the parity of x for n ≥ 1. -/
theorem pow_mod_two {x n : Nat} (hn : 1 ≤ n) : x ^ n % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · rw [Nat.zero_pow (by constructive_linarith_cases)]
  · rw [Nat.one_pow]

/-- 2c. In a coprime solution exactly one of x, y, z is even. -/
theorem coprime_parity {n x y z : Nat} (hn : 1 ≤ n) (hc : Nat.gcd x y = 1)
    (h : x ^ n + y ^ n = z ^ n) :
    (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 1)
      ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 0) := by
  have hx := pow_mod_two (x := x) hn
  have hy := pow_mod_two (x := y) hn
  have hz := pow_mod_two (x := z) hn
  have hm : (x ^ n + y ^ n) % 2 = z ^ n % 2 := by rw [h]
  rw [Nat.add_mod, hx, hy, hz] at hm
  have hnot : ¬ (x % 2 = 0 ∧ y % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have : 2 ∣ Nat.gcd x y := WholeNumberFacts.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hc] at this; exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;> rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
    rcases Nat.mod_two_eq_zero_or_one z with c | c <;> rw [a, b, c] at hm ⊢ <;>
    first | decide | exact absurd hm (by decide) | exact absurd ⟨a, b⟩ hnot

/-! ### 2d. Frey normalization over Int -/

/-- (−x)^(2k+1) = −x^(2k+1). -/
theorem neg_pow_odd (x : Int) (k : Nat) : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  induction k with
  | zero => simp [Int.pow_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by constructive_linarith_cases, Int.pow_succ, Int.pow_succ, ih,
      Int.pow_succ x (2 * k + 1 + 1), Int.pow_succ x (2 * k + 1)]
    constructive_arith

/-- (−x)^p = −x^p for odd p. -/
theorem neg_pow_of_odd {p : Nat} (hp : p % 2 = 1) (x : Int) : (-x) ^ p = -(x ^ p) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by constructive_linarith_cases⟩
  exact neg_pow_odd x k

/-- Over Int, x^n % 2 = x % 2 for n ≥ 1. -/
theorem int_pow_emod_two (x : Int) {n : Nat} (hn : 1 ≤ n) : x ^ n % 2 = x % 2 := by
  induction n with
  | zero => constructive_linarith_cases
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [Int.pow_succ]
    · rw [Int.pow_succ, Int.mul_emod, ih h0]
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by constructive_linarith_cases) with h | h <;> rw [h] <;> decide

/-- From o1^p + e^p + o2^p = 0 with o1 odd, e even: re-sign to a' ≡ 3 mod 4, b' even. -/
theorem normalize_core {p : Nat} (hp : p % 2 = 1) {o1 e o2 : Int}
    (h1 : o1 % 2 = 1) (he : e % 2 = 0) (h : o1 ^ p + e ^ p + o2 ^ p = 0) :
    ∃ a' b' c' : Int, a' ^ p + b' ^ p = c' ^ p ∧ a' % 4 = 3 ∧ b' % 2 = 0
      ∧ (a' * b' * c').natAbs = (o1 * e * o2).natAbs := by
  rcases WholeNumberFacts.Int.emod_four_of_odd h1 with h4 | h4
  · refine ⟨o1, e, -o2, ?_, h4, he, ?_⟩
    · rw [neg_pow_of_odd hp]; constructive_linarith_cases
    · simp [Int.natAbs_mul, Int.natAbs_neg]
  · refine ⟨-o1, -e, o2, ?_, WholeNumberFacts.Int.neg_emod_four_of_emod_four_eq_one h4,
      WholeNumberFacts.Int.neg_emod_two_of_emod_two_eq_zero he, ?_⟩
    · rw [neg_pow_of_odd hp, neg_pow_of_odd hp]; constructive_linarith_cases
    · simp [Int.natAbs_mul, Int.natAbs_neg]

/-- b even and p ≥ 5 give 32 ∣ b^p. -/
theorem two_pow_dvd {p : Nat} (h5 : 5 ≤ p) {b : Int} (hb : b % 2 = 0) : (32 : Int) ∣ b ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by constructive_linarith_cases⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = 5 + m := ⟨p - 5, by constructive_linarith_cases⟩
  rw [OrderedFieldFacts.mul_pow, OrderedFieldFacts.pow_add]
  exact ⟨2 ^ m * k ^ (5 + m), by rw [show (2:Int) ^ 5 = 32 by decide]; constructive_arith⟩

/-- 2d. Frey normalization: a coprime Int solution for odd p ≥ 5 becomes one with a' ≡ 3 mod 4, b' even, 32 ∣ b'^p, same |abc|. -/
theorem frey_normalize {p : Nat} (hp : p % 2 = 1) (h5 : 5 ≤ p) {a b c : Int}
    (hcop : Int.gcd a b = 1) (habc : a * b * c ≠ 0) (h : a ^ p + b ^ p = c ^ p) :
    ∃ a' b' c' : Int, a' ^ p + b' ^ p = c' ^ p ∧ a' % 4 = 3 ∧ b' % 2 = 0
      ∧ (a' * b' * c').natAbs = (a * b * c).natAbs ∧ a' * b' * c' ≠ 0 ∧ (32 : Int) ∣ b' ^ p := by
  have hp1 : 1 ≤ p := by constructive_linarith_cases
  have ha := int_pow_emod_two a hp1
  have hb := int_pow_emod_two b hp1
  have hc := int_pow_emod_two c hp1
  have hnot : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have d1 : 2 ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h1)
    have d2 : 2 ∣ b.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h2)
    have : 2 ∣ Int.gcd a b := WholeNumberFacts.dvd_gcd d1 d2
    rw [hcop] at this; exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
  have hm : (a ^ p + b ^ p) % 2 = c ^ p % 2 := by rw [h]
  rw [Int.add_emod, ha, hb, hc] at hm
  have hnc := neg_pow_of_odd hp c
  suffices H : ∃ a' b' c' : Int, a' ^ p + b' ^ p = c' ^ p ∧ a' % 4 = 3 ∧ b' % 2 = 0
      ∧ (a' * b' * c').natAbs = (a * b * c).natAbs by
    obtain ⟨a', b', c', h1, h2, h3, h4⟩ := H
    refine ⟨a', b', c', h1, h2, h3, h4, ?_, two_pow_dvd h5 h3⟩
    intro h0
    rw [h0] at h4
    exact habc (Int.natAbs_eq_zero.mp h4.symm)
  rcases (show (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0)
      ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) by
        rcases WholeNumberFacts.Int.emod_two_eq a with x | x <;> rcases WholeNumberFacts.Int.emod_two_eq b with y | y <;>
          rcases WholeNumberFacts.Int.emod_two_eq c with z | z <;> rw [x, y, z] at hm ⊢ <;>
          first | decide | exact absurd hm (by decide) | exact absurd ⟨x, y⟩ hnot) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨a', b', c', e1, e2, e3, e4⟩ := normalize_core hp h2 h1 (o2 := -c) (by rw [hnc]; constructive_linarith_cases)
    refine ⟨a', b', c', e1, e2, e3, ?_⟩
    rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]; constructive_arith
  · obtain ⟨a', b', c', e1, e2, e3, e4⟩ := normalize_core hp h1 h2 (o2 := -c) (by rw [hnc]; constructive_linarith_cases)
    refine ⟨a', b', c', e1, e2, e3, ?_⟩
    rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]
  · obtain ⟨a', b', c', e1, e2, e3, e4⟩ :=
      normalize_core hp h1 (WholeNumberFacts.Int.neg_emod_two_of_emod_two_eq_zero h3) (o2 := b) (by rw [hnc]; constructive_linarith_cases)
    refine ⟨a', b', c', e1, e2, e3, ?_⟩
    rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]; constructive_arith

/-! ## 3. The Frey curve y² = x(x − A)(x + B) -/

/-- The Frey cubic x(x − A)(x + B). -/
def freyRHS (A B x : Int) : Int := x * (x - A) * (x + B)

/-! ### 3a. Two-torsion -/

/-- 3a. The 2-torsion points (0,0), (A,0), (−B,0) lie on E. -/
theorem frey_two_torsion (A B : Int) :
    (0 : Int) * 0 = freyRHS A B 0 ∧ (0 : Int) * 0 = freyRHS A B A ∧ (0 : Int) * 0 = freyRHS A B (-B) := by
  unfold freyRHS; refine ⟨?_, ?_, ?_⟩ <;> constructive_arith

/-! ### 3b. Discriminant -/

/-- 3b. 16·(product of root differences)² = 16(ABC)² when A + B = C. -/
theorem frey_disc_roots (A B C : Int) (hC : A + B = C) :
    16 * ((0 - A) * (A - (-B)) * (0 - (-B))) ^ 2 = 16 * (A * B * C) ^ 2 := by
  subst hC; constructive_arith

/-! ### 3c. Minimal model -/

/-- 3c. The identity behind x = 4X, y = 8Y + 4X. -/
theorem frey_change_of_vars (A B X Y : Int) :
    (8 * Y + 4 * X) ^ 2 - 4 * X * (4 * X - A) * (4 * X + B)
      = 64 * (Y ^ 2 + X * Y - X ^ 3) - 16 * (B - A - 1) * X ^ 2 + 4 * (A * B) * X := by constructive_arith

/-- 3c. A ≡ 3 mod 4 and 16 ∣ B give 4 ∣ B − A − 1 and 16 ∣ AB. -/
theorem frey_minimal_divisibility {A B : Int} (hA : A % 4 = 3) (hB : 16 ∣ B) :
    4 ∣ B - A - 1 ∧ 16 ∣ A * B := by
  obtain ⟨k, hk⟩ := hB
  have hq := Int.emod_add_mul_ediv A 4
  rw [hA] at hq
  exact ⟨⟨4 * k - A / 4 - 1, by rw [hk]; constructive_linarith⟩, Int.dvd_trans ⟨k, hk⟩ (Int.dvd_mul_left A B)⟩

/-- a2 = (B − A − 1)/4 of the minimal model. -/
def a2of (A B : Int) : Int := (B - A - 1) / 4
/-- a4 = −AB/16 of the minimal model. -/
def a4of (A B : Int) : Int := -((A * B) / 16)

/-- 3c. With these integers, (4X, 8Y + 4X) is on E exactly when Y² + XY = X³ + a2X² + a4X. -/
theorem frey_minimal_model {A B : Int} (hA : A % 4 = 3) (hB : 16 ∣ B) :
    4 * a2of A B = B - A - 1 ∧ 16 * a4of A B = -(A * B) ∧
    ∀ X Y : Int, (8 * Y + 4 * X) ^ 2 = freyRHS A B (4 * X) ↔
      Y ^ 2 + X * Y = X ^ 3 + a2of A B * X ^ 2 + a4of A B * X := by
  have h1 : 4 * a2of A B = B - A - 1 := by
    unfold a2of; exact Int.mul_ediv_cancel' (frey_minimal_divisibility hA hB).1
  have h2 : 16 * a4of A B = -(A * B) := by
    unfold a4of
    obtain ⟨k, hk⟩ := hB
    have : A * B = 16 * (A * k) := by rw [hk]; constructive_arith
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]; constructive_ring
  refine ⟨h1, h2, fun X Y => ?_⟩
  have key := frey_change_of_vars A B X Y
  unfold freyRHS
  generalize a2of A B = a2 at h1
  generalize a4of A B = a4 at h2
  constructor
  · intro h; constructive_arith
  · intro h; constructive_arith

/-! ### 3d. Invariants of the minimal model -/

/-- The model Y² + XY = X³ + a2X² + a4X (a1 = 1, a3 = a6 = 0). -/
def freyModel (a2 a4 : Int) : LongFormCubicCurve Int := ⟨1, a2, 0, a4, 0⟩

/-- 3d. c4 of the Frey model is A² + AB + B². -/
theorem frey_c4 {A B a2 a4 : Int} (h2 : 4 * a2 = B - A - 1) (h4 : 16 * a4 = -(A * B)) :
    (freyModel a2 a4).c₄ = A ^ 2 + A * B + B ^ 2 := by
  simp only [LongFormCubicCurve.c₄, LongFormCubicCurve.b₂, LongFormCubicCurve.b₄, freyModel]
  constructive_arith

/-- 3d. 256·Δ of the Frey model is (ABC)². -/
theorem frey_disc {A B C a2 a4 : Int} (hC : A + B = C) (h2 : 4 * a2 = B - A - 1)
    (h4 : 16 * a4 = -(A * B)) :
    256 * (freyModel a2 a4).discriminant = (A * B * C) ^ 2 := by
  subst hC
  simp only [LongFormCubicCurve.discriminant, LongFormCubicCurve.b₂, LongFormCubicCurve.b₄, LongFormCubicCurve.b₆, LongFormCubicCurve.b₈, freyModel]
  have hb2 : (1 : Int) * 1 + 4 * a2 = B - A := by constructive_arith
  rw [hb2]
  constructive_arith

/-! ### 3e. Semistability: only nodes -/

/-- A prime cannot divide two coprime integers. -/
theorem prime_dvd_gcd_false {q : Nat} (hq : IsPrime q) {A B : Int} (hcop : Int.gcd A B = 1)
    (hA : (q : Int) ∣ A) (hB : (q : Int) ∣ B) : False := by
  have d1 : q ∣ A.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hA
  have d2 : q ∣ B.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hB
  have : q ∣ Int.gcd A B := WholeNumberFacts.dvd_gcd d1 d2
  rw [hcop] at this
  have := Nat.le_of_dvd (by constructive_linarith_cases) this
  have := hq.1
  constructive_linarith_cases

/-- 3e. If gcd(A, B) = 1, a prime dividing ABC does not divide A² + AB + B². -/
theorem frey_c4_not_dvd {A B C : Int} (hC : A + B = C) (hcop : Int.gcd A B = 1) {q : Nat}
    (hq : IsPrime q) (hd : (q : Int) ∣ A * B * C) : ¬ (q : Int) ∣ A ^ 2 + A * B + B ^ 2 := by
  intro hc
  rcases euclid_int hq hd with hab | hC'
  · rcases euclid_int hq hab with hA | hB
    · have : (q : Int) ∣ B * B := by
        have e : B * B = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by constructive_arith
        rw [e]; exact Int.dvd_sub hc (Int.dvd_trans hA (Int.dvd_mul_right A _))
      rcases euclid_int hq this with h | h <;> exact prime_dvd_gcd_false hq hcop hA h
    · have : (q : Int) ∣ A * A := by
        have e : A * A = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by constructive_arith
        rw [e]; exact Int.dvd_sub hc (Int.dvd_trans hB (Int.dvd_mul_right B _))
      rcases euclid_int hq this with h | h <;> exact prime_dvd_gcd_false hq hcop h hB
  · have : (q : Int) ∣ A * A := by
      have e : A * A = (A ^ 2 + A * B + B ^ 2) - B * C := by subst hC; constructive_arith
      rw [e]; exact Int.dvd_sub hc (Int.dvd_trans hC' (Int.dvd_mul_left B C))
    rcases euclid_int hq this with h | h <;>
    · have hB : (q : Int) ∣ B := by
        have e : B = C - A := by constructive_linarith_cases
        rw [e]; exact Int.dvd_sub hC' h
      exact prime_dvd_gcd_false hq hcop h hB

/-- 3e. Semistability: a prime dividing Δ never divides c4 (node, not cusp). -/
theorem frey_semistable {A B C a2 a4 : Int} (hC : A + B = C) (hcop : Int.gcd A B = 1)
    (h2 : 4 * a2 = B - A - 1) (h4 : 16 * a4 = -(A * B)) {q : Nat} (hq : IsPrime q)
    (hd : (q : Int) ∣ (freyModel a2 a4).discriminant) : ¬ (q : Int) ∣ (freyModel a2 a4).c₄ := by
  rw [frey_c4 h2 h4]
  apply frey_c4_not_dvd hC hcop hq
  have h256 : (q : Int) ∣ (A * B * C) * (A * B * C) := by
    rw [show (A * B * C) * (A * B * C) = (A * B * C) ^ 2 by constructive_arith, ← frey_disc hC h2 h4]
    exact Int.dvd_trans hd (Int.dvd_mul_left 256 _)
  rcases euclid_int hq h256 with h | h <;> exact h

/-- 3e. **Δ and c4 of the Frey model share no factor**: semistability at every prime at once.
    Shape: a cusp at a prime p would be p dividing both numbers, so one gcd says there is no cusp anywhere. -/
theorem frey_coprime {A B C a2 a4 : Int} (hC : A + B = C) (hcop : Int.gcd A B = 1)
    (h2 : 4 * a2 = B - A - 1) (h4 : 16 * a4 = -(A * B)) :
    Int.gcd (freyModel a2 a4).discriminant (freyModel a2 a4).c₄ = 1 := by
  -- a gcd of 0 or at least 2 has a prime factor, and no prime divides both
  have none : ∀ q : Nat, IsPrime q → ¬ q ∣ Int.gcd (freyModel a2 a4).discriminant (freyModel a2 a4).c₄ := fun q hq hqg =>
    have hqg : (q : Int) ∣ (Int.gcd (freyModel a2 a4).discriminant (freyModel a2 a4).c₄ : Int) := by
      obtain ⟨c, hc⟩ := hqg; exact ⟨(c : Int), by rw [hc]; exact Int.natCast_mul q c⟩
    frey_semistable hC hcop h2 h4 hq (Int.dvd_trans hqg (WholeNumberFacts.Int.gcd_dvd_left _ _))
      (Int.dvd_trans hqg (WholeNumberFacts.Int.gcd_dvd_right _ _))
  match hg : Int.gcd (freyModel a2 a4).discriminant (freyModel a2 a4).c₄ with
  | 0 => exact absurd (hg ▸ Nat.dvd_zero 2) (none 2 ⟨Nat.le_refl 2, fun d hd => by
      have hle := Nat.le_of_dvd (by constructive_linarith) hd
      match d with
      | 0 => exact absurd (Nat.eq_zero_of_zero_dvd hd) (by constructive_linarith)
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr rfl
      | n + 3 => exact absurd hle (by constructive_linarith)⟩)
  | 1 => rfl
  | n + 2 =>
    obtain ⟨p, hp, hd⟩ := Moves.ProofGolf.yield_prime_factor (N := n + 2) (Nat.le_add_left 2 n)
    exact absurd (hg ▸ hd) (none p hp)

/-- 3e. **The Frey model has the smallest discriminant of all the equations of its curve**, at every prime at once: any other
    whole-number equation of the curve, reached by sliding, tilting and rescaling with fractions, has discriminant d¹²·Δ for a whole
    number d. Since Δ and c4 share no factor, there is nothing left to divide out. -/
theorem curve_of_coprime_sum_has_smallest_discriminant {A B C a2 a4 : Int} (sum : A + B = C) (coprime : Int.gcd A B = 1)
    (second_coefficient : 4 * a2 = B - A - 1) (fourth_coefficient : 16 * a4 = -(A * B)) {W' : LongFormCubicCurve Int}
    {u r s t : Moves.Fraction}
    (same_curve : ((freyModel a2 a4).map Moves.Fraction.ofInt).ChangeOfCoordinates (W'.map Moves.Fraction.ofInt) u r s t) :
    ∃ d : Int, u * Moves.Fraction.ofInt d = 1 ∧ W'.discriminant = d ^ 12 * (freyModel a2 a4).discriminant :=
  LongFormCubicCurve.discriminant_is_smallest_for_curve_when_invariants_share_no_factor
    (frey_coprime sum coprime second_coefficient fourth_coefficient) same_curve

/-- 3e. **Completing the square**: where 2 has an undo, t² + t = a has a solution exactly when 1 + 4a is a square. For the
    Frey model's node, T² + T − a2 is the polynomial of the two tangent slopes, so this says when the node is split.
    Shape: four t × (t + 1) rectangles around a unit square make the square of side 2t + 1. -/
theorem exists_root_iff_exists_square {R : Type} [Lean.Grind.CommRing R] {half : R} (h : half * 2 = 1) (a : R) :
    (∃ t, t * t + t = a) ↔ ∃ s, s * s = 1 + 4 * a := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨2 * t + 1, by constructive_ring⟩
  · rintro ⟨s, hs⟩
    refine ⟨half * (s - 1), ?_⟩
    calc half * (s - 1) * (half * (s - 1)) + half * (s - 1)
        = half * half * (s * s) - half * (half * 2) * s + half * half + half * s - half := by constructive_ring
      _ = half * half * (1 + 4 * a) - half * s + half * half + half * s - half * (half * 2) := by
          rw [hs, h]; constructive_ring
      _ = (half * 2) * (half * 2) * a := by constructive_ring
      _ = a := by rw [h]; constructive_ring

/-- 3e. **When the Frey node splits, over any ring where 2 has an inverse.** Where a4 is 0, the curve Y² + XY = X³ + a2X² + a4X crosses
    itself at the origin. Leave out X³, which is flat there, and what is left is two lines Y = mX and Y = nX exactly when B − A is a
    square.
    Plain words: the two branches at the crossing point in directions the number system knows exactly when it knows a root of B − A.
    Where B − A is 0 as well the two lines can be one and the point is a cusp: the statement still holds, with m = n. The lines point
    in truly different directions when B − A has an inverse; over a ring that isn't a field there are cases between, such as
    B − A = 3 mod 9. Asking a4 = 0 asks that A·B is 0 there, so at a prime dividing A + B alone the crossing is elsewhere.
    Formal: for 4·a2 = B − A − 1 and a4 = 0 in a commutative ring with 2 invertible, there are m, n with
    Y² + XY − (X³ + a2X² + a4X) = (Y − mX)(Y − nX) − X³ for all X, Y exactly when s² = B − A for some s. Standard terms: split
    multiplicative reduction of the Frey curve, read in the residue field, away from 2 (Silverman, The Arithmetic of Elliptic Curves,
    VII.5; Mathlib `WeierstrassCurve.HasSplitMultiplicativeReduction`). -/
theorem node_splits_into_two_lines_exactly_when_difference_is_square {R : Type} [Lean.Grind.CommRing R] {half A B a2 a4 : R}
    (half_of_two : half * 2 = 1) (second_coefficient : 4 * a2 = B - A - 1) (crossing_at_origin : a4 = 0) :
    (∃ m n, ∀ X Y : R, Y * Y + X * Y - (X * X * X + a2 * (X * X) + a4 * X) = (Y - m * X) * (Y - n * X) - X * X * X) ↔
      ∃ s, s * s = B - A := by
  subst crossing_at_origin
  rw [show B - A = 1 + 4 * a2 by rw [second_coefficient]; constructive_ring, ← exists_root_iff_exists_square half_of_two]
  constructor
  · rintro ⟨m, n, lines⟩
    -- read the two sides at (1, 0) and (1, 1): m·n = −a2 and m + n = −1
    have at_zero := lines 1 0
    have at_one := lines 1 1
    refine ⟨m, ?_⟩
    calc m * m + m = (1 - m) * (0 * 0 + 1 * 0 - (1 * 1 * 1 + a2 * (1 * 1) + 0 * 1) - ((0 - m * 1) * (0 - n * 1) - 1 * 1 * 1)) +
            m * (1 * 1 + 1 * 1 - (1 * 1 * 1 + a2 * (1 * 1) + 0 * 1) - ((1 - m * 1) * (1 - n * 1) - 1 * 1 * 1)) + a2 := by constructive_ring
      _ = a2 := by rw [at_zero, at_one]; constructive_ring
  · rintro ⟨t, root⟩
    refine ⟨t, -1 - t, fun X Y => ?_⟩
    rw [← root]; constructive_ring

/-- 3e. The quadratic behind the node's two directions: for an odd q, T² + T − a2 has a root mod q exactly when B − A is a square
    mod q. This is about the quadratic alone; `node_splits_into_two_lines_exactly_when_difference_is_square_modulo_odd_number`
    says where it speaks of the curve.
    Shape: the same completed square as `exists_root_iff_exists_square`, 4(t² + t − a2) = (2t + 1)² − (B − A), counted mod q,
    where (q + 1)/2 is the half. -/
theorem exists_dvd_mul_self_add_sub_iff_exists_dvd_mul_self_sub {A B a2 q : Int} (second_coefficient : 4 * a2 = B - A - 1) (odd : q % 2 = 1) :
    (∃ t, q ∣ t * t + t - a2) ↔ ∃ s, q ∣ s * s - (B - A) := by
  obtain ⟨n, hn⟩ : ∃ n, q = 2 * n + 1 := ⟨q / 2, by constructive_linarith_cases⟩
  constructor
  · rintro ⟨t, c, hc⟩
    exact ⟨2 * t + 1, 4 * c, by constructive_linarith⟩
  · rintro ⟨s, c, hc⟩
    refine ⟨(s - 1) * (n + 1), ?_⟩
    -- with t = (s − 1)(n + 1), 2t + 1 = s + q(s − 1), so q divides 4X for X = t² + t − a2; and 4(n + 1)²X = X + q(q + 2)X
    have four : 4 * ((s - 1) * (n + 1) * ((s - 1) * (n + 1)) + (s - 1) * (n + 1) - a2) =
        q * (c + 2 * s * (s - 1) + q * ((s - 1) * (s - 1))) := by
      have e : q * (c + 2 * s * (s - 1) + q * ((s - 1) * (s - 1))) =
          q * c + q * (2 * s * (s - 1)) + q * q * ((s - 1) * (s - 1)) := by constructive_ring
      rw [e, ← hc, hn]
      calc _ = 4 * ((s - 1) * (n + 1) * ((s - 1) * (n + 1)) + (s - 1) * (n + 1)) - 4 * a2 := by constructive_ring
        _ = _ := by rw [second_coefficient]; constructive_ring
    generalize hX : (s - 1) * (n + 1) * ((s - 1) * (n + 1)) + (s - 1) * (n + 1) - a2 = X at four ⊢
    generalize c + 2 * s * (s - 1) + q * ((s - 1) * (s - 1)) = D at four
    refine ⟨(n + 1) * (n + 1) * D - (q + 2) * X, ?_⟩
    calc X = (n + 1) * (n + 1) * (4 * X) - (2 * n + 1) * (2 * n + 1 + 2) * X := by constructive_ring
      _ = q * ((n + 1) * (n + 1) * D - (q + 2) * X) := by rw [four, ← hn]; constructive_ring

/-- 3e. **When the Frey node splits, read in whole numbers.** Where an odd q divides a4 (every odd prime dividing A·B does), the curve
    Y² + XY = X³ + a2X² + a4X crosses itself at the origin mod q. Leave out X³, which is flat there, and what is left is two lines
    Y = mX and Y = nX, with whole-number slopes mod q, exactly when B − A is a square mod q. At a prime dividing A that square is B,
    and at one dividing B it is −A.
    Plain words: the two branches at the crossing point in whole-number directions exactly when B − A is a square there.
    Formal: for 4·a2 = B − A − 1, q odd (prime or not) and q ∣ a4, there are m, n with Y² + XY − (X³ + a2X² + a4X) ≡
    (Y − mX)(Y − nX) − X³ mod q for all X, Y exactly when q ∣ s² − (B − A) for some s. At an odd prime dividing A + B the crossing is
    elsewhere, and this says nothing about it. Where q also divides B − A, which can't happen for coprime A and B, the two lines are
    one and the point is a cusp; the statement still holds, with m = n. Standard terms: split multiplicative reduction of the Frey curve, away from 2
    (Silverman, The Arithmetic of Elliptic Curves, VII.5), with ℤ/q as the residue ring. -/
theorem node_splits_into_two_lines_exactly_when_difference_is_square_modulo_odd_number {A B a2 a4 q : Int}
    (second_coefficient : 4 * a2 = B - A - 1) (odd : q % 2 = 1) (crossing_at_origin : q ∣ a4) :
    (∃ m n, ∀ X Y : Int, q ∣ Y * Y + X * Y - (X * X * X + a2 * (X * X) + a4 * X) - ((Y - m * X) * (Y - n * X) - X * X * X)) ↔
      ∃ s, q ∣ s * s - (B - A) := by
  rw [← exists_dvd_mul_self_add_sub_iff_exists_dvd_mul_self_sub second_coefficient odd]
  obtain ⟨d, hd⟩ := crossing_at_origin
  constructor
  · rintro ⟨m, n, lines⟩
    -- read the two sides at (1, 0) and (1, 1): m·n ≡ −a2 and m + n ≡ −1
    obtain ⟨b, hb⟩ := lines 1 0
    obtain ⟨c, hc⟩ := lines 1 1
    refine ⟨m, b - m * b + m * c + d, ?_⟩
    calc m * m + m - a2
        = (1 - m) * (0 * 0 + 1 * 0 - (1 * 1 * 1 + a2 * (1 * 1) + a4 * 1) - ((0 - m * 1) * (0 - n * 1) - 1 * 1 * 1)) +
            m * (1 * 1 + 1 * 1 - (1 * 1 * 1 + a2 * (1 * 1) + a4 * 1) - ((1 - m * 1) * (1 - n * 1) - 1 * 1 * 1)) + a4 := by constructive_ring
      _ = q * (b - m * b + m * c + d) := by rw [hb, hc, hd]; constructive_ring
  · rintro ⟨t, c, hc⟩
    refine ⟨t, -1 - t, fun X Y => ⟨c * (X * X) - d * X, ?_⟩⟩
    calc _ = (t * t + t - a2) * (X * X) - a4 * X := by constructive_ring
      _ = _ := by rw [hc, hd]; constructive_ring

/-- 3e. At 2: A odd and 32 ∣ B make c4 odd and 4 ∣ Δ, so 2 is a bad prime with a node. -/
theorem frey_at_two {A B C a2 a4 : Int} (hC : A + B = C) (hA : A % 2 = 1) (hB : 32 ∣ B)
    (h2 : 4 * a2 = B - A - 1) (h4 : 16 * a4 = -(A * B)) :
    (freyModel a2 a4).c₄ % 2 = 1 ∧ 4 ∣ (freyModel a2 a4).discriminant := by
  obtain ⟨m, rfl⟩ := hB
  constructor
  · rw [frey_c4 h2 h4]
    obtain ⟨k, rfl⟩ : ∃ k, A = 2 * k + 1 := ⟨A / 2, by constructive_linarith_cases⟩
    have : (2 * k + 1) ^ 2 + (2 * k + 1) * (32 * m) + (32 * m) ^ 2
        = 2 * (2 * k * k + 2 * k + 32 * k * m + 16 * m + 512 * m * m) + 1 := by constructive_arith
    rw [this, Int.add_comm, Int.add_mul_emod_self_left]; rfl
  · have hD := frey_disc hC h2 h4
    have : (A * (32 * m) * C) ^ 2 = 1024 * (A * m * C) ^ 2 := by constructive_arith
    rw [this] at hD
    exact ⟨(A * m * C) ^ 2, by constructive_linarith_cases⟩

/-! ### 3f. Node shape and the circle-operation chord law -/

/-- 3f. For an odd prime q dividing A, q divides a4. -/
theorem frey_a4_mod_q {A B a4 : Int} (h4 : 16 * a4 = -(A * B)) {q : Nat} (hq : IsPrime q)
    (h2 : q ≠ 2) (hA : (q : Int) ∣ A) : (q : Int) ∣ a4 := by
  have h16 : (q : Int) ∣ 16 * a4 := by
    rw [h4]; exact Int.dvd_neg.mpr (Int.dvd_trans hA (Int.dvd_mul_right A B))
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h16
  simp only [Int.natAbs_natCast] at h16
  have hc : Nat.Coprime q 16 := WholeNumberFacts.Coprime.pow_right 4 (odd_prime_coprime_two hq h2)
  have := WholeNumberFacts.Coprime.dvd_of_dvd_mul_left hc h16
  rw [← Int.natAbs_dvd_natAbs]; simpa using this

/-- 3f. Then mod q the model is the node family Y² + 1·XY = X³ + a2X². -/
theorem frey_reduces_to_node {a2 a4 : Int} {q : Nat} (h : (q : Int) ∣ a4) (X Y : Int) :
    MEq q (Y * Y + X * Y - (X * X * X + a2 * X * X + a4 * X))
          (Y * Y + 1 * X * Y - (X * X * X + a2 * X * X)) := by
  unfold MEq
  rw [show Y * Y + X * Y - (X * X * X + a2 * X * X + a4 * X) - (Y * Y + 1 * X * Y - (X * X * X + a2 * X * X))
      = a4 * (-X) by constructive_arith]
  exact Int.dvd_trans h (Int.dvd_mul_right a4 _)

section Chord
variable {R : Type} [Lean.Grind.CommRing R]

/-- The x-coordinate of the second meeting point of the line y = t·x with the node of slopes m1, m2. -/
def nodeX (m1 m2 t : R) : R := (t - m1) * (t - m2)

/-- The collinearity determinant of three points. -/
def chordDet (x1 y1 x2 y2 x3 y3 : R) : R := x1 * (y2 - y3) - y1 * (x2 - x3) + (x2 * y3 - x3 * y2)

/-- 3f. (m2 − m1)·det = Vandermonde · (∏(tᵢ − m1) − ∏(tᵢ − m2)). -/
theorem node_chord_identity (m1 m2 t1 t2 t3 : R) :
    (m2 - m1) * chordDet (nodeX m1 m2 t1) (t1 * nodeX m1 m2 t1) (nodeX m1 m2 t2)
        (t2 * nodeX m1 m2 t2) (nodeX m1 m2 t3) (t3 * nodeX m1 m2 t3)
      = (t1 - t2) * (t2 - t3) * (t3 - t1) *
        ((t1 - m1) * (t2 - m1) * (t3 - m1) - (t1 - m2) * (t2 - m2) * (t3 - m2)) := by
  unfold chordDet nodeX; constructive_arith
end Chord

/-- 3f. The point (x, t·x), x = nodeX, lies on y² + a1xy = x³ + a2x² with a1 = −(m1+m2), a2 = −m1m2 (library node_param). -/
theorem node_point (m1 m2 t : Int) :
    let x := nodeX m1 m2 t
    (t * x) * (t * x) + (-(m1 + m2)) * x * (t * x) = x * x * x + (-(m1 * m2)) * x * x := by
  intro x
  have h := EllipticLead.node_param (-(m1 + m2)) (-(m1 * m2)) t
  have e : x = t * t + (-(m1 + m2)) * t - (-(m1 * m2)) := by
    simp only [x, nodeX]; rw [EllipticLead.slopes_factor]
  rw [e]; exact h

-- `rat_mul_ne_zero` (nonzero times nonzero is nonzero): same statement as `OrderedFieldFacts.mul_ne_zero`, kept
-- there (one proof per fact, Dec 26, 2026).

/-- (1 + d/b)·b = b + d for b ≠ 0. -/
theorem one_add_div_mul {b d : Moves.Fraction} (h : b ≠ 0) : (1 + d / b) * b = b + d := by
  rw [OrderedFieldFacts.add_mul, OrderedFieldFacts.div_mul_cancel h, OrderedFieldFacts.one_mul]

/-- 3f. Link: three points of the node are collinear exactly when s1 ◯ s2 ◯ s3 = 0, sᵢ = (m2 − m1)/(tᵢ − m2). -/
theorem node_chord_circ (m1 m2 t1 t2 t3 : Moves.Fraction) (hm : m1 ≠ m2)
    (h12 : t1 ≠ t2) (h23 : t2 ≠ t3) (h31 : t3 ≠ t1)
    (h1 : t1 ≠ m2) (h2 : t2 ≠ m2) (h3 : t3 ≠ m2) :
    chordDet (nodeX m1 m2 t1) (t1 * nodeX m1 m2 t1) (nodeX m1 m2 t2)
        (t2 * nodeX m1 m2 t2) (nodeX m1 m2 t3) (t3 * nodeX m1 m2 t3) = 0 ↔
      circ (circ ((m2 - m1) / (t1 - m2)) ((m2 - m1) / (t2 - m2))) ((m2 - m1) / (t3 - m2)) = 0 := by
  have key := node_chord_identity m1 m2 t1 t2 t3
  have sub_ne : ∀ u v : Moves.Fraction, u ≠ v → u - v ≠ 0 := fun u v h e => h (by constructive_arith)
  have e1 := sub_ne _ _ h1
  have e2 := sub_ne _ _ h2
  have e3 := sub_ne _ _ h3
  have hlift : (1 + circ (circ ((m2 - m1) / (t1 - m2)) ((m2 - m1) / (t2 - m2))) ((m2 - m1) / (t3 - m2)))
      * ((t1 - m2) * (t2 - m2) * (t3 - m2)) = (t1 - m1) * (t2 - m1) * (t3 - m1) := by
    rw [slope_of_circ_equal_product_of_slopes, slope_of_circ_equal_product_of_slopes]
    have f1 := one_add_div_mul (d := m2 - m1) e1
    have f2 := one_add_div_mul (d := m2 - m1) e2
    have f3 := one_add_div_mul (d := m2 - m1) e3
    generalize 1 + (m2 - m1) / (t1 - m2) = u1 at f1 ⊢
    generalize 1 + (m2 - m1) / (t2 - m2) = u2 at f2 ⊢
    generalize 1 + (m2 - m1) / (t3 - m2) = u3 at f3 ⊢
    constructive_arith
  have hV : (t1 - t2) * (t2 - t3) * (t3 - t1) ≠ 0 :=
    OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.mul_ne_zero (sub_ne _ _ h12) (sub_ne _ _ h23)) (sub_ne _ _ h31)
  have hB : (t1 - m2) * (t2 - m2) * (t3 - m2) ≠ 0 := OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.mul_ne_zero e1 e2) e3
  have hd : m2 - m1 ≠ 0 := sub_ne _ _ (fun h => hm h.symm)
  generalize chordDet (nodeX m1 m2 t1) (t1 * nodeX m1 m2 t1) (nodeX m1 m2 t2)
        (t2 * nodeX m1 m2 t2) (nodeX m1 m2 t3) (t3 * nodeX m1 m2 t3) = D at key ⊢
  generalize circ (circ ((m2 - m1) / (t1 - m2)) ((m2 - m1) / (t2 - m2))) ((m2 - m1) / (t3 - m2)) = S at hlift ⊢
  generalize (t1 - t2) * (t2 - t3) * (t3 - t1) = V at key hV
  generalize (t1 - m2) * (t2 - m2) * (t3 - m2) = Pb at key hlift hB
  generalize (t1 - m1) * (t2 - m1) * (t3 - m1) = Pa at key hlift
  constructor
  · intro hD
    rw [hD] at key
    have : Pa - Pb = 0 := by
      rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero (show V * (Pa - Pb) = 0 by constructive_arith) with h | h
      · exact absurd h hV
      · exact h
    have : S * Pb = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · exact h
    · exact absurd h hB
  · intro hS
    rw [hS] at hlift
    have : (m2 - m1) * D = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · exact absurd h hd
    · exact h

/-! ### 3g. The Tate parameter is a p-th power -/

/-- 3g. With A = a^p, B = b^p, C = c^p: 256·Δ = ((abc)²)^p. -/
theorem frey_disc_pth_power {a b c Δ : Int} {p : Nat} (hΔ : 256 * Δ = (a ^ p * b ^ p * c ^ p) ^ 2) :
    256 * Δ = ((a * b * c) ^ 2) ^ p := by
  rw [hΔ, ← OrderedFieldFacts.mul_pow, ← OrderedFieldFacts.mul_pow, ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]

/-- Pull every factor q out of a nonzero M: M = q^k·m with q ∤ m. -/
theorem factor_out {q : Nat} (hq : 2 ≤ q) : ∀ M, M ≠ 0 → ∃ k m, M = q ^ k * m ∧ ¬ q ∣ m := by
  intro M
  induction M using WholeNumberFacts.strong_induction with
  | _ M ih =>
    intro hM
    by_cases hd : q ∣ M
    · obtain ⟨M', rfl⟩ := hd
      have hM' : M' ≠ 0 := by rintro rfl; simp at hM
      have hlt : M' < q * M' := by
        have : 1 * M' < q * M' := Nat.mul_lt_mul_of_pos_right (by constructive_linarith_cases) (by constructive_linarith_cases)
        constructive_linarith_cases
      obtain ⟨k, m, hk, hm⟩ := ih M' hlt hM'
      exact ⟨k + 1, m, by rw [hk, Nat.pow_succ]; constructive_arith, hm⟩
    · exact ⟨0, M, by simp, hd⟩

/-- A prime not dividing m does not divide m^p. -/
theorem not_dvd_pow {q m : Nat} (hq : IsPrime q) (hm : ¬ q ∣ m) : ∀ p, ¬ q ∣ m ^ p := by
  intro p
  induction p with
  | zero =>
    intro h
    rw [Nat.pow_zero] at h
    have h3 := Nat.le_of_dvd (by decide) h
    have h4 := hq.1
    constructive_linarith_cases
  | succ p ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases euclid hq h with h | h
    · exact ih h
    · exact hm h

/-- q^a ∣ q^b·m with q ∤ m forces a ≤ b. -/
theorem pow_dvd_bound {q a b m : Nat} (hq : 2 ≤ q) (hm : ¬ q ∣ m) (h : q ^ a ∣ q ^ b * m) : a ≤ b := by
  apply Decidable.byContradiction
  intro hab
  have h1 : q ^ (b + 1) ∣ q ^ b * m := Nat.dvd_trans (Nat.pow_dvd_pow q (by constructive_linarith_cases)) h
  rw [Nat.pow_succ] at h1
  exact hm (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by constructive_linarith_cases)) h1)

/-- The exact exponent of a prime in a p-th power is a multiple of p. -/
theorem exact_exponent_pth_power {q M e : Nat} (p : Nat) (hq : IsPrime q) (hM : M ≠ 0)
    (he : q ^ e ∣ M ^ p) (he1 : ¬ q ^ (e + 1) ∣ M ^ p) : p ∣ e := by
  obtain ⟨k, m, rfl, hm⟩ := factor_out hq.1 M hM
  rw [Nat.mul_pow, ← Nat.pow_mul] at he he1
  have hmp := not_dvd_pow hq hm p
  have h1 := pow_dvd_bound hq.1 hmp he
  have h2 : ¬ e + 1 ≤ k * p := fun h =>
    he1 (Nat.dvd_trans (Nat.pow_dvd_pow q h) (Nat.dvd_mul_right _ _))
  exact ⟨k, by rw [Nat.mul_comm]; constructive_linarith_cases⟩

/-- 3g bonus: for every odd prime q, the exact exponent of q in Δ is a multiple of p. -/
theorem frey_disc_valuation {a b c Δ : Int} {p : Nat}
    (hΔ : 256 * Δ = (a ^ p * b ^ p * c ^ p) ^ 2) (habc : a * b * c ≠ 0)
    {q : Nat} (hq : IsPrime q) (h2 : q ≠ 2) {e : Nat}
    (he : (q : Int) ^ e ∣ Δ) (he1 : ¬ (q : Int) ^ (e + 1) ∣ Δ) : p ∣ e := by
  have hP := frey_disc_pth_power hΔ
  have hN : 256 * Δ.natAbs = ((a * b * c).natAbs ^ 2) ^ p := by
    have := congrArg Int.natAbs hP
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : ∀ f, Nat.Coprime (q ^ f) 256 := fun f =>
    WholeNumberFacts.Coprime.pow f 8 (odd_prime_coprime_two hq h2)
  have tr : ∀ f, (q : Int) ^ f ∣ Δ ↔ q ^ f ∣ ((a * b * c).natAbs ^ 2) ^ p := by
    intro f
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, ← hN]
    constructor
    · intro h; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)
    · intro h; exact WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (hcop f) h
  have hM : (a * b * c).natAbs ^ 2 ≠ 0 := by
    have : (a * b * c).natAbs ≠ 0 := by simpa using habc
    exact Nat.pos_iff_ne_zero.mp (Nat.pow_pos (Nat.pos_of_ne_zero this))
  exact exact_exponent_pth_power p hq hM ((tr e).mp he) (fun h => he1 ((tr (e + 1)).mpr h))

/-! ## 4. Circle-operation restatement -/

/-- (y/x)^n · x^n = y^n for x ≠ 0. -/
theorem rat_div_pow {x : Moves.Fraction} (y : Moves.Fraction) (hx : x ≠ 0) (n : Nat) : (y / x) ^ n * x ^ n = y ^ n := by
  induction n with
  | zero => simp only [OrderedFieldFacts.pow_zero]; constructive_ring
  | succ n ih =>
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    have h := OrderedFieldFacts.div_mul_cancel (a := y) hx
    have e : ∀ W w X : Moves.Fraction, W * w * (X * x) = (W * X) * (w * x) := by intros; constructive_arith
    rw [e, ih, h]

/-- 4. x^n + y^n = z^n exactly when (y/x)^n = mpow (z/x − 1) n: an n-th power equals a circle n-th power. -/
theorem flt_circ (x y z : Moves.Fraction) (hx : x ≠ 0) (n : Nat) :
    x ^ n + y ^ n = z ^ n ↔ (y / x) ^ n = mpow (z / x - 1) n := by
  rw [mpow_eq]
  have hxn : x ^ n ≠ 0 := by
    induction n with
    | zero => rw [OrderedFieldFacts.pow_zero]; exact fun h => Lean.Grind.Field.zero_ne_one h.symm
    | succ n ih => rw [OrderedFieldFacts.pow_succ]; intro h; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> contradiction
  have e1 : (1 + (z / x - 1)) = z / x := by constructive_arith
  rw [e1]
  have hy := rat_div_pow y hx n
  have hz := rat_div_pow z hx n
  generalize (y / x) ^ n = u at hy ⊢
  generalize (z / x) ^ n = v at hz ⊢
  constructor
  · intro h
    have : (u - (v - 1)) * x ^ n = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · constructive_arith
    · contradiction
  · intro h; subst h; constructive_arith

/-! ## 5. Level 2 target: X0(2) has genus 0 -/

/-- μ = [SL2(Z) : Γ0(2)] = #P¹(Z/2) = 3, counted as the nonzero vectors of (Z/2)² (units of Z/2 are {1}). -/
def mu2 : Nat := ((List.range 4).filter (fun v => v ≠ 0)).length
/-- ν2 = #{x mod 2 : x² + 1 ≡ 0}. -/
def nu2 : Nat := ((List.range 2).filter (fun x => (x * x + 1) % 2 = 0)).length
/-- ν3 = #{x mod 2 : x² + x + 1 ≡ 0}. -/
def nu3 : Nat := ((List.range 2).filter (fun x => (x * x + x + 1) % 2 = 0)).length
/-- ν∞ = Σ_{d ∣ 2} φ(gcd(d, 2/d)) = number of divisors of 2 (each gcd is 1). -/
def nuInf : Nat := ((List.range 3).filter (fun d => d ≠ 0 ∧ 2 % d = 0)).length

/-- 5. μ = 3, ν2 = 1, ν3 = 0, ν∞ = 2 for Γ0(2), by computation. -/
theorem level2_counts : mu2 = 3 ∧ nu2 = 1 ∧ nu3 = 0 ∧ nuInf = 2 := by decide

/-- 5. The genus formula 12g = 12 + μ − 3ν2 − 4ν3 − 6ν∞ (cited, not proved here) gives g(X0(2)) = 0. -/
theorem genus_X0_2 (g : Int)
    (hformula : 12 * g = 12 + (mu2 : Int) - 3 * nu2 - 4 * nu3 - 6 * nuInf) : g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := level2_counts
  rw [h1, h2, h3, h4] at hformula
  constructive_linarith_cases


end FreyPieces

/-! ## Axiom check: only propext, Classical.choice, Quot.sound may appear. -/
