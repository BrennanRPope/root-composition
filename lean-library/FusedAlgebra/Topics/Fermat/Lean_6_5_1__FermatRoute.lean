-- Name note (Dec 8, 2026 review): NoFreyCurve is defined as Fermat's Last Theorem for normalised integer triples;
--  no elliptic curve appears in its definition, so flt_of_no_frey_curve is the reduction lemma, not a statement
--  about Frey curves.
/-
  FermatRoute: Fermat's Last Theorem reduced to its prime-exponent case (NoFreyCurve), which holds the
  deep step (modularity, Ribet, Mazur), not proved here.

  This file joins the three proof files:
    Lean_6_5_1__Fermat4.lean     exponent 4 (Fermat's descent)            fully proved
    Lean_6_5_1__Fermat3.lean     exponent 3 (Euler's descent in ℤ[ω])     fully proved
    Lean_6_5_1__FreyPieces.lean  reductions, normalization, the Frey curve fully proved

  What it proves:
    • `flt_of_prime_case`: if FLT holds for every prime p ≥ 5, it holds for every n ≥ 3.
    • `flt_of_no_frey_curve`: FLT for every n ≥ 3 follows from ONE statement, `NoFreyCurve`:
      no coprime solution a^p + b^p = c^p (p ≥ 5 prime, abc ≠ 0) exists in the
      normalized shape a ≡ 3 (mod 4), b even, 32 ∣ b^p. That is exactly the shape in which
      the Frey curve y² = x(x − a^p)(x + b^p) is semistable (FreyPieces 3e) with discriminant
      a p-th power up to 2^8 (3g).

  What is NOT proved here: `NoFreyCurve` itself. It is the content of Wiles and Taylor–Wiles
  (semistable curves are modular), Mazur (the mod-p picture is irreducible) and Ribet (level
  lowering to N = 2), finished by the genus-0 count of X0(2) (FreyPieces 5). It stays an
  explicit hypothesis, never an axiom and never `sorry`.

  LIBRARY NOTE: copied from fermat/lean/FermatRoute.lean (Nov 25) as Topics/Fermat/Lean_6_5_1__FermatRoute.
-/
import FusedAlgebra.Topics.Fermat.Lean_6_5_1__Fermat3
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Topics.Fermat.Lean_6_5_1__Fermat4
import FusedAlgebra.Topics.Fermat.Lean_6_5_1__FreyPieces
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

open CircleOp
open CircleOp.Cube (IsPrime)
open FreyPieces

namespace FermatRoute

/-- FLT for every n ≥ 3 follows from the prime case p ≥ 5 alone (n = 3 and n = 4 are proved). -/
theorem flt_of_prime_case (hp : ∀ p, IsPrime p → 5 ≤ p → FLT p) : ∀ n, 3 ≤ n → FLT n :=
  flt_reduction_frey fermat4 Fermat3.flt3_nat hp

/-- A prime dividing x^n divides x (Int). -/
theorem prime_dvd_of_dvd_pow {q : Nat} (hq : IsPrime q) {x : Int} :
    ∀ {n : Nat}, (q : Int) ∣ x ^ n → (q : Int) ∣ x
  | 0, h => by
      exfalso
      rw [Int.pow_zero, Int.ofNat_dvd_left] at h
      have := Nat.le_of_dvd (by decide) h
      have := hq.1; simp at *; constructive_linarith
  | n + 1, h => by
      rw [Int.pow_succ] at h
      rcases euclid_int hq h with h1 | h1
      · exact prime_dvd_of_dvd_pow hq h1
      · exact h1

/-- Two nonzero Ints with no common prime factor are coprime. -/
theorem gcd_one_of_no_prime {a c : Int} (ha : a ≠ 0)
    (H : ∀ q, IsPrime q → (q : Int) ∣ a → (q : Int) ∣ c → False) : Int.gcd a c = 1 := by
  have hpos : 0 < Int.gcd a c := WholeNumberFacts.Int.gcd_pos_of_ne_zero_left c ha
  by_cases h1 : Int.gcd a c = 1
  · exact h1
  · obtain ⟨q, hq, hqd⟩ := Moves.ProofGolf.yield_prime_factor (N := Int.gcd a c) (by constructive_linarith_cases)
    exfalso
    apply H q hq
    · exact Int.ofNat_dvd_left.mpr (Nat.dvd_trans hqd (WholeNumberFacts.gcd_dvd_left _ _))
    · exact Int.ofNat_dvd_left.mpr (Nat.dvd_trans hqd (WholeNumberFacts.gcd_dvd_right _ _))

/-- x divides x^p for p ≥ 1. -/
theorem dvd_self_pow (x : Int) {p : Nat} (hp : 1 ≤ p) : x ∣ x ^ p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by constructive_linarith⟩
  rw [Int.pow_succ]; exact Int.dvd_mul_left _ _

/-- In a solution a^p + b^p = c^p with gcd(a, b) = 1, also gcd(a, c) = 1. -/
theorem cop_left {p : Nat} {a b c : Int} (ha : a ≠ 0) (hcop : Int.gcd a b = 1)
    (h : a ^ p + b ^ p = c ^ p) (hp : 1 ≤ p) : Int.gcd a c = 1 := by
  apply gcd_one_of_no_prime ha
  intro q hq hqa hqc
  have hb : (q : Int) ∣ b ^ p := by
    have : b ^ p = c ^ p - a ^ p := by constructive_linarith
    rw [this]
    exact Int.dvd_sub (Int.dvd_trans hqc (dvd_self_pow c hp))
      (Int.dvd_trans hqa (dvd_self_pow a hp))
  have hqb := prime_dvd_of_dvd_pow hq hb
  have : q ∣ Int.gcd a b := WholeNumberFacts.dvd_gcd (Int.ofNat_dvd_left.mp hqa) (Int.ofNat_dvd_left.mp hqb)
  rw [hcop] at this
  have := Nat.le_of_dvd (by decide) this
  have := hq.1; constructive_linarith

/-- Int.gcd only sees absolute values. -/
theorem gcd_natAbs_congr {a b a' b' : Int} (ha : a'.natAbs = a.natAbs) (hb : b'.natAbs = b.natAbs) :
    Int.gcd a' b' = Int.gcd a b := by
  show Nat.gcd a'.natAbs b'.natAbs = Nat.gcd a.natAbs b.natAbs
  rw [ha, hb]

/-- 2d, with coprimality kept: re-signing keeps |a'| = |o1|, |b'| = |e|. -/
theorem normalize_core' {p : Nat} (hp : p % 2 = 1) {o1 e o2 : Int}
    (h1 : o1 % 2 = 1) (he : e % 2 = 0) (h : o1 ^ p + e ^ p + o2 ^ p = 0) :
    ∃ a' b' c' : Int, a' ^ p + b' ^ p = c' ^ p ∧ a' % 4 = 3 ∧ b' % 2 = 0
      ∧ (a' * b' * c').natAbs = (o1 * e * o2).natAbs
      ∧ a'.natAbs = o1.natAbs ∧ b'.natAbs = e.natAbs := by
  rcases WholeNumberFacts.Int.emod_four_of_odd h1 with h4 | h4
  · refine ⟨o1, e, -o2, ?_, h4, he, ?_, rfl, rfl⟩
    · rw [neg_pow_of_odd hp]; constructive_linarith
    · simp [Int.natAbs_mul, Int.natAbs_neg]
  · refine ⟨-o1, -e, o2, ?_, WholeNumberFacts.Int.neg_emod_four_of_emod_four_eq_one h4,
      WholeNumberFacts.Int.neg_emod_two_of_emod_two_eq_zero he, ?_, Int.natAbs_neg o1, Int.natAbs_neg e⟩
    · rw [neg_pow_of_odd hp, neg_pow_of_odd hp]; constructive_linarith
    · simp [Int.natAbs_mul, Int.natAbs_neg]

/-- Frey normalization keeping gcd(a', b') = 1: the input the Frey curve needs. -/
theorem frey_normalize_cop {p : Nat} (hp : p % 2 = 1) (h5 : 5 ≤ p) {a b c : Int}
    (hcop : Int.gcd a b = 1) (habc : a * b * c ≠ 0) (h : a ^ p + b ^ p = c ^ p) :
    ∃ a' b' c' : Int, a' ^ p + b' ^ p = c' ^ p ∧ a' % 4 = 3 ∧ b' % 2 = 0
      ∧ Int.gcd a' b' = 1 ∧ a' * b' * c' ≠ 0 ∧ (32 : Int) ∣ b' ^ p := by
  have hp1 : 1 ≤ p := by constructive_linarith
  have ha0 : a ≠ 0 := fun e => habc (by rw [e]; simp)
  have hb0 : b ≠ 0 := fun e => habc (by rw [e]; simp)
  have hac : Int.gcd a c = 1 := cop_left ha0 hcop h hp1
  have hbc : Int.gcd b c = 1 :=
    cop_left hb0 (by rw [WholeNumberFacts.Int.gcd_comm]; exact hcop) (by constructive_linarith) hp1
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
      ∧ (a' * b' * c').natAbs = (a * b * c).natAbs ∧ Int.gcd a' b' = 1 by
    obtain ⟨a', b', c', h1, h2, h3, h4, hg⟩ := H
    refine ⟨a', b', c', h1, h2, h3, hg, ?_, two_pow_dvd h5 h3⟩
    intro h0
    rw [h0] at h4
    exact habc (Int.natAbs_eq_zero.mp h4.symm)
  rcases (show (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0)
      ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) by
        rcases WholeNumberFacts.Int.emod_two_eq a with x | x <;> rcases WholeNumberFacts.Int.emod_two_eq b with y | y <;>
          rcases WholeNumberFacts.Int.emod_two_eq c with z | z <;> rw [x, y, z] at hm ⊢ <;>
          first | decide | exact absurd hm (by decide) | exact absurd ⟨x, y⟩ hnot) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨a', b', c', e1, e2, e3, e4, e5, e6⟩ :=
      normalize_core' hp h2 h1 (o2 := -c) (by rw [hnc]; constructive_linarith)
    refine ⟨a', b', c', e1, e2, e3, ?_, ?_⟩
    · rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]; constructive_ring
    · rw [gcd_natAbs_congr e5 e6, WholeNumberFacts.Int.gcd_comm]; exact hcop
  · obtain ⟨a', b', c', e1, e2, e3, e4, e5, e6⟩ :=
      normalize_core' hp h1 h2 (o2 := -c) (by rw [hnc]; constructive_linarith)
    refine ⟨a', b', c', e1, e2, e3, ?_, ?_⟩
    · rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]
    · rw [gcd_natAbs_congr e5 e6]; exact hcop
  · obtain ⟨a', b', c', e1, e2, e3, e4, e5, e6⟩ :=
      normalize_core' hp h1 (WholeNumberFacts.Int.neg_emod_two_of_emod_two_eq_zero h3) (o2 := b) (by rw [hnc]; constructive_linarith)
    refine ⟨a', b', c', e1, e2, e3, ?_, ?_⟩
    · rw [e4]; simp [Int.natAbs_mul, Int.natAbs_neg]; constructive_ring
    · rw [gcd_natAbs_congr e5 (e6.trans (Int.natAbs_neg c))]; exact hac

/-- The one deep statement: no normalized coprime Fermat solution for a prime p ≥ 5
    (equivalently, the semistable Frey curve with these numbers cannot exist). -/
def NoFreyCurve : Prop :=
  ∀ (p : Nat), IsPrime p → 5 ≤ p → ∀ a b c : Int,
    Int.gcd a b = 1 → a * b * c ≠ 0 → a % 4 = 3 → b % 2 = 0 → (32 : Int) ∣ b ^ p →
    a ^ p + b ^ p ≠ c ^ p

/-- Fermat's Last Theorem for every n ≥ 3, given only `NoFreyCurve`. -/
theorem flt_of_no_frey_curve (H : NoFreyCurve) : ∀ n, 3 ≤ n → FLT n := by
  apply flt_of_prime_case
  intro p hp h5
  apply flt_of_coprime (by constructive_linarith)
  intro x y z hx hy hcop hxyz
  have hodd : p % 2 = 1 := prime_ne_two_odd hp (by constructive_linarith)
  have hI : (x : Int) ^ p + (y : Int) ^ p = (z : Int) ^ p := by exact_mod_cast hxyz
  have hg : Int.gcd (x : Int) (y : Int) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hz : (z : Int) ≠ 0 := by
    intro e
    have hz0 : z = 0 := by exact_mod_cast e
    subst hz0
    rw [Nat.zero_pow (by constructive_linarith)] at hxyz
    have : x ^ p = 0 := by constructive_linarith
    exact absurd this (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (Nat.pos_of_ne_zero hx)))
  have habc : (x : Int) * (y : Int) * (z : Int) ≠ 0 := by
    have hx' : (x : Int) ≠ 0 := by exact_mod_cast hx
    have hy' : (y : Int) ≠ 0 := by exact_mod_cast hy
    exact Int.mul_ne_zero (Int.mul_ne_zero hx' hy') hz
  obtain ⟨a', b', c', he, ha4, hb2, hg', hne, h32⟩ := frey_normalize_cop hodd h5 hg habc hI
  exact H p hp h5 a' b' c' hg' hne ha4 hb2 h32 he

/-- **Signs don't matter for an odd power**: Fermat's statement for n over the whole numbers gives it over the integers,
    in its even-handed form xⁿ + yⁿ + zⁿ ≠ 0.
    Plain words: of three numbers that aren't zero, two share a sign; put those two on one side and take sizes.
    Formal: for n odd, FLT n implies x ^ n + y ^ n + z ^ n ≠ 0 for nonzero x, y, z : ℤ.
    Shape: turning the line over (x ↦ −x) turns the odd power curve onto itself. -/
theorem flt_int_of_odd {n : Nat} (hn : n % 2 = 1) (H : FLT n) {x y z : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ n + y ^ n + z ^ n ≠ 0 := by
  -- the case where the first two share a sign, stated for any three numbers so it serves all three pairs
  have pair : ∀ {u v w : Int}, u ≠ 0 → v ≠ 0 → (0 ≤ u ∧ 0 ≤ v ∨ u ≤ 0 ∧ v ≤ 0) → u ^ n + v ^ n + w ^ n ≠ 0 := by
    intro u v w hu hv hs h
    refine H u.natAbs v.natAbs w.natAbs (Int.natAbs_ne_zero.mpr hu) (Int.natAbs_ne_zero.mpr hv) ?_
    have e : u ^ n + v ^ n = -(w ^ n) := OrderedFieldFacts.eq_neg_of_add_eq_zero h
    have down : ∀ {t : Int}, t ≤ 0 → t ^ n ≤ 0 := fun {t} ht => by
      have : 0 ≤ (-t) ^ n := Int.pow_nonneg (Int.neg_nonneg_of_nonpos ht)
      rw [neg_pow_of_odd hn] at this
      constructive_linarith
    rw [← Int.natAbs_pow, ← Int.natAbs_pow, ← Int.natAbs_pow, ← Int.natAbs_neg (w ^ n), ← e]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Int.natAbs_add_of_nonneg (Int.pow_nonneg h1) (Int.pow_nonneg h2)).symm
    · exact (Int.natAbs_add_of_nonpos (down h1) (down h2)).symm
  intro h
  rcases Int.le_total 0 x with sx | sx <;> rcases Int.le_total 0 y with sy | sy <;> rcases Int.le_total 0 z with sz | sz
  · exact pair hx hy (.inl ⟨sx, sy⟩) h
  · exact pair hx hy (.inl ⟨sx, sy⟩) h
  · exact pair (w := y) hx hz (.inl ⟨sx, sz⟩) (by rw [← h]; constructive_ring)
  · exact pair (w := x) hy hz (.inr ⟨sy, sz⟩) (by rw [← h]; constructive_ring)
  · exact pair (w := x) hy hz (.inl ⟨sy, sz⟩) (by rw [← h]; constructive_ring)
  · exact pair (w := y) hx hz (.inr ⟨sx, sz⟩) (by rw [← h]; constructive_ring)
  · exact pair hx hy (.inr ⟨sx, sy⟩) h
  · exact pair hx hy (.inr ⟨sx, sy⟩) h

/-- **Nothing is lost in the reduction**: Fermat's Last Theorem gives `NoFreyCurve` back, so the two say the same thing.
    Plain words: the special triple the Frey curve is built from is one of the triples Fermat rules out.
    Formal: (∀ n ≥ 3, FLT n) → NoFreyCurve; with `flt_of_no_frey_curve` this is an equivalence. It proves neither side.
    First stated with Mathlib (`FermatRoute.noFreyCurve_of_flt` in lean-library-mathlib). -/
theorem no_frey_curve_of_flt (H : ∀ n, 3 ≤ n → FLT n) : NoFreyCurve := by
  intro p hp h5 a b c _ habc _ _ _ h
  have hodd : p % 2 = 1 := prime_ne_two_odd hp (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h5))
  have ha : a ≠ 0 := fun e => habc (by rw [e, Int.zero_mul, Int.zero_mul])
  have hb : b ≠ 0 := fun e => habc (by rw [e, Int.mul_zero, Int.zero_mul])
  have hc : c ≠ 0 := fun e => habc (by rw [e, Int.mul_zero])
  refine flt_int_of_odd hodd (H p (Nat.le_trans (by decide) h5)) ha hb (Int.neg_ne_zero.mpr hc) ?_
  rw [neg_pow_of_odd hodd, h]; constructive_ring

end FermatRoute

