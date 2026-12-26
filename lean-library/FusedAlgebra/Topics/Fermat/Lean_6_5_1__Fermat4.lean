/-
  Fermat's Last Theorem for exponent 4
  ====================================

  What is proved (core Lean 4, no mathlib, no `sorry`, standard axioms only):

  * `no_x4_y4_z2` : if x and y are nonzero naturals, x⁴ + y⁴ is never a perfect square.
  * `fermat4`     : so x⁴ + y⁴ = z⁴ has no solution in nonzero naturals (z⁴ is the square of z²).
  * `fourth_power_ne_mpow_four` : the same fact said with the circle operation (called mult-add before 1.0). Since 1 + s^(◯4) = (1 + s)⁴,
    "q⁴ is the circle 4th power of s" means 1 + q⁴ = (1 + s)⁴. No nonzero fraction q and
    fraction s do this, i.e. no nonzero fractional fourth power is a circle fourth power.

  The route is Fermat's own infinite descent, by strong induction on z:

  1. If x, y share a factor d ≥ 2, divide it out: d⁴ | z² gives d² | z, and we get a smaller z.
  2. Otherwise one of x, y is odd (they are not both even); call it x.
     (x², y², z) is then a primitive Pythagorean triple, so (by `pyth_param`)
     x² = m² − n², y² = 2mn, z = m² + n² with m, n coprime.
  3. (x, n, m) is again a primitive Pythagorean triple: x = r² − s², n = 2rs, m = r² + s².
  4. Now y² = 4·m·r·s with m, r, s pairwise coprime, so each is a square
     (`sq_of_coprime_mul`, proved without prime factorization by dividing out gcd(a, c)):
     m = c², r = a², s = b².
  5. Then c² = m = r² + s² = a⁴ + b⁴ is a new solution with 0 < c ≤ m < m² + n² = z.
     A smallest solution cannot exist, so there is none.

  Parity facts come from "a square is 0 or 1 mod 4" (`sq_mod_four`); the ring arithmetic is
  done by `grind` and the linear bookkeeping by `omega`.

  LIBRARY NOTE: copied from fermat/lean/Fermat4.lean (Nov 25) as Topics/Fermat/Lean_6_5_1__Fermat4.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp

namespace Fermat4

/-- Squaring is one-to-one on the natural numbers: a² = b² gives a = b. -/
theorem sq_inj {a b : Nat} (h : a^2 = b^2) : a = b :=
  Nat.le_antisymm ((Nat.pow_le_pow_iff_left (by decide)).1 (Nat.le_of_eq h))
    ((Nat.pow_le_pow_iff_left (by decide)).1 (Nat.le_of_eq h.symm))

/-- Every square is 0 or 1 mod 4: 0 for an even number, 1 for an odd one. -/
theorem sq_mod_four (n : Nat) : (n % 2 = 0 ∧ n^2 % 4 = 0) ∨ (n % 2 = 1 ∧ n^2 % 4 = 1) := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by constructive_linarith_cases⟩
  · left; subst hk
    have : (2*k)^2 = 4*(k*k) := by constructive_ring
    exact ⟨Nat.mul_mod_right 2 k, by rw [this]; exact Nat.mul_mod_right 4 _⟩
  · right; subst hk
    have : (2*k+1)^2 = 4*(k*k+k)+1 := by constructive_ring
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_mod_self_left],
      by rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]⟩

/-- A number divides its own square. -/
theorem dvd_sq_self (n : Nat) : n ∣ n^2 := ⟨n, Nat.pow_two n⟩

/-- If a·b is a square and a, b share no factor, then a is itself a square. -/
theorem sq_of_coprime_mul {a b c : Nat} (hab : Nat.Coprime a b) (h : a * b = c^2) :
    ∃ k, a = k^2 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨a', c', hco, ha', hc'⟩ := WholeNumberFacts.exists_coprime a c
  have hg : 0 < Nat.gcd a c := WholeNumberFacts.gcd_pos_of_pos_left c ha
  generalize Nat.gcd a c = g at ha' hc' hg
  subst ha' hc'
  have h1 : a' * b = c'^2 * g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [show g * (a' * b) = a' * g * b by constructive_ring, h]; constructive_ring
  have h2 : a' ∣ g := WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (WholeNumberFacts.Coprime.pow_right 2 hco) ⟨b, h1.symm⟩
  obtain ⟨t, rfl⟩ := h2
  have ha'pos : 0 < a' := Nat.pos_of_ne_zero (by intro h0; subst h0; simp at ha)
  have hb : b = c'^2 * t := by
    apply Nat.eq_of_mul_eq_mul_left ha'pos
    rw [h1]; constructive_ring
  have ht : t = 1 := by
    have d1 : t ∣ a' * (a' * t) := ⟨a' * a', by constructive_ring⟩
    have d2 : t ∣ b := ⟨c'^2, by rw [hb]; constructive_ring⟩
    have := WholeNumberFacts.dvd_gcd d1 d2
    rw [hab.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  subst ht
  exact ⟨a', by constructive_ring⟩

/-- Primitive Pythagorean triples: a² + b² = c² with a odd and gcd(a,b) = 1 gives coprime m, n with
    a = m² − n² (written a + n² = m²), b = 2mn, c = m² + n². -/
theorem pyth_param {a b c : Nat} (h : a^2 + b^2 = c^2) (ha : a % 2 = 1) (hab : Nat.Coprime a b) :
    ∃ m n, a + n^2 = m^2 ∧ c = m^2 + n^2 ∧ b = 2*m*n ∧ Nat.Coprime m n := by
  have hb : b % 2 = 0 ∧ c % 2 = 1 := by
    have hm : (a^2 + b^2) % 4 = c^2 % 4 := by rw [h]
    rw [Nat.add_mod] at hm
    rcases sq_mod_four a with ⟨pa, h1⟩ | ⟨pa, h1⟩ <;> rcases sq_mod_four b with ⟨pb, h2⟩ | ⟨pb, h2⟩ <;>
      rcases sq_mod_four c with ⟨pc, h3⟩ | ⟨pc, h3⟩ <;> rw [h1, h2, h3] at hm <;>
      first | exact ⟨pb, pc⟩ | exact absurd hm (by decide) | (rw [pa] at ha; exact absurd ha (by decide))
  have hac : a ≤ c := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).1 (by constructive_linarith)
  obtain ⟨u, hu⟩ : ∃ u, c = a + 2*u := ⟨c/2 - a/2, by
    have hle : a/2 ≤ c/2 := Nat.div_le_div_right hac
    have e1 := Nat.sub_add_cancel hle
    have e2 := Nat.mod_add_div c 2
    have e3 := Nat.mod_add_div a 2
    rw [hb.2] at e2; rw [ha] at e3
    constructive_linarith⟩
  obtain ⟨w, hw⟩ : ∃ w, b = 2*w := ⟨b/2, by constructive_linarith_cases⟩
  subst hu hw
  have huv : u * (a + u) = w^2 := by
    have : 4 * (u * (a+u)) = 4 * w^2 := by
      have h' := h
      rw [show (a + 2*u)^2 = a^2 + 4 * (u * (a+u)) by constructive_ring,
        show (2*w)^2 = 4 * w^2 by constructive_ring] at h'
      exact (Nat.add_left_cancel h').symm
    constructive_linarith
  have hco : Nat.Coprime u (a+u) := by
    show Nat.gcd u (a+u) = 1
    have d1 : Nat.gcd u (a+u) ∣ a := by
      have := Nat.dvd_sub (WholeNumberFacts.gcd_dvd_right u (a+u)) (WholeNumberFacts.gcd_dvd_left u (a+u))
      rwa [Nat.add_sub_cancel] at this
    have d2 : Nat.gcd u (a+u) ∣ (2*w)^2 := by
      have e : (2*w)^2 = (u * (a+u)) * 4 := by rw [huv]; constructive_ring
      rw [e]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (WholeNumberFacts.gcd_dvd_left _ _) _) _
    have := WholeNumberFacts.dvd_gcd d1 d2
    rw [(WholeNumberFacts.Coprime.pow_right 2 hab).gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  obtain ⟨n, hn⟩ := sq_of_coprime_mul hco huv
  obtain ⟨m, hm⟩ := sq_of_coprime_mul (WholeNumberFacts.Coprime.symm hco) (by rw [Nat.mul_comm]; exact huv)
  refine ⟨m, n, by constructive_linarith, by constructive_linarith, ?_, ?_⟩
  · have : w = m * n := sq_inj (by rw [← huv, hm, hn]; constructive_ring)
    rw [this]; constructive_ring
  · rw [hm, hn] at hco
    exact WholeNumberFacts.Coprime.coprime_dvd_right (dvd_sq_self n)
      (WholeNumberFacts.Coprime.coprime_dvd_left (dvd_sq_self m) (WholeNumberFacts.Coprime.symm hco))

/-- One step of Fermat's descent: a coprime solution of x⁴ + y⁴ = z² (x odd, y ≠ 0) yields a
    nonzero solution a⁴ + b⁴ = c² with c < z. -/
theorem descent_step {x y z : Nat} (hx : x % 2 = 1) (hy : y ≠ 0) (hxy : Nat.Coprime x y)
    (h : x^4 + y^4 = z^2) : ∃ a b c, a ≠ 0 ∧ b ≠ 0 ∧ c < z ∧ a^4 + b^4 = c^2 := by
  have hx2 : (x^2) % 2 = 1 := by
    rcases sq_mod_four x with ⟨p, _⟩ | ⟨_, q⟩
    · rw [p] at hx; exact absurd hx (by decide)
    · rw [← Nat.mod_mod_of_dvd (x^2) (by decide : 2 ∣ 4), q]
  obtain ⟨m, n, h1, h2, h3, hmn⟩ :=
    pyth_param (a := x^2) (b := y^2) (c := z) (by rw [← h]; constructive_ring) hx2 (WholeNumberFacts.Coprime.pow 2 2 hxy)
  have hxn : Nat.Coprime x n := by
    show Nat.gcd x n = 1
    have d1 : Nat.gcd x n ∣ m^2 := by
      rw [← h1]
      exact Nat.dvd_add (Nat.dvd_trans (WholeNumberFacts.gcd_dvd_left _ _) (dvd_sq_self x))
        (Nat.dvd_trans (WholeNumberFacts.gcd_dvd_right _ _) (dvd_sq_self n))
    have := WholeNumberFacts.dvd_gcd (WholeNumberFacts.gcd_dvd_right x n) d1
    rw [(WholeNumberFacts.Coprime.pow_right 2 (WholeNumberFacts.Coprime.symm hmn)).gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one this
  obtain ⟨r, s, h4, h5, h6, hrs⟩ := pyth_param (a := x) (b := n) (c := m) h1 hx hxn
  subst h6
  have hy2 : y^2 = 4 * (m * (r * s)) := by rw [h3]; constructive_ring
  have hyev : y % 2 = 0 := by
    rcases sq_mod_four y with ⟨p, _⟩ | ⟨_, q⟩
    · exact p
    · have h4 : y^2 % 4 = 0 := by rw [hy2]; exact Nat.mul_mod_right 4 _
      rw [h4] at q; exact absurd q (by decide)
  obtain ⟨v, rfl⟩ : ∃ v, y = 2 * v := ⟨y/2, by constructive_linarith⟩
  have hv : m * (r * s) = v^2 := by
    have : 4 * (m * (r * s)) = 4 * v^2 := by rw [← hy2]; constructive_ring
    constructive_linarith_cases
  have hmrs : Nat.Coprime m (r * s) := WholeNumberFacts.Coprime.coprime_dvd_right (show r * s ∣ 2 * r * s from ⟨2, by constructive_ring⟩) hmn
  obtain ⟨c, hc⟩ := sq_of_coprime_mul hmrs hv
  obtain ⟨e, he⟩ := sq_of_coprime_mul (WholeNumberFacts.Coprime.symm hmrs) (by rw [Nat.mul_comm]; exact hv)
  obtain ⟨a, ha⟩ := sq_of_coprime_mul hrs he
  obtain ⟨b, hb⟩ := sq_of_coprime_mul (WholeNumberFacts.Coprime.symm hrs) (by rw [Nat.mul_comm]; exact he)
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; apply hy
    have : v = 0 := sq_inj (by rw [← hv]; simp)
    constructive_linarith_cases
  have hs0 : s ≠ 0 := by
    intro h0; subst h0; apply hy
    have : v = 0 := sq_inj (by rw [← hv]; simp)
    constructive_linarith_cases
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · intro h0; subst h0; simp at ha; exact hr0 ha
  · intro h0; subst h0; simp at hb; exact hs0 hb
  · have hn : 0 < (2 * r * s)^2 := Nat.pow_pos (by
      have := Nat.pos_of_ne_zero hr0; have := Nat.pos_of_ne_zero hs0
      exact Nat.mul_pos (Nat.mul_pos (by decide) ‹0 < r›) ‹0 < s›)
    have c1 : c ≤ m := by rw [hc, Nat.pow_two]; exact Nat.le_mul_self c
    have c2 : m ≤ m^2 := by rw [Nat.pow_two]; exact Nat.le_mul_self m
    constructive_linarith_cases
  · rw [← hc, h5, ha, hb]; constructive_ring

end Fermat4

open Fermat4

/-- No sum of two nonzero fourth powers is a square. -/
theorem no_x4_y4_z2 (x y z : Nat) (hx : x ≠ 0) (hy : y ≠ 0) : x^4 + y^4 ≠ z^2 := by
  induction z using WholeNumberFacts.strong_induction generalizing x y with
  | _ z ih =>
  intro h
  by_cases hco : Nat.Coprime x y
  · have hodd : x % 2 = 1 ∨ y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
      · rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · exfalso
          have h2 : 2 ∣ Nat.gcd x y :=
            WholeNumberFacts.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) (Nat.dvd_of_mod_eq_zero hy0)
          rw [hco.gcd_eq_one] at h2
          exact absurd (Nat.le_of_dvd (by decide) h2) (by decide)
        · exact Or.inr hy1
      · exact Or.inl hx1
    rcases hodd with hx1 | hy1
    · obtain ⟨a, b, c, ha, hb, hc, habc⟩ := descent_step hx1 hy hco h
      exact ih c hc a b ha hb habc
    · obtain ⟨a, b, c, ha, hb, hc, habc⟩ := descent_step hy1 hx (WholeNumberFacts.Coprime.symm hco) (by rw [← h]; constructive_ring)
      exact ih c hc a b ha hb habc
  · obtain ⟨x', y', hco', hx', hy'⟩ := WholeNumberFacts.exists_coprime x y
    have hd1 : Nat.gcd x y ≠ 1 := hco
    have hd0 : Nat.gcd x y ≠ 0 := by
      intro h0; rw [h0] at hx'; exact hx (by rw [hx', Nat.mul_zero])
    generalize Nat.gcd x y = d at hx' hy' hd1 hd0
    subst hx' hy'
    have hdz : d^2 ∣ z :=
      (WholeNumberFacts.pow_dvd_pow_iff (n := 2) (by decide)).1 ⟨x'^4 + y'^4, by rw [← h]; constructive_ring⟩
    obtain ⟨z', rfl⟩ := hdz
    have hd4 : 0 < d^4 := Nat.pow_pos (Nat.pos_of_ne_zero hd0)
    have hx'0 : x' ≠ 0 := by intro h0; subst h0; exact hx (Nat.zero_mul d)
    have hy'0 : y' ≠ 0 := by intro h0; subst h0; exact hy (Nat.zero_mul d)
    have heq : x'^4 + y'^4 = z'^2 := by
      apply Nat.eq_of_mul_eq_mul_left hd4
      rw [show d^4 * (x'^4 + y'^4) = (x' * d)^4 + (y' * d)^4 by constructive_ring, h]; constructive_ring
    have hz'0 : 0 < z' := by
      rcases Nat.eq_zero_or_pos z' with h0 | h0
      · subst h0
        have : 0 < x'^4 := Nat.pow_pos (Nat.pos_of_ne_zero hx'0)
        rw [Nat.zero_pow (by decide)] at heq; constructive_linarith_cases
      · exact h0
    have hlt : z' < d^2 * z' := by
      have : 4 ≤ d^2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (n₁ := 2) (m₁ := 2) (by constructive_linarith_cases) (by constructive_linarith_cases)
      have := Nat.mul_le_mul_right z' this
      constructive_linarith
    exact ih z' hlt x' y' hx'0 hy'0 heq

/-- Fermat's Last Theorem for exponent 4. -/
theorem fermat4 (x y z : Nat) (hx : x ≠ 0) (hy : y ≠ 0) : x^4 + y^4 ≠ z^4 := by
  intro h
  exact no_x4_y4_z2 x y (z^2) hx hy (by rw [h, ← Nat.pow_mul])



/-- Circle-operation form of FLT(4): for fractions q ≠ 0 and s, q⁴ is never the circle 4th power
    s^(◯4) = (1 + s)⁴ − 1. (Fractions here are the repo's own `Moves.Fraction`, pairs of whole numbers.) -/
theorem fourth_power_ne_mpow_four (q s : Moves.Fraction) (hq : q ≠ 0) : q^4 ≠ mpow s 4 := by
  intro h
  have hlift : 1 + q^4 = (1 + s)^4 := by rw [h]; exact slope_of_circ_power_equal_power_of_slope s 4
  generalize 1 + s = r at hlift
  -- write q = A/B and r = C/D with B, D > 0
  obtain ⟨⟨A, B, hB⟩, rfl⟩ := Moves.Fraction.exists_mk q
  obtain ⟨⟨C, D, hD⟩, rfl⟩ := Moves.Fraction.exists_mk r
  have hq' := Moves.Fraction.mk_mul_den ⟨A, B, hB⟩
  have hr' := Moves.Fraction.mk_mul_den ⟨C, D, hD⟩
  simp only at hq' hr'
  -- clear denominators
  have hR : ((B : Moves.Fraction) * D)^4 + ((A : Moves.Fraction) * D)^4 = ((C : Moves.Fraction) * B)^4 := by
    rw [← hq', ← hr']
    calc _ = ((B : Moves.Fraction) * D)^4 * (1 + (Moves.Fraction.mk ⟨A, B, hB⟩)^4) := by constructive_ring
      _ = ((B : Moves.Fraction) * D)^4 * (Moves.Fraction.mk ⟨C, D, hD⟩)^4 := by rw [hlift]
      _ = _ := by constructive_ring
  have hA0 : A ≠ 0 := by
    intro e; apply hq; subst e
    exact Moves.Fraction.mk_eq_mk.mpr (show (0 : Int) * 1 = 0 * B by constructive_ring)
  -- move to the integers
  have hI : (B * D)^4 + (A * D)^4 = (C * B)^4 := by
    apply Moves.Fraction.intCast_inj
    rw [OrderedFieldFacts.intCast_add, Moves.Fraction.intCast_pow, Moves.Fraction.intCast_pow, Moves.Fraction.intCast_pow,
      OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul]
    exact hR
  -- and to the naturals, through absolute values
  have h4 (t : Int) : (t.natAbs : Int)^4 = t^4 := by
    have := Int.natAbs_pow_two t
    calc (t.natAbs : Int)^4 = ((t.natAbs : Int)^2)^2 := by constructive_ring
      _ = (t^2)^2 := by rw [this]
      _ = t^4 := by constructive_ring
  have hN : ((B * D).natAbs)^4 + ((A * D).natAbs)^4 = ((C * B).natAbs)^4 := by
    apply Int.ofNat_inj.1
    simp only [Int.natCast_add, Int.natCast_pow]
    rw [h4, h4, h4]; exact hI
  have hBD : (B * D).natAbs ≠ 0 := fun e => Int.ne_of_gt (Int.mul_pos hB hD) (Int.natAbs_eq_zero.1 e)
  have hAD : (A * D).natAbs ≠ 0 := fun e =>
    ((Int.mul_eq_zero.1 (Int.natAbs_eq_zero.1 e)).elim hA0 (Int.ne_of_gt hD))
  exact fermat4 _ _ _ hBD hAD hN


