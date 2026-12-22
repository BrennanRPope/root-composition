/-
  FusedAlgebra.Topics.Lean_7_1_1__SquareRootOfMinusOne: when a clock of prime size has a quarter turn (tree 7.1.1)
  ===============================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/7__pure-math/7_1_1__abstract-algebra/.

  **The question.** On dial k the element a has slope 1 + k·a. Read a on its own dial, k = a, and the slope is 1 + a².
  Slope 0 (the wall) then means a² = −1: multiplying by a twice turns every number round to its negative, so a is a
  quarter turn. Which clocks of prime size p have one?

  **The answer.** Exactly those where p does not leave 3 on division by 4 (`exists_slope_wall_iff`). The page checked
  p = 3, 5, 7, 11, 13 one at a time (`slope_walls_mod5` and its neighbours); this covers every prime at once.

  **The picture.** The numbers 1, 2, …, p − 1 round the clock pair off across the middle: q − j sits opposite j + 1,
  where q = p − 1, and mod p it is −(j + 1). So the product of all of them, q!, is the product of the first j squared,
  up to one sign per pair (`factorial_folds`). Wilson's theorem says q! is −1. Fold exactly in half and the sign is +1
  when the half is even, which is when p = 4n + 1, and (2n)! is the quarter turn. When p = 4n + 3, a quarter turn done
  p − 1 = 2(2n + 1) times would be −1, while little Fermat says it is 1.

  Known: Euler's criterion for −1, also called the first supplement to quadratic reciprocity; the proof by Wilson's
  theorem is Lagrange's (1773). Mathlib: `ZMod.exists_sq_eq_neg_one_iff`. Ours: reading it as the slope wall of an
  element on its own dial. First proved here with Mathlib (`AbstractAlgebra.exists_slope_wall_iff` in lean-library-mathlib).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3_2__GolfWilson
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace AbstractAlgebra

open CircleOp CircleOp.Cube Moves

/-- **Folding the clock**: q! ≡ (q − j)! · (−1)^j · j! mod p, with q = p − 1.
    Plain words: peel the top j numbers off the product; each one is minus its partner at the bottom of the clock.
    Formal: induction on j; the next factor q − j is −(j + 1) mod q + 1.
    Shape: fold the row 1, 2, …, q over on itself, one pair at a time. -/
theorem factorial_folds (q : Nat) : ∀ j, j ≤ q →
    MEq (q + 1) (fact q) (fact (q - j) * ((-1) ^ j * fact j))
  | 0, _ => ⟨0, by
      show (fact q : Int) - fact q * ((-1) ^ 0 * 1) = _
      rw [Int.pow_zero]; constructive_ring⟩
  | j + 1, hj => by
    obtain ⟨m, hm⟩ : ∃ m, q = m + (j + 1) := ⟨q - (j + 1), (Nat.sub_add_cancel hj).symm⟩
    refine (factorial_folds q j (Nat.le_of_succ_le hj)).trans ?_
    have e1 : q - j = m + 1 := by rw [hm, ← Nat.add_assoc, Nat.add_right_comm, Nat.add_sub_cancel]
    have e2 : q - (j + 1) = m := by rw [hm, Nat.add_sub_cancel]
    rw [e1, e2]
    refine ⟨fact m * ((-1) ^ j * fact j), ?_⟩
    rw [show fact (m + 1) = (m + 1) * fact m from rfl, show fact (j + 1) = (j + 1) * fact j from rfl, Int.pow_succ, hm]
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    constructive_ring

/-- A prime that does not leave 3 on division by 4 is one more than twice an even number, or it is 2. -/
theorem prime_eq_two_or_four_mul_add_one {p : Nat} (hp : IsPrime p) (h : p % 4 ≠ 3) : p = 2 ∨ ∃ n, p = 2 * (2 * n) + 1 := by
  have hdiv : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  have hr : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have even : ∀ r, p = 4 * (p / 4) + 2 * r → p = 2 := fun r e =>
    match hp.2 2 ⟨2 * (p / 4) + r, by rw [Nat.mul_add, ← Nat.mul_assoc]; exact e⟩ with
    | .inl h2 => absurd h2 (by decide)
    | .inr h2 => h2.symm
  match hm : p % 4, hr with
  | 0, _ => exact .inl (even 0 (by rw [hm] at hdiv; exact hdiv))
  | 1, _ => exact .inr ⟨p / 4, by rw [hm] at hdiv; rw [← Nat.mul_assoc]; exact hdiv⟩
  | 2, _ => exact .inl (even 1 (by rw [hm] at hdiv; exact hdiv))
  | 3, _ => exact absurd hm h

/-- **Which prime clocks have a quarter turn**: some a has slope 1 + a·a ≡ 0 mod p, read on its own dial, exactly when
    p does not leave 3 on division by 4.
    Plain words: on a clock with p hours, p prime, there is a number whose square is −1 when p is 2 or one more than a
    multiple of 4, and there is none when p is three more than a multiple of 4.
    Formal: for p prime, (∃ a : ℤ, 1 + a·a ≡ 0 (mod p)) ↔ p mod 4 ≠ 3.
    Shape: (2n)! is the quarter turn on a clock of 4n + 1, found by folding the clock in half.
    Also called Euler's criterion for −1, the first supplement to quadratic reciprocity
    (Mathlib `ZMod.exists_sq_eq_neg_one_iff`). -/
theorem exists_slope_wall_iff {p : Nat} (hp : IsPrime p) :
    (∃ a : Int, MEq p (view_as_affine_map a a).slope 0) ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨a, c, hc⟩ h3
    -- p = 2(2n + 1) + 1, and a² ≡ −1, so a^(p − 1) ≡ (−1)^(2n + 1) = −1; little Fermat makes it 1, so p divides 2.
    obtain ⟨n, hn⟩ : ∃ n, p = 2 * (2 * n + 1) + 1 := ⟨p / 4, by
      have := (Nat.div_add_mod p 4).symm; rw [h3] at this
      rw [Nat.mul_add, ← Nat.mul_assoc]; exact this⟩
    have hsq : MEq p (a * a) (-1) := ⟨c, by
      rw [← hc, slope_view_as_affine_map]; constructive_ring⟩
    have hodd : ∀ m : Nat, MEq p ((a * a) ^ m) ((-1) ^ m) := by
      intro m; induction m with
      | zero => rw [Int.pow_zero, Int.pow_zero]; exact MEq.refl _ _
      | succ m ih => rw [Int.pow_succ, Int.pow_succ]; exact ih.mul hsq
    have hb : ¬ p ∣ a.natAbs := fun hd => by
      have h0 : MEq p (a * a) 0 := MEq.zero_of_dvd (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hd))
      obtain ⟨d, hd⟩ := hsq.symm.trans h0
      exact absurd (Nat.dvd_one.mp (Int.ofNat_dvd.mp (show (p : Int) ∣ ((1 : Nat) : Int) from
        ⟨-d, by rw [Int.mul_neg, ← hd]; decide⟩))) (Nat.ne_of_gt hp.1)
    have hf := fermat_unit hp a.natAbs hb
    rw [show p - 1 = 2 * (2 * n + 1) by rw [hn, Nat.add_sub_cancel], Int.pow_mul,
      show (a.natAbs : Int) ^ 2 = a * a by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; exact Int.natAbs_mul_self] at hf
    have hneg : ((-1 : Int)) ^ (2 * n + 1) = -1 := by
      rw [Int.pow_succ, Int.pow_mul, show ((-1 : Int)) ^ 2 = 1 from rfl, Int.one_pow]; decide
    have h2 := (hodd (2 * n + 1)).symm.trans hf
    rw [hneg] at h2
    obtain ⟨d, hd⟩ := h2
    have h2' : p ∣ 2 := Int.ofNat_dvd.mp (show (p : Int) ∣ ((2 : Nat) : Int) from ⟨-d, by rw [Int.mul_neg, ← hd]; decide⟩)
    have hle := Nat.le_of_dvd (by decide) h2'
    rw [Nat.le_antisymm hle hp.1] at h3; exact absurd h3 (by decide)
  · intro h
    rcases prime_eq_two_or_four_mul_add_one hp h with rfl | ⟨n, rfl⟩
    · exact ⟨1, 1, by decide⟩
    · refine ⟨fact (2 * n), ?_⟩
      have hw := Moves.ProofGolf.Wilson.wilson_in_moves hp
      have hf := factorial_folds (2 * (2 * n)) (2 * n) (Nat.le_mul_of_pos_left _ (by decide))
      rw [show 2 * (2 * n) - 2 * n = 2 * n by rw [Nat.two_mul (2 * n), Nat.add_sub_cancel]] at hf
      have hs : ((-1 : Int)) ^ (2 * n) = 1 := by rw [Int.pow_mul]; exact Int.one_pow
      rw [hs, Int.one_mul] at hf
      obtain ⟨c, hc⟩ := hf.symm.trans hw
      exact ⟨c, by rw [← hc, slope_view_as_affine_map]; constructive_ring⟩

end AbstractAlgebra
