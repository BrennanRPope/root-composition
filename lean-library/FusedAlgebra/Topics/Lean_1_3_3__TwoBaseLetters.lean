/-
  FusedAlgebra.Topics.Lean_1_3_3__TwoBaseLetters: the plane dial d is a second base (tree 1.3.3)
  ===============================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/1__dials/1_3_3__q-deformation-dial/README.md (sections 1 to 4, and the border section).

  **The question.** Deform the whole number n to [n] = 1 + q + … + q^(n−1), the q-number. Is the plane law's second
  dial d this q? **The answer:** no. q is the line dial, q = 1 + k (`QDial.qnum_add_std`), and d is a second base.

  **The picture.** Climb from 1 by the same step again and again: multiply by 1 + x·ε, where ε·ε = k·ε − d. The running
  pair (`aggregateState` of n copies of x) is a point on a turning, growing arrow, and its slope is the plane law's
  running value (`finalize_aggregateState_replicate_add`). Write k = α + β and d = α·β. Then the arrow is a mix of two
  plain growths with bases P = 1 + x·α and Q = 1 + x·β (`aggregateState_replicate_two_bases`). One of them stands still
  exactly when d = 0 (`det_zero_iff_base_one`), and what is left is one base, the q-number
  (`aggregateState_replicate_det_zero`).

  **Letters.** A letter of weight a at the place n is q^(a·n)·v^(a+1), with v the undo of [n]. Two letters multiply to one
  letter of the joined weight and a correction, (1 − q) times the next lighter one (`letter_mul`): the correction is
  exactly the line law's cross term, since qⁿ = 1 + (q − 1)·[n]. Let q be the pair 1 + ε and the correction is −ε
  (`letter_mul_pair`), so d shows up as a plain number only when three letters meet (`letter_mul_mul_pair`).

  Known: q-numbers and their addition; the letter product (Hoffman and Ihara 2017, section 6.4, on Bradley's letters);
  (p,q)-numbers (Chakrabarti and Jagannathan 1991). Ours: reading q as the slope on the line dial and d as the second
  base. First proved here with Mathlib over the real numbers (`QDeformationDial.lean`, `TwoBaseLetters.lean` in the page's
  folder); here the letters hold in any commutative ring and the ratios in any field.
-/
import FusedAlgebra.Foundations.Lean_0_1_9__Aggregate
import FusedAlgebra.Topics.QAcross.Lean_7_4_4__QDial
import FusedAlgebra.Topics.Lean_2_2_8__ShapeDependencies

namespace TwoBaseLetters

open CircleOp CircleOp.QuadraticPair Lean.Grind QDial ShapeDependencies

/-! ## 1. Letters on the line dial -/

section Letters
variable {R : Type} [CommRing R]

/-- **A letter** of weight a at place n: q^(a·n)·v^(a+1), where v undoes the q-number [n].
    Plain words: a fraction with [n] multiplied a + 1 times below and a whole power of q above.
    Formal: the value q^(a·n)/[n]^(a+1) of the q-multiple-zeta letter with entry s = a + 1. -/
def letter (q v : R) (n a : Nat) : R := q ^ (a * n) * v ^ (a + 1)

/-- **Two letters multiply to one letter and a correction**: z_a·z_b = z_(a+b+1) + (1 − q)·z_(a+b), whenever v undoes [n].
    Plain words: q to the n is one more than (q − 1) times [n], so the heavier letter is the product plus a leftover.
    Formal: in any commutative ring with [n]·v = 1. The one fact used is qⁿ = 1 + (q − 1)·[n], the slope of [n] on the
    line dial q − 1.
    Shape: the leftover is the operation's cross term. Known as the q-shuffle letter product of Hoffman and Ihara. -/
theorem letter_mul (q v : R) (n : Nat) (hv : qnum q n * v = 1) (a b : Nat) :
    letter q v n a * letter q v n b = letter q v n (a + b + 1) + (1 - q) * letter q v n (a + b) := by
  have e1 : q ^ ((a + b + 1) * n) = q ^ (a * n) * q ^ (b * n) * (1 + (q - 1) * qnum q n) := by
    rw [qnum_lift, ← OrderedFieldFacts.pow_add, ← OrderedFieldFacts.pow_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have e2 : q ^ ((a + b) * n) = q ^ (a * n) * q ^ (b * n) := by rw [← OrderedFieldFacts.pow_add, Nat.add_mul]
  have e3 : v ^ (a + b + 1 + 1) = v ^ a * v ^ b * v * v := by
    rw [Semiring.pow_succ, Semiring.pow_succ, OrderedFieldFacts.pow_add]
  unfold letter
  rw [e1, e2, e3, Semiring.pow_succ v a, Semiring.pow_succ v b, Semiring.pow_succ v (a + b), OrderedFieldFacts.pow_add v]
  calc q ^ (a * n) * (v ^ a * v) * (q ^ (b * n) * (v ^ b * v))
      = q ^ (a * n) * q ^ (b * n) * v ^ a * v ^ b * v * v
          + (1 - q) * q ^ (a * n) * q ^ (b * n) * v ^ a * v ^ b * v * (1 - 1) := by constructive_ring
    _ = q ^ (a * n) * q ^ (b * n) * v ^ a * v ^ b * v * v
          + (1 - q) * q ^ (a * n) * q ^ (b * n) * v ^ a * v ^ b * v * (1 - qnum q n * v) := by rw [hv]
    _ = _ := by constructive_ring

/-- **With a pair for q the correction is the pair's own ε**: at q = 1 + N the leftover is −N times the lighter letter. -/
theorem letter_mul_pair (N v : R) (n : Nat) (hv : qnum (1 + N) n * v = 1) (a b : Nat) :
    letter (1 + N) v n a * letter (1 + N) v n b
      = letter (1 + N) v n (a + b + 1) - N * letter (1 + N) v n (a + b) := by
  rw [letter_mul _ _ _ hv]; constructive_ring

/-- **The second dial appears when three letters meet**: with N·N = k·N − d, the last correction is k·N − d, so d is there
    as a plain number.
    Shape: two corrections of size N land on top of each other, and N·N is where the pair folds back. -/
theorem letter_mul_mul_pair (N k d v : R) (hN : N * N = k * N - d) (n : Nat) (hv : qnum (1 + N) n * v = 1) (a b c : Nat) :
    letter (1 + N) v n a * letter (1 + N) v n b * letter (1 + N) v n c
      = letter (1 + N) v n (a + b + c + 2) - 2 * N * letter (1 + N) v n (a + b + c + 1)
        + (k * N - d) * letter (1 + N) v n (a + b + c) := by
  have h2 := letter_mul_pair N v n hv (a + b + 1) c
  have h3 := letter_mul_pair N v n hv (a + b) c
  rw [show a + b + 1 + c + 1 = a + b + c + 2 by constructive_linarith, show a + b + 1 + c = a + b + c + 1 by constructive_linarith] at h2
  rw [letter_mul_pair N v n hv a b, ← hN]
  calc (letter (1 + N) v n (a + b + 1) - N * letter (1 + N) v n (a + b)) * letter (1 + N) v n c
      = letter (1 + N) v n (a + b + 1) * letter (1 + N) v n c
          - N * (letter (1 + N) v n (a + b) * letter (1 + N) v n c) := by constructive_ring
    _ = _ := by rw [h2, h3]; constructive_ring

/-- **A shadow of a letter is a letter**: a map that keeps products and 1 carries letters to letters. Reading ε as one of
    its two values α or β is such a map, so each letter over pairs casts two plain letters, one per base. -/
theorem letter_map {S : Type} [CommRing S] (φ : R → S) (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hone : φ 1 = 1)
    (q v : R) (n a : Nat) : φ (letter q v n a) = letter (φ q) (φ v) n a := by
  have hpow : ∀ (x : R) (m : Nat), φ (x ^ m) = φ x ^ m := by
    intro x m; induction m with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero, hone]
    | succ m ih => rw [Semiring.pow_succ, Semiring.pow_succ, hmul, ih]
  unfold letter; rw [hmul, hpow, hpow]

/-- **The pair that squares to k·ε − d is there to be used**: ε = (0, 1) on dials k and d. -/
theorem epsilon_mul_self (k d : R) : mulOnDials k d ⟨0, 1⟩ ⟨0, 1⟩ = ⟨-d, k⟩ :=
  QuadraticPair.ext (by simp only [mulOnDials]; constructive_ring) (by simp only [mulOnDials]; constructive_ring)

end Letters

/-! ## 2. The same step again and again: two bases -/

section Orbit
variable {R : Type} [CommRing R]

/-- Going round m + n times is going round m times and then n: the pairs multiply. -/
theorem aggregateState_replicate_add (k d x : R) (m n : Nat) :
    aggregateState k d (List.replicate (m + n) x) =
      mulOnDials k d (aggregateState k d (List.replicate m x)) (aggregateState k d (List.replicate n x)) := by
  rw [← List.replicate_append_replicate, aggregateState_append]

/-- **One base when d = 0**: n steps of size x give the plain part 1 and the value x·[n] with q = 1 + k·x, the slope of x. -/
theorem aggregateState_replicate_det_zero (k x : R) : ∀ n : Nat,
    aggregateState k 0 (List.replicate n x) = ⟨1, x * qnum (1 + k * x) n⟩
  | 0 => QuadraticPair.ext rfl (by show (0 : R) = x * 0; constructive_ring)
  | n + 1 => by
    show mulOnDials k 0 (ofValue x) (aggregateState k 0 (List.replicate n x)) = _
    rw [aggregateState_replicate_det_zero k x n, qnum_succ]
    exact QuadraticPair.ext (by simp only [mulOnDials, ofValue]; constructive_ring)
      (by simp only [mulOnDials, ofValue]; constructive_ring)

/-- **Two bases in general**: with k = α + β and d = α·β, n steps of size x are built from Pⁿ and Qⁿ, P = 1 + x·α and
    Q = 1 + x·β: (α − β)·im = Pⁿ − Qⁿ and (α − β)·re = α·Qⁿ − β·Pⁿ.
    Plain words: one turning arrow is the difference of two plain growths.
    Formal: the pair 1 + x·ε has the two shadows P (ε ↦ α) and Q (ε ↦ β), and its powers are read off from theirs.
    Standard terms: Binet's formula; (p,q)-numbers, twin-basic numbers. -/
theorem aggregateState_replicate_two_bases (α β x : R) : ∀ n : Nat,
    (α - β) * (aggregateState (α + β) (α * β) (List.replicate n x)).im = (1 + x * α) ^ n - (1 + x * β) ^ n ∧
    (α - β) * (aggregateState (α + β) (α * β) (List.replicate n x)).re = α * (1 + x * β) ^ n - β * (1 + x * α) ^ n
  | 0 => by
    rw [Semiring.pow_zero, Semiring.pow_zero]
    exact ⟨by show (α - β) * 0 = _; constructive_ring, by show (α - β) * 1 = _; constructive_ring⟩
  | n + 1 => by
    obtain ⟨hB, hA⟩ := aggregateState_replicate_two_bases α β x n
    show (α - β) * (mulOnDials _ _ (ofValue x) (aggregateState _ _ (List.replicate n x))).im = _ ∧
      (α - β) * (mulOnDials _ _ (ofValue x) (aggregateState _ _ (List.replicate n x))).re = _
    generalize aggregateState (α + β) (α * β) (List.replicate n x) = p at hA hB
    simp only [mulOnDials, ofValue]
    rw [Semiring.pow_succ, Semiring.pow_succ]
    constructor
    · calc (α - β) * (1 * p.im + x * p.re + (α + β) * x * p.im)
          = (1 + (α + β) * x) * ((α - β) * p.im) + x * ((α - β) * p.re) := by constructive_ring
        _ = _ := by rw [hB, hA]; constructive_ring
    · calc (α - β) * (1 * p.re - α * β * x * p.im)
          = (α - β) * p.re - α * β * x * ((α - β) * p.im) := by constructive_ring
        _ = _ := by rw [hB, hA]; constructive_ring

end Orbit

section Ratios
variable {K : Type} [Field K]

/-- **Multiply pairs, and their slopes add by the plane law**: read each pair as im/re, and the product reads
    (u + v + k·u·v)/(1 − d·u·v).
    Plain words: do the division before or after multiplying the pairs; the plane law is what makes both come out the same.
    Formal: for x.re, y.re ≠ 0. When the product's plain part is 0, both sides are 0 by the convention t/0 = 0.
    Shape: two arrows from the origin, turned one onto the other; the plane law is what their slopes do. -/
theorem finalize_mulOnDials [DecidableEq K] (k d : K) {x y : QuadraticPair K} (hx : x.re ≠ 0) (hy : y.re ≠ 0) :
    finalize (mulOnDials k d x y) =
      (finalize x + finalize y + k * finalize x * finalize y) / (1 - d * finalize x * finalize y) := by
  have hxi := OrderedFieldFacts.mul_inv_cancel _ hx
  have hyi := OrderedFieldFacts.mul_inv_cancel _ hy
  have hw : x.re⁻¹ * y.re⁻¹ ≠ 0 := OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.inv_ne_zero hx) (OrderedFieldFacts.inv_ne_zero hy)
  have en : finalize x + finalize y + k * finalize x * finalize y =
      (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re⁻¹ * y.re⁻¹) := by
    simp only [finalize, OrderedFieldFacts.div_def]
    calc x.im * x.re⁻¹ + y.im * y.re⁻¹ + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹)
        = x.im * x.re⁻¹ * 1 + 1 * (y.im * y.re⁻¹) + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by constructive_ring
      _ = x.im * x.re⁻¹ * (y.re * y.re⁻¹) + (x.re * x.re⁻¹) * (y.im * y.re⁻¹)
            + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by rw [hxi, hyi]
      _ = _ := by constructive_ring
  have ed : 1 - d * finalize x * finalize y = (x.re * y.re - d * x.im * y.im) * (x.re⁻¹ * y.re⁻¹) := by
    simp only [finalize, OrderedFieldFacts.div_def]
    calc 1 - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹)
        = 1 * 1 - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by constructive_ring
      _ = (x.re * x.re⁻¹) * (y.re * y.re⁻¹) - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by rw [hxi, hyi]
      _ = _ := by constructive_ring
  rw [en, ed]
  show (x.re * y.im + x.im * y.re + k * x.im * y.im) / (x.re * y.re - d * x.im * y.im) = _
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.inv_mul_rev]
  generalize x.re⁻¹ * y.re⁻¹ = w at hw
  calc _ = (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re * y.re - d * x.im * y.im)⁻¹ * 1 := by constructive_ring
    _ = (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re * y.re - d * x.im * y.im)⁻¹ * (w * w⁻¹) := by
        rw [OrderedFieldFacts.mul_inv_cancel _ hw]
    _ = _ := by constructive_ring

/-- **The climb adds by the plane law**: after m + n equal steps the value is the plane law of the values after m and
    after n. -/
theorem finalize_aggregateState_replicate_add [DecidableEq K] (k d x : K) (m n : Nat)
    (hm : (aggregateState k d (List.replicate m x)).re ≠ 0) (hn : (aggregateState k d (List.replicate n x)).re ≠ 0) :
    finalize (aggregateState k d (List.replicate (m + n) x)) =
      (finalize (aggregateState k d (List.replicate m x)) + finalize (aggregateState k d (List.replicate n x))
        + k * finalize (aggregateState k d (List.replicate m x)) * finalize (aggregateState k d (List.replicate n x)))
      / (1 - d * finalize (aggregateState k d (List.replicate m x)) * finalize (aggregateState k d (List.replicate n x))) := by
  rw [aggregateState_replicate_add]; exact finalize_mulOnDials k d hm hn

/-- **d is zero exactly when one base stands still**: for a step x ≠ 0, α·β = 0 iff 1 + x·α = 1 or 1 + x·β = 1. -/
theorem det_zero_iff_base_one [DecidableEq K] (α β x : K) (hx : x ≠ 0) :
    α * β = 0 ↔ (1 + x * α = 1 ∨ 1 + x * β = 1) := by
  have still : ∀ γ : K, 1 + x * γ = 1 → γ = 0 := fun γ h => by
    have h0 : x * γ = 0 := by
      calc x * γ = (1 + x * γ) - 1 := by constructive_ring
        _ = 0 := by rw [h]; constructive_ring
    exact (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0).resolve_left hx
  constructor
  · intro h
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h
    · left; rw [h]; constructive_ring
    · right; rw [h]; constructive_ring
  · rintro (h | h)
    · rw [still α h]; constructive_ring
    · rw [still β h]; constructive_ring

end Ratios

/-! ## 3. Holding one base -/

section Border
variable {R : Type} [CommRing R]

/-- **The dials read off the two bases** q₁ = 1 + α and q₂ = 1 + β: k = q₁ + q₂ − 2 and d = (q₁ − 1)(q₂ − 1). -/
theorem dials_from_bases (q₁ q₂ : R) :
    disc (q₁ + q₂ - 2) ((q₁ - 1) * (q₂ - 1)) = (q₁ - q₂) * (q₁ - q₂) := by
  unfold disc; constructive_ring

/-- **Holding one base draws a line that touches the border.** Fix β; then d = β·k − β², a straight line in the (k, d)
    plane, and k² − 4d = (k − 2β)², which is 0 only where the free base meets the held one.
    Shape: every held base is a tangent line to the parabola d = k²/4. At β = −1/2 (a base of one half) it is
    4d = −2k − 1, touching at k = −1, where the border has d = 1/4. -/
theorem held_base_is_tangent (α β : R) :
    α * β = β * (α + β) - β * β ∧ disc (α + β) (α * β) = (α + β - 2 * β) * (α + β - 2 * β) := by
  unfold disc; exact ⟨by constructive_ring, by constructive_ring⟩

/-- The held base one half: 2β = −1 gives the line 4d = −2k − 1 and the gap k² − 4d = (k + 1)². -/
theorem held_half (α β : R) (h : 2 * β = -1) :
    4 * (α * β) = -(2 * (α + β)) - 1 ∧ disc (α + β) (α * β) = (α + β + 1) * (α + β + 1) := by
  have e := (held_base_is_tangent α β).2
  rw [h] at e
  refine ⟨?_, by rw [e]; constructive_ring⟩
  calc 4 * (α * β) = 2 * (α + β) * (2 * β) - (2 * β) * (2 * β) := by constructive_ring
    _ = _ := by rw [h]; constructive_ring

end Border

end TwoBaseLetters
