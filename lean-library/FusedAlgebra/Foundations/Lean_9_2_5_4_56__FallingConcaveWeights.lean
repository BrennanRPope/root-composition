/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_56__FallingConcaveWeights: falling, concave weights total zero only on the circle
  (tree 9.2.5.4.56)
  =====================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_56__falling-concave-weights/README.md.

  Take an arrow w and its undoing v (w·v = 1), turn both 0, 1, 2, … times, and weigh the turns by h 0, h 1, h 2, …:
  h 0 + Σ h j·(wʲ + vʲ). On the unit circle this is the weighted total of shadows of page 9.2.5.4.55. If the weights fall to 0
  and bend down, the total is zero only when w is on the unit circle. Three exact steps: sum by parts once, so only the
  falls of the weights are left; read the falls, which rise, as a stack of boxes; compare the stack with its reverse, whose
  squared length is smaller by a sum of things that are not negative.

  This is the whole-step form of the fact that the Lee–Yang curves (1 − xᵖ)ᵃ with p ≥ 1 and 0 < a ≤ 1 have a cosine area with
  only real zeros. The cited theorem is the curve form; shrinking the
  steps is by hand on the page, not in this file.

  Known: Pólya 1918 (the theorem for curves), Eneström 1893 and Kakeya 1912 (rising coefficients), Schur and Cohn (the
  reduction by one step).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_55__FallingConvexWeights
import FusedAlgebra.Topics.Lean_7_2_12__ChebyshevFromTheCircle
import FusedAlgebra.Topics.Lean_2_2_4__CompoundingLimit

namespace Moves.Limits.FallingConcaveWeights

open Lean.Grind CircleOp CircleOp.E Moves.Limits.FallingConvexWeights
open ComplexNumber (squaredNorm)

attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-! ## 1. Stacks of boxes

Weights that rise with the turn are a stack of boxes: box i has height d i ≥ 0 and covers the turns i, i + 1, …, N − 1. -/

/-- **A stack of boxes on a turning arrow**: box i gives height d i to every turn from i up to N − 1. With g j = d 0 + … + d j
    this is Σ_{j<N} g j·wʲ (`boxStack_eq_rsum`). Standard term: a polynomial written by the increments of its coefficients. -/
def boxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) : ComplexNumber R :=
  rsum (fun i => ComplexNumber.ofReal (d i) * (w ^ i * arrowSum w (N - i))) N
/-- **The same boxes pushed to the other end**: box i covers the turns 0, 1, …, N − 1 − i, so the weights fall with the turn.
    Standard term: the reciprocal polynomial, coefficients in reverse order. -/
def reversedBoxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) : ComplexNumber R :=
  rsum (fun i => ComplexNumber.ofReal (d i) * arrowSum w (N - i)) N

/-- **How far two boxes reach past their own arrows**: |S m|²·(|w|²ⁿ − 1) + |S n|²·(|w|²ᵐ − 1), with S n the first n arrows laid
    end to end. Not negative once |w| ≥ 1. -/
def boxExcess (w : ComplexNumber R) (m n : Nat) : R :=
  squaredNorm (arrowSum w m) * (squaredNorm w ^ n - 1) + squaredNorm (arrowSum w n) * (squaredNorm w ^ m - 1)

/-- n turns are 1 plus (w − 1) times the first n arrows laid end to end. -/
theorem pow_eq_one_add_sub_one_mul_arrowSum (w : ComplexNumber R) (n : Nat) : w ^ n = 1 + (w - 1) * arrowSum w n := by
  have g := rsum_geometric w n
  calc w ^ n = 1 - (1 - w ^ n) := by constructive_ring
    _ = 1 - (1 - w) * arrowSum w n := by rw [← g]; rfl
    _ = _ := by constructive_ring

/-- Lay m + n arrows: the first m, then the first n turned m times. -/
theorem arrowSum_add (w : ComplexNumber R) (m n : Nat) : arrowSum w (m + n) = arrowSum w m + w ^ m * arrowSum w n := by
  show rsum _ (m + n) = _ + _ * rsum _ n
  rw [rsum_cut, ← rsum_mul]
  exact congrArg (arrowSum w m + ·) (rsum_congr n fun j _ => Semiring.pow_add w m j)

/-- **Two boxes.** Plain words: lay m + n arrows. Lay the first n, once turned m times and once not; the turned one sticks out
    along the m + n arrows by a sum of squares. Formal: 2·Re(S̄(m+n)·(wᵐ − 1)·S n) = |S m|²·(|w|²ⁿ − 1) + |S n|²·(|w|²ᵐ − 1).
    Shape: cut the m + n arrows after m, or after n; each cut leaves one cross term, and the two cancel. -/
theorem two_mul_re_conjugate_arrowSum_add_mul_eq_boxExcess (w : ComplexNumber R) (m n : Nat) :
    2 * (ComplexNumber.conjugate (arrowSum w (m + n)) * ((w ^ m - 1) * arrowSum w n)).re
      = boxExcess w m n := by
  unfold boxExcess
  rw [← ComplexNumber.squaredNorm_pow, ← ComplexNumber.squaredNorm_pow, arrowSum_add, pow_eq_one_add_sub_one_mul_arrowSum w m, pow_eq_one_add_sub_one_mul_arrowSum w n]
  generalize arrowSum w m = a; generalize arrowSum w n = b; generalize w - 1 = c
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [ComplexNumber.conjugate, squaredNorm, ComplexNumber.re_add, ComplexNumber.im_add, ComplexNumber.re_sub, ComplexNumber.im_sub,
    ComplexNumber.re_mul, ComplexNumber.im_mul, ComplexNumber.re_one, ComplexNumber.im_one]
  constructive_ring

/-- Take the bottom box off: what is left is the shorter stack, turned once. -/
theorem boxStack_succ (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    boxStack w d (N + 1) = ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + w * boxStack w (fun i => d (i + 1)) N := by
  show rsum _ (N + 1) = _ + w * rsum _ N
  rw [rsum_shift, ← rsum_mul]
  congr 1
  · show _ * (w ^ 0 * _) = _; rw [Semiring.pow_zero, Semiring.one_mul]; rfl
  · exact rsum_congr N fun i _ => by rw [Nat.add_sub_add_right, Semiring.pow_succ]; constructive_ring

/-- Take the longest box off the pushed stack: what is left is the shorter pushed stack. -/
theorem reversedBoxStack_succ (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    reversedBoxStack w d (N + 1) = ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + reversedBoxStack w (fun i => d (i + 1)) N := by
  show rsum _ (N + 1) = _ + rsum _ N
  rw [rsum_shift]
  congr 1
  exact rsum_congr N fun i _ => by rw [Nat.add_sub_add_right]

/-- The shadow of (turned stack − pushed stack) on h, box by box. -/
theorem re_conjugate_mul_boxStack_sub_reversedBoxStack (w h : ComplexNumber R) (d : Nat → R) (N : Nat) :
    (ComplexNumber.conjugate h * (w * boxStack w d N - reversedBoxStack w d N)).re
      = rsum (fun i => d i * (ComplexNumber.conjugate h * ((w ^ (i + 1) - 1) * arrowSum w (N - i))).re) N := by
  show (_ * (w * rsum _ N - rsum _ N)).re = _
  rw [← rsum_mul, ← rsum_sub, ← rsum_mul]
  rw [map_rsum (fun z : ComplexNumber R => z.re) rfl (fun _ _ => rfl)]
  exact rsum_congr N fun i _ => by
    rw [show ComplexNumber.conjugate h * (w * (ComplexNumber.ofReal (d i) * (w ^ i * arrowSum w (N - i)))
        - ComplexNumber.ofReal (d i) * arrowSum w (N - i))
      = ComplexNumber.ofReal (d i) * (ComplexNumber.conjugate h * ((w ^ (i + 1) - 1) * arrowSum w (N - i))) by
        rw [Semiring.pow_succ]; constructive_ring]
    show d i * _ - 0 * _ = _
    constructive_ring

/-- **How much longer the stack is than its reverse, one box at a time.** Plain words: take the bottom box off. The difference
    of the two squared lengths is what the extra turn adds to the shorter stack, plus the same difference for the shorter
    stack, plus the bottom box against each box above it. Formal: with P′, Q′ the shorter stack and its reverse,
    |P|² − |Q|² = (|w|² − 1)·|P′|² + (|P′|² − |Q′|²) + Σ_{i<N} d 0·d (i+1)·boxExcess w (i+1) (N−i).
    Nothing is divided, so equal weights need no separate case. Standard terms: a Schur–Cohn reduction step, without the
    division. -/
theorem squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    squaredNorm (boxStack w d (N + 1)) - squaredNorm (reversedBoxStack w d (N + 1))
      = (squaredNorm w - 1) * squaredNorm (boxStack w (fun i => d (i + 1)) N)
        + (squaredNorm (boxStack w (fun i => d (i + 1)) N) - squaredNorm (reversedBoxStack w (fun i => d (i + 1)) N))
        + rsum (fun i => d 0 * d (i + 1) * boxExcess w (i + 1) (N - i)) N := by
  have boxes : rsum (fun i => d 0 * d (i + 1) * boxExcess w (i + 1) (N - i)) N
      = 2 * d 0 * (ComplexNumber.conjugate (arrowSum w (N + 1)) * (w * boxStack w (fun i => d (i + 1)) N
          - reversedBoxStack w (fun i => d (i + 1)) N)).re := by
    rw [re_conjugate_mul_boxStack_sub_reversedBoxStack, ← rsum_mul]
    exact rsum_congr N fun i below => by
      rw [← two_mul_re_conjugate_arrowSum_add_mul_eq_boxExcess, show i + 1 + (N - i) = N + 1 by rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt below)]]; constructive_ring
  rw [boxes, boxStack_succ, reversedBoxStack_succ]
  generalize arrowSum w (N + 1) = a; generalize boxStack w _ N = p; generalize reversedBoxStack w _ N = q
  obtain ⟨a1, a2⟩ := a; obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨w1, w2⟩ := w
  simp only [ComplexNumber.conjugate, ComplexNumber.ofReal, squaredNorm, ComplexNumber.re_add, ComplexNumber.im_add,
    ComplexNumber.re_sub, ComplexNumber.im_sub, ComplexNumber.re_mul, ComplexNumber.im_mul]
  constructive_ring

/-- A number at least 1 has every whole power at least 1 (`CompoundingLimit.pow_sub_pow_nonneg` against the powers of 1). -/
theorem pow_sub_one_nonneg (P : NonnegPart R) {s : R} (at_least_one : P.nonneg (s - 1)) (n : Nat) : P.nonneg (s ^ n - 1) := by
  have powers := CompoundingLimit.pow_sub_pow_nonneg P P.one at_least_one n
  rwa [Semiring.one_pow] at powers

/-- The bottom box against the boxes above it: not negative when |w| ≥ 1. -/
theorem rsum_mul_boxExcess_nonneg (P : NonnegPart R) (w : ComplexNumber R) (outside : P.nonneg (squaredNorm w - 1)) (d : Nat → R)
    (N : Nat) (rises : ∀ i, i ≤ N → P.nonneg (d i)) :
    P.nonneg (rsum (fun i => d 0 * d (i + 1) * boxExcess w (i + 1) (N - i)) N) := by
  have far := pow_sub_one_nonneg P outside
  exact rsum_property P.nonneg P.zero (fun _ _ => P.add) _ N fun i below => P.mul (P.mul (rises 0 (Nat.zero_le _)) (rises (i + 1) below))
      (P.add (P.mul (ChebyshevCircle.squaredNorm_nonneg P _) (far _)) (P.mul (ChebyshevCircle.squaredNorm_nonneg P _) (far _)))

/-- **The reverse of a rising stack is never longer, on or outside the unit circle.** Plain words: weights that rise with the turn, on an
    arrow that grows as it turns, reach at least as far as the same weights in reverse order. Formal: d i ≥ 0 and |w|² ≥ 1
    give |Σ_i d i·S (N−i)|² ≤ |Σ_i d i·wⁱ·S (N−i)|². Standard terms: rising coefficients put a polynomial's zeros in the closed
    unit disk (Eneström 1893, Kakeya 1912), as the inequality |P*| ≤ |P| outside it. -/
theorem reversed_boxes_never_longer_outside_the_unit_circle (P : NonnegPart R) (w : ComplexNumber R) (outside : P.nonneg (squaredNorm w - 1)) :
    ∀ (N : Nat) (d : Nat → R), (∀ i, i < N → P.nonneg (d i)) →
      P.nonneg (squaredNorm (boxStack w d N) - squaredNorm (reversedBoxStack w d N))
  | 0, _, _ => by
    show P.nonneg ((0 * 0 + 0 * 0 : R) - (0 * 0 + 0 * 0))
    rw [show ((0 * 0 + 0 * 0 : R) - (0 * 0 + 0 * 0)) = 0 by constructive_ring]; exact P.zero
  | N + 1, d, rises => by
    rw [squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack]
    exact P.add (P.add (P.mul outside (ChebyshevCircle.squaredNorm_nonneg P _))
      (reversed_boxes_never_longer_outside_the_unit_circle P w outside N _ fun i below => rises (i + 1) (Nat.succ_lt_succ below)))
      (rsum_mul_boxExcess_nonneg P w outside d N fun i below => rises i (Nat.lt_succ_of_le below))

/-! ## 2. The stack as one sum over the turns -/

/-- One more turn on top: every box so far reaches it. -/
theorem boxStack_succ_eq_add_top (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    boxStack w d (N + 1) = boxStack w d N + ComplexNumber.ofReal (rsum d (N + 1)) * w ^ N := by
  have tops : rsum (fun i => ComplexNumber.ofReal (d i) * (w ^ i * arrowSum w (N + 1 - i))) N
      = rsum (fun i => ComplexNumber.ofReal (d i) * (w ^ i * arrowSum w (N - i))) N + ComplexNumber.ofReal (rsum d N) * w ^ N := by
    rw [map_rsum ComplexNumber.ofReal rfl (fun a b => ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring)),
      ← rsum_mul_right, ← rsum_add]
    exact rsum_congr N fun i below => by
      obtain ⟨m, rfl⟩ : ∃ m, N = i + m := ⟨N - i, (Nat.add_sub_of_le (Nat.le_of_lt below)).symm⟩
      rw [Nat.add_assoc i m 1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        show arrowSum w (m + 1) = arrowSum w m + w ^ m from rfl, Semiring.pow_add]
      constructive_ring
  show rsum _ N + ComplexNumber.ofReal (d N) * (w ^ N * arrowSum w (N + 1 - N)) = _
  rw [tops, Nat.add_sub_cancel_left N 1, show arrowSum w 1 = 1 from (show (0 : ComplexNumber R) + w ^ 0 = 1 by rw [Semiring.pow_zero]; constructive_ring),
    show ComplexNumber.ofReal (rsum d (N + 1)) = ComplexNumber.ofReal (rsum d N) + ComplexNumber.ofReal (d N) from
      ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring)]
  show boxStack w d N + _ + _ = _
  constructive_ring

/-- The stack turn by turn: turn j carries the boxes 0 to j. -/
theorem boxStack_eq_rsum (w : ComplexNumber R) (d : Nat → R) :
    ∀ N, boxStack w d N = rsum (fun j => ComplexNumber.ofReal (rsum d (j + 1)) * w ^ j) N
  | 0 => rfl
  | N + 1 => by rw [boxStack_succ_eq_add_top, boxStack_eq_rsum w d N]; rfl

/-- One more turn on top, in reverse: turn everything once and start with the full height. -/
theorem reversedBoxStack_succ_eq_add_top (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    reversedBoxStack w d (N + 1) = ComplexNumber.ofReal (rsum d (N + 1)) + w * reversedBoxStack w d N := by
  have shifted : rsum (fun i => ComplexNumber.ofReal (d i) * arrowSum w (N + 1 - i)) (N + 1)
      = rsum (fun i => ComplexNumber.ofReal (d i) + w * (ComplexNumber.ofReal (d i) * arrowSum w (N - i))) (N + 1) :=
    rsum_congr (N + 1) fun i below => by
      rw [Nat.succ_sub (Nat.le_of_lt_succ below), arrowSum_succ_eq_one_add_mul]; constructive_ring
  show rsum _ (N + 1) = _
  rw [shifted, rsum_add, rsum_mul,
    map_rsum ComplexNumber.ofReal rfl (fun a b => ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring))]
  congr 2
  show reversedBoxStack w d N + ComplexNumber.ofReal (d N) * arrowSum w (N - N) = _
  rw [Nat.sub_self]; show _ + _ * (0 : ComplexNumber R) = _; constructive_ring

/-- If y undoes x, its powers undo the powers of x. -/
theorem pow_mul_pow_eq_one {S : Type} [CommRing S] {x y : S} (undo : x * y = 1) (n : Nat) : x ^ n * y ^ n = 1 := by
  rw [← CommSemiring.mul_pow, undo, Semiring.one_pow]

/-- The rising weights on the arrow turned backward (v undoes w), brought forward N turns, are the reversed stack. -/
theorem pow_mul_rsum_eq_mul_reversedBoxStack (w v : ComplexNumber R) (undo : w * v = 1) (d : Nat → R) :
    ∀ N, w ^ N * rsum (fun j => ComplexNumber.ofReal (rsum d (j + 1)) * v ^ j) N = w * reversedBoxStack w d N
  | 0 => by show w ^ 0 * 0 = w * 0; constructive_ring
  | N + 1 => by
    rw [reversedBoxStack_succ_eq_add_top]
    show w ^ (N + 1) * (rsum _ N + ComplexNumber.ofReal (rsum d (N + 1)) * v ^ N) = _
    calc _ = w * (w ^ N * rsum (fun j => ComplexNumber.ofReal (rsum d (j + 1)) * v ^ j) N)
          + w * ComplexNumber.ofReal (rsum d (N + 1)) * (w ^ N * v ^ N) := by rw [Semiring.pow_succ]; constructive_ring
      _ = _ := by rw [pow_mul_rsum_eq_mul_reversedBoxStack w v undo d N, pow_mul_pow_eq_one undo N]; constructive_ring

/-! ## 3. The total by parts, and its zeros -/

/-- **By parts, once.** Plain words: weigh an arrow turned forward and backward by the same weights and add up; times (w − 1),
    the total is made of the falls of the weights alone. Formal: with w·v = 1 and h N = 0,
    (w − 1)·(h 0 + Σ_{j<N} h (j+1)·(wʲ⁺¹ + vʲ⁺¹)) = Σ_{j<N} (h j − h (j+1))·(wʲ⁺¹ − vʲ).
    Shape: a running account folded once (`rsum_telescope`). Standard term: summation by parts. -/
theorem sub_one_mul_add_rsum_eq_rsum (w v : ComplexNumber R) (undo : w * v = 1) (h : Nat → R) (N : Nat) (ends_at_zero : h N = 0) :
    (w - 1) * (ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) N)
      = rsum (fun j => ComplexNumber.ofReal (h j - h (j + 1)) * (w ^ (j + 1) - v ^ j)) N := by
  have total := rsum_telescope (fun j => ComplexNumber.ofReal (h j) * (w ^ (j + 1) - v ^ j)) N
  have step : ∀ j, j < N → ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1 + 1) - v ^ (j + 1)) - ComplexNumber.ofReal (h j) * (w ^ (j + 1) - v ^ j)
      = (w - 1) * (ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1)))
        - ComplexNumber.ofReal (h j - h (j + 1)) * (w ^ (j + 1) - v ^ j) := fun j _ => by
    have back : v ^ j = w * v ^ (j + 1) := by
      rw [Semiring.pow_succ, show w * (v ^ j * v) = w * v * v ^ j by constructive_ring, undo]; constructive_ring
    rw [show ComplexNumber.ofReal (h j - h (j + 1)) = ComplexNumber.ofReal (h j) - ComplexNumber.ofReal (h (j + 1)) from
      ComplexNumber.ext rfl (by show (0 : R) = 0 - 0; constructive_ring), Semiring.pow_succ w (j + 1), back]
    constructive_ring
  rw [rsum_congr N step, rsum_sub, rsum_mul, ends_at_zero, Semiring.pow_succ w 0, Semiring.pow_zero, Semiring.pow_zero,
    show ComplexNumber.ofReal (0 : R) = 0 from rfl] at total
  calc _ = (w - 1) * ComplexNumber.ofReal (h 0) + ((w - 1) * rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) N
        - rsum (fun j => ComplexNumber.ofReal (h j - h (j + 1)) * (w ^ (j + 1) - v ^ j)) N)
        + rsum (fun j => ComplexNumber.ofReal (h j - h (j + 1)) * (w ^ (j + 1) - v ^ j)) N := by constructive_ring
    _ = _ := by rw [total]; constructive_ring

/-- If a number s with s − 1 ≥ 0 and s − 1 invertible scales x ≥ 0 by a power without changing it, x is 0. -/
theorem eq_zero_of_pow_sub_one_mul_eq_zero (P : NonnegPart R) {s inverse x : R} (nonnegative : P.nonneg s) (outside : P.nonneg (s - 1))
    (apart : (s - 1) * inverse = 1) (nonnegative_x : P.nonneg x) (n : Nat) (same : (s ^ (n + 1) - 1) * x = 0) : x = 0 := by
  have first : (s - 1) * x = 0 := P.eq_zero_of_add (y := s * (s ^ n - 1) * x) (P.mul outside nonnegative_x)
    (P.mul (P.mul nonnegative (pow_sub_one_nonneg P outside n)) nonnegative_x) (by rw [← same, Semiring.pow_succ]; constructive_ring)
  calc x = (s - 1) * inverse * x := by rw [apart]; constructive_ring
    _ = inverse * ((s - 1) * x) := by constructive_ring
    _ = 0 := by rw [first]; constructive_ring

/-- Only 0 has squared length 0. -/
theorem eq_zero_of_squaredNorm_eq_zero (P : NonnegPart R) {z : ComplexNumber R} (size_zero : squaredNorm z = 0) : z = 0 :=
  ComplexNumber.ext (P.eq_zero_of_mul_self (P.eq_zero_of_add (P.mul_self _) (P.mul_self _) size_zero))
    (P.eq_zero_of_mul_self (P.eq_zero_of_add (P.mul_self z.im) (P.mul_self z.re) (by
      rw [← size_zero]; show _ = z.re * z.re + z.im * z.im; constructive_ring)))

/-- **A stack that comes to 0 off the unit circle has only empty boxes.** Plain words: rising weights on an arrow that grows as
    it turns never add up to 0, unless they are all 0. Shape: by `squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack`
    a sum of things that are not negative is 0, so the shorter stack is 0 too, and so on up the stack. -/
theorem eq_zero_of_boxStack_eq_zero (P : NonnegPart R) (w : ComplexNumber R) (outside : P.nonneg (squaredNorm w - 1)) {inverse : R}
    (apart : (squaredNorm w - 1) * inverse = 1) :
    ∀ (N : Nat) (d : Nat → R), (∀ i, i < N → P.nonneg (d i)) → boxStack w d N = 0 → ∀ i, i < N → d i = 0
  | 0, _, _, _, _, below => absurd below (Nat.not_lt_zero _)
  | N + 1, d, rises, vanishes, i, below => by
    have later : ∀ i, i < N → P.nonneg (d (i + 1)) := fun i below => rises (i + 1) (Nat.succ_lt_succ below)
    have account := squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack w d N
    rw [vanishes, show squaredNorm (0 : ComplexNumber R) = 0 by show (0 : R) * 0 + 0 * 0 = 0; constructive_ring] at account
    have inner : (squaredNorm w - 1) * squaredNorm (boxStack w (fun i => d (i + 1)) N) = 0 :=
      P.eq_zero_of_add (P.mul outside (ChebyshevCircle.squaredNorm_nonneg P _))
        (P.add (P.add (reversed_boxes_never_longer_outside_the_unit_circle P w outside N _ later) (rsum_mul_boxExcess_nonneg P w outside d N fun i below => rises i (Nat.lt_succ_of_le below)))
          (ChebyshevCircle.squaredNorm_nonneg P (reversedBoxStack w d (N + 1)))) (by
        calc _ = _ + squaredNorm (reversedBoxStack w d (N + 1)) := by rw [← Semiring.add_assoc, ← Semiring.add_assoc, ← account]
          _ = 0 := by constructive_ring)
    have shorter : boxStack w (fun i => d (i + 1)) N = 0 := eq_zero_of_squaredNorm_eq_zero P
      (eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (ChebyshevCircle.squaredNorm_nonneg P _) 0 (by
        rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]; exact inner))
    match i with
    | i + 1 => exact eq_zero_of_boxStack_eq_zero P w outside apart N _ later shorter i (Nat.lt_of_succ_lt_succ below)
    | 0 =>
      rw [boxStack_succ, shorter] at vanishes
      have turned : ComplexNumber.ofReal (d 0) * w ^ (N + 1) = ComplexNumber.ofReal (d 0) := by
        rw [pow_eq_one_add_sub_one_mul_arrowSum]
        calc _ = ComplexNumber.ofReal (d 0) + (w - 1) * (ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + w * 0) := by constructive_ring
          _ = _ := by rw [vanishes]; constructive_ring
      have sizes := congrArg squaredNorm turned
      rw [show squaredNorm (ComplexNumber.ofReal (d 0) * w ^ (N + 1)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, ComplexNumber.squaredNorm_pow,
        show squaredNorm (ComplexNumber.ofReal (d 0)) = d 0 * d 0 by show d 0 * d 0 + 0 * 0 = _; constructive_ring] at sizes
      exact P.eq_zero_of_mul_self (eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (P.mul_self _) N (by
        calc _ = d 0 * d 0 * squaredNorm w ^ (N + 1) - d 0 * d 0 := by constructive_ring
          _ = 0 := by rw [sizes]; constructive_ring))

/-- **How much each fall of the weights exceeds the one before**: the first fall h 0 − h 1, then the bends counted downward. -/
def fallIncrement (h : Nat → R) : Nat → R
  | 0 => h 0 - h 1
  | i + 1 => -secondDifference h i

/-- The increments up to n add back to the fall at n. -/
theorem rsum_fallIncrement (h : Nat → R) : ∀ n, rsum (fallIncrement h) (n + 1) = h n - h (n + 1)
  | 0 => by show 0 + (h 0 - h 1) = _; constructive_ring
  | n + 1 => by
    show rsum (fallIncrement h) (n + 1) + -secondDifference h n = _
    rw [rsum_fallIncrement h n]; unfold secondDifference; constructive_ring

/-- **Falling, concave weights: the total is zero only on the unit circle.**
    Plain words: weigh an arrow turned 0, 1, 2, … times forward and backward by weights that fall to 0 and bend down. If the
    arrow is longer than 1, the total can't be 0 unless every weight is 0. Swapping w and v covers arrows shorter than 1.
    Formal: w·v = 1, |w|² − 1 ≥ 0 and invertible, h N = 0, h 1 ≤ h 0, and h j − 2·h (j+1) + h (j+2) ≤ 0 for j + 1 < N; then
    h 0 + Σ_{j<N} h (j+1)·(wʲ⁺¹ + vʲ⁺¹) = 0 forces h j = 0 for every j ≤ N, for any notion of not negative on a commutative ring.
    Standard terms: the whole-step form of Pólya's theorem (1918) that a falling, concave curve on [0, 1] has a cosine
    transform with only real zeros. -/
theorem falling_concave_weights_with_zero_total_off_the_unit_circle_are_zero (P : NonnegPart R) (w v : ComplexNumber R) (undo : w * v = 1)
    (outside : P.nonneg (squaredNorm w - 1)) {inverse : R} (apart : (squaredNorm w - 1) * inverse = 1) (h : Nat → R) (N : Nat)
    (ends_at_zero : h N = 0) (first_fall : P.nonneg (h 0 - h 1)) (weights_concave : ∀ j, j + 1 < N → P.nonneg (-secondDifference h j))
    (total_zero : ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) N = 0) :
    ∀ j, j ≤ N → h j = 0 := by
  have rises : ∀ i, i < N → P.nonneg (fallIncrement h i)
    | 0, _ => first_fall
    | i + 1, below => weights_concave i below
  have parts := sub_one_mul_add_rsum_eq_rsum w v undo h N ends_at_zero
  have split : rsum (fun j => ComplexNumber.ofReal (h j - h (j + 1)) * (w ^ (j + 1) - v ^ j)) N
      = w * boxStack w (fallIncrement h) N - rsum (fun j => ComplexNumber.ofReal (rsum (fallIncrement h) (j + 1)) * v ^ j) N := by
    rw [boxStack_eq_rsum, ← rsum_mul, ← rsum_sub]
    exact rsum_congr N fun j _ => by rw [rsum_fallIncrement, Semiring.pow_succ]; constructive_ring
  rw [total_zero, split] at parts
  have turned : w ^ N * boxStack w (fallIncrement h) N = reversedBoxStack w (fallIncrement h) N := by
    calc _ = w ^ N * (w * v) * boxStack w (fallIncrement h) N := by rw [undo]; constructive_ring
      _ = v * (w ^ N * rsum (fun j => ComplexNumber.ofReal (rsum (fallIncrement h) (j + 1)) * v ^ j) N) + v * w ^ N * (w * boxStack w (fallIncrement h) N
            - rsum (fun j => ComplexNumber.ofReal (rsum (fallIncrement h) (j + 1)) * v ^ j) N) := by constructive_ring
      _ = w * v * reversedBoxStack w (fallIncrement h) N := by rw [← parts, pow_mul_rsum_eq_mul_reversedBoxStack w v undo]; constructive_ring
      _ = _ := by rw [undo]; constructive_ring
  have vanishes : ∀ i, i < N → fallIncrement h i = 0 := by
    match N, rises, turned with
    | 0, _, _ => exact fun i below => absurd below (Nat.not_lt_zero _)
    | M + 1, rises, turned =>
      refine eq_zero_of_boxStack_eq_zero P w outside apart (M + 1) _ rises (eq_zero_of_squaredNorm_eq_zero P ?_)
      have longer := reversed_boxes_never_longer_outside_the_unit_circle P w outside (M + 1) _ rises
      rw [← turned, show squaredNorm (w ^ (M + 1) * boxStack w (fallIncrement h) (M + 1)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, ComplexNumber.squaredNorm_pow] at longer
      refine eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (ChebyshevCircle.squaredNorm_nonneg P _) M (P.eq_zero
        (P.mul (pow_sub_one_nonneg P outside _) (ChebyshevCircle.squaredNorm_nonneg P _)) ?_)
      exact (congrArg P.nonneg (by constructive_ring)).mp longer
  intro j below
  have falls := rsum_telescope (fun i => h (j + i)) (N - j)
  rw [Nat.add_sub_of_le below, ends_at_zero, rsum_congr (N - j) (g := fun _ => 0) fun i inside => by
    have level : h (j + i) - h (j + i + 1) = 0 := by
      rw [← rsum_fallIncrement, rsum_congr (j + i + 1) (g := fun _ => 0) fun i small => vanishes i (Nat.lt_of_lt_of_le small (Nat.add_lt_of_lt_sub' inside)), rsum_zero]
    show h (j + i + 1) - h (j + i) = 0
    rw [show h (j + i + 1) - h (j + i) = -(h (j + i) - h (j + i + 1)) by constructive_ring, level]; constructive_ring, rsum_zero] at falls
  calc h j = -(0 - h (j + 0)) := by rw [Nat.add_zero]; constructive_ring
    _ = 0 := by rw [← falls]; constructive_ring
/-! ## 4. How far from zero: the margin

Here the length of the arrow is a number r with r² = |w|², with its undoing r'. -/

/-- 2·Re(ā·b) ≤ t·|a|² + t'·|b|² for t ≥ 0 with t·t' = 1: the squared length of a − t'·b, times t. -/
theorem two_mul_re_conjugate_mul_le (P : NonnegPart R) {t t' : R} (nonnegative : P.nonneg t) (undo : t * t' = 1) (a b : ComplexNumber R) :
    P.nonneg (t * squaredNorm a + t' * squaredNorm b - 2 * (ComplexNumber.conjugate a * b).re) := by
  have whole := P.mul nonnegative (ChebyshevCircle.squaredNorm_nonneg P (a - ComplexNumber.ofReal t' * b))
  have e : t * squaredNorm (a - ComplexNumber.ofReal t' * b)
      = t * squaredNorm a + t * t' * t' * squaredNorm b - 2 * (t * t') * (ComplexNumber.conjugate a * b).re := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [ComplexNumber.conjugate, ComplexNumber.ofReal, squaredNorm, ComplexNumber.re_sub, ComplexNumber.im_sub, ComplexNumber.re_mul, ComplexNumber.im_mul]
    constructive_ring
  rw [e, undo] at whole
  exact (congrArg P.nonneg (by constructive_ring)).mp whole

/-- **A long arrow minus a short one**: if |a|² = r²·p and |b|² ≤ r²·r'²ⁿ·p, then |a − b|² ≥ p·(r·(1 − r'ⁿ))². The reverse
    triangle inequality with no square root: the cross term is bounded with the weight r'ⁿ (`two_mul_re_conjugate_mul_le`). -/
theorem mul_sq_le_squaredNorm_sub (P : NonnegPart R) {r r' : R} (back_nonnegative : P.nonneg r') (undo : r * r' = 1) (n : Nat) {p : R}
    (at_least_one : P.nonneg (r ^ n - 1)) (a b : ComplexNumber R) (size_a : squaredNorm a = r * r * p)
    (size_b : P.nonneg (p * r * r - r ^ n * r ^ n * squaredNorm b)) :
    P.nonneg (squaredNorm (a - b) - p * (r * (1 - r' ^ n)) * (r * (1 - r' ^ n))) := by
  have back : r' ^ n * r ^ n = 1 := pow_mul_pow_eq_one ((CommSemiring.mul_comm _ _).trans undo) n
  have small : P.nonneg (r' ^ n) := by
    refine Nat.rec (by rw [Semiring.pow_zero]; exact P.one) (fun j h => by rw [Semiring.pow_succ]; exact P.mul h back_nonnegative) n
  have cross := two_mul_re_conjugate_mul_le P small back a b
  have rest := P.mul (P.mul (P.mul small small) at_least_one) size_b
  have total := P.add cross rest
  refine (congrArg P.nonneg ?_).mp total
  have e : squaredNorm (a - b) = squaredNorm a + squaredNorm b - 2 * (ComplexNumber.conjugate a * b).re := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [ComplexNumber.conjugate, squaredNorm, ComplexNumber.re_sub, ComplexNumber.im_sub, ComplexNumber.re_mul]
    constructive_ring
  rw [e, size_a]
  generalize (ComplexNumber.conjugate a * b).re = c; generalize squaredNorm b = m
  generalize r' ^ n = q at *; generalize r ^ n = g at *
  calc q * (r * r * p) + g * m - 2 * c + q * q * (g - 1) * (p * r * r - g * g * m)
      = q * (r * r * p) + g * m - 2 * c + (q * g * q - q * q) * (p * r * r) - (q * g) * (q * g) * (g - 1) * m := by constructive_ring
    _ = _ := by rw [back]; constructive_ring


/-- A shadow is at most the length: Re(zⁿ) ≤ rⁿ when |z|² = r². -/
theorem re_pow_le_pow (P : NonnegPart R) {half : R} (halves : half + half = 1) {r r' : R} (nonnegative : P.nonneg r) (undo : r * r' = 1)
    (z : ComplexNumber R) (size : squaredNorm z = r * r) (n : Nat) : P.nonneg (r ^ n - (z ^ n).re) := by
  have back := pow_mul_pow_eq_one undo n
  have cross := two_mul_re_conjugate_mul_le P (CompoundingLimit.pow_nonneg P nonnegative n) back 1 (z ^ n)
  refine P.nonneg_of_two halves ((congrArg P.nonneg ?_).mp cross)
  rw [ComplexNumber.squaredNorm_pow, size, CommSemiring.mul_pow,
    show squaredNorm (1 : ComplexNumber R) = 1 by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring,
    show (ComplexNumber.conjugate (1 : ComplexNumber R) * z ^ n).re = (z ^ n).re by
      show (1 : R) * (z ^ n).re - -0 * (z ^ n).im = _; constructive_ring]
  calc _ = r ^ n + r ^ n * r' ^ n * r ^ n - 2 * (z ^ n).re := by constructive_ring
    _ = _ := by rw [back]; constructive_ring

/-- Bernoulli's inequality: rⁿ − 1 ≥ n·(r − 1) for r ≥ 1. -/
theorem mul_sub_one_le_pow_sub_one (P : NonnegPart R) {r : R} (nonnegative : P.nonneg r) (at_least_one : P.nonneg (r - 1)) :
    ∀ n : Nat, P.nonneg (r ^ n - 1 - (n : R) * (r - 1))
  | 0 => by rw [Semiring.pow_zero, Semiring.natCast_zero]; exact (congrArg P.nonneg (by constructive_ring)).mp P.zero
  | n + 1 => by
    have known := mul_sub_one_le_pow_sub_one P nonnegative at_least_one n
    have more := P.mul (pow_sub_one_nonneg P at_least_one n) at_least_one
    rw [Semiring.natCast_succ, Semiring.pow_succ]
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.add known more)

/-- One box, seen from the far end: rⁱ⁺ᵐ·(1 − Re vᵐ) ≥ m·(r − 1). -/
theorem mul_sub_one_le_pow_mul_one_sub_re_pow (P : NonnegPart R) {half : R} (halves : half + half = 1) {r r' : R} (nonnegative : P.nonneg r) (back_nonnegative : P.nonneg r')
    (undo : r * r' = 1) (at_least_one : P.nonneg (r - 1)) (v : ComplexNumber R) (size : squaredNorm v = r' * r') (i m : Nat) :
    P.nonneg (r ^ (i + m) * (1 - (v ^ m).re) - (m : R) * (r - 1)) := by
  have back := pow_mul_pow_eq_one undo m
  have turned := P.mul (CompoundingLimit.pow_nonneg P nonnegative (i + m)) (re_pow_le_pow P halves back_nonnegative ((CommSemiring.mul_comm _ _).trans undo) v size m)
  have grown := P.mul (CompoundingLimit.pow_nonneg P nonnegative i) (pow_sub_one_nonneg P at_least_one m)
  have more := P.mul (pow_sub_one_nonneg P at_least_one i) (pow_sub_one_nonneg P at_least_one m)
  have line := mul_sub_one_le_pow_sub_one P nonnegative at_least_one m
  refine (congrArg P.nonneg ?_).mp (P.add (P.add turned more) line)
  rw [Semiring.pow_add]
  generalize r ^ i = a at *; generalize r ^ m = b at *; generalize r' ^ m = c at *
  calc _ = a * (b * c) - a * b * (v ^ m).re + (a - 1) * (b - 1) + (b - 1 - (m : R) * (r - 1)) := by constructive_ring
    _ = _ := by rw [back]; constructive_ring


/-- A real factor comes out of the real part. -/
theorem re_ofReal_mul (x : R) (z : ComplexNumber R) : (ComplexNumber.ofReal x * z).re = x * z.re := by
  show x * z.re - 0 * z.im = _; constructive_ring

/-- The boxes' total area, counted by boxes or by turns: Σ d i·(N − i) = Σ_j (d 0 + … + d j). -/
theorem rsum_mul_sub_eq_rsum_rsum (d : Nat → R) : ∀ N : Nat, rsum (fun i => d i * ((N - i : Nat) : R)) N = rsum (fun j => rsum d (j + 1)) N
  | 0 => rfl
  | N + 1 => by
    show rsum _ N + d N * ((N + 1 - N : Nat) : R) = rsum _ N + (rsum d N + d N)
    rw [Nat.add_sub_cancel_left, Semiring.natCast_one, ← rsum_mul_sub_eq_rsum_rsum d N,
      rsum_congr N (g := fun i => d i * ((N - i : Nat) : R) + d i) fun i below => by
        rw [Nat.succ_sub (Nat.le_of_lt below), Semiring.natCast_succ]; constructive_ring, rsum_add]
    constructive_ring

/-- **How far the stack reaches**: |w − 1|²·|P|² ≥ ((r − 1)·total area of the boxes)². Shape: turn (w − 1)·P back by N turns; its
    shadow is Σ d i·(1 − Re vᴺ⁻ⁱ), and every box counts forward. -/
theorem sq_sub_one_mul_rsum_le_squaredNorm_mul_squaredNorm_boxStack (P : NonnegPart R) {half : R} (halves : half + half = 1) {r r' : R} (nonnegative : P.nonneg r) (back_nonnegative : P.nonneg r')
    (undo : r * r' = 1) (at_least_one : P.nonneg (r - 1)) (w v : ComplexNumber R) (turned_back : w * v = 1) 
    (back_length_squared : squaredNorm v = r' * r') (N : Nat) (d : Nat → R) (rises : ∀ i, i < N → P.nonneg (d i)) :
    P.nonneg (squaredNorm (w - 1) * squaredNorm (boxStack w d N)
      - ((r - 1) * rsum (fun j => rsum d (j + 1)) N) * ((r - 1) * rsum (fun j => rsum d (j + 1)) N)) := by
  let x := (v ^ N * ((w - 1) * boxStack w d N)).re
  have shadow : x = rsum (fun i => d i * (1 - (v ^ (N - i)).re)) N := by
    show (v ^ N * ((w - 1) * rsum _ N)).re = _
    rw [← rsum_mul, ← rsum_mul, map_rsum (fun z : ComplexNumber R => z.re) rfl (fun _ _ => rfl)]
    exact rsum_congr N fun i below => by
      obtain ⟨m, rfl⟩ : ∃ m, N = i + m := ⟨N - i, (Nat.add_sub_of_le (Nat.le_of_lt below)).symm⟩
      rw [Nat.add_sub_cancel_left]
      have forth := pow_mul_pow_eq_one turned_back i
      have forth' := pow_mul_pow_eq_one turned_back m
      rw [show v ^ (i + m) * ((w - 1) * (ComplexNumber.ofReal (d i) * (w ^ i * arrowSum w m))) = ComplexNumber.ofReal (d i) * (1 - v ^ m) by
        calc _ = ComplexNumber.ofReal (d i) * (w ^ i * v ^ i * v ^ m * (1 + (w - 1) * arrowSum w m) - w ^ i * v ^ i * v ^ m) := by
              rw [Semiring.pow_add]; constructive_ring
          _ = ComplexNumber.ofReal (d i) * (w ^ m * v ^ m - v ^ m) := by rw [← pow_eq_one_add_sub_one_mul_arrowSum, forth]; constructive_ring
          _ = _ := by rw [forth'], re_ofReal_mul]
      rfl
  have reach : P.nonneg (r ^ N * x - (r - 1) * rsum (fun j => rsum d (j + 1)) N) := by
    rw [shadow, ← rsum_mul_sub_eq_rsum_rsum, ← rsum_mul, ← rsum_mul]
    exact P.rsum_le _ _ N fun i below => by
      obtain ⟨m, rfl⟩ : ∃ m, N = i + m := ⟨N - i, (Nat.add_sub_of_le (Nat.le_of_lt below)).symm⟩
      rw [Nat.add_sub_cancel_left]
      exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul (rises i below) (mul_sub_one_le_pow_mul_one_sub_re_pow P halves nonnegative back_nonnegative undo at_least_one v back_length_squared i m))
  have falls : P.nonneg ((r - 1) * rsum (fun j => rsum d (j + 1)) N) := by
    refine P.mul at_least_one ?_
    rw [← rsum_mul_sub_eq_rsum_rsum]
    exact rsum_property P.nonneg P.zero (fun _ _ => P.add) _ N fun i below => P.mul (rises i below) (P.natCast _)
  have length : squaredNorm (w - 1) * squaredNorm (boxStack w d N) = r ^ N * r ^ N * squaredNorm (v ^ N * ((w - 1) * boxStack w d N)) := by
    have back := pow_mul_pow_eq_one undo N
    rw [show squaredNorm (v ^ N * ((w - 1) * boxStack w d N)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _,
      show squaredNorm ((w - 1) * boxStack w d N) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, ComplexNumber.squaredNorm_pow, back_length_squared, CommSemiring.mul_pow]
    calc _ = r ^ N * r' ^ N * (r ^ N * r' ^ N) * (squaredNorm (w - 1) * squaredNorm (boxStack w d N)) := by rw [back]; constructive_ring
      _ = _ := by constructive_ring
  have power := CompoundingLimit.pow_nonneg P nonnegative N
  rw [length]
  have sum := P.add (P.add (P.mul reach reach) (P.two_mul (P.mul reach falls)))
    (P.mul (P.mul power power) (P.mul_self (v ^ N * ((w - 1) * boxStack w d N)).im))
  refine (congrArg P.nonneg ?_).mp sum
  show _ = r ^ N * r ^ N * (x * x + (v ^ N * ((w - 1) * boxStack w d N)).im * (v ^ N * ((w - 1) * boxStack w d N)).im) - _
  constructive_ring


/-- **Falling, concave weights: how far the total is from zero off the unit circle.**
    Plain words: for an arrow of length r > 1, the total stays away from 0 by an amount you can read off from r, the number of
    turns and the first weight alone. Formal: with |w|² = r², w·v = 1, r·r' = 1 and h as in
    `falling_concave_weights_with_zero_total_off_the_unit_circle_are_zero`,
    |(w − 1)²·total|² ≥ ((r − 1)·h 0·r·(1 − r'ᴺ))². A half (half + half = 1) takes a factor 2 away. The bound is not a limit
    statement, and it survives shrinking the steps: for w = e^(iz/N) both sides, scaled by N, settle to
    |z|²·2|G(z)| ≥ v·(1 − e^(−v)). -/
theorem falling_concave_weights_total_off_the_unit_circle_at_least_a_margin (P : NonnegPart R) {half : R} (halves : half + half = 1) {r r' : R} (nonnegative : P.nonneg r) (back_nonnegative : P.nonneg r')
    (undo : r * r' = 1) (at_least_one : P.nonneg (r - 1)) (w v : ComplexNumber R) (turned_back : w * v = 1) (length_squared : squaredNorm w = r * r)
    (back_length_squared : squaredNorm v = r' * r') (h : Nat → R) (N : Nat) (ends_at_zero : h N = 0) (first_fall : P.nonneg (h 0 - h 1))
    (weights_concave : ∀ j, j + 1 < N → P.nonneg (-secondDifference h j)) :
    P.nonneg (squaredNorm ((w - 1) * ((w - 1) * (ComplexNumber.ofReal (h 0)
        + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) N)))
      - ((r - 1) * h 0 * (r * (1 - r' ^ N))) * ((r - 1) * h 0 * (r * (1 - r' ^ N)))) := by
  have rises : ∀ i, i < N → P.nonneg (fallIncrement h i)
    | 0, _ => first_fall
    | i + 1, below => weights_concave i below
  have height : rsum (fun j => rsum (fallIncrement h) (j + 1)) N = h 0 := by
    have falls := rsum_telescope h N
    rw [ends_at_zero, rsum_congr N (g := fun j => -1 * rsum (fallIncrement h) (j + 1)) fun j _ => by rw [rsum_fallIncrement]; constructive_ring, rsum_mul] at falls
    calc _ = -(-1 * rsum (fun j => rsum (fallIncrement h) (j + 1)) N) := by constructive_ring
      _ = _ := by rw [falls]; constructive_ring
  have reach := sq_sub_one_mul_rsum_le_squaredNorm_mul_squaredNorm_boxStack P halves nonnegative back_nonnegative undo at_least_one w v turned_back back_length_squared N _ rises
  rw [height] at reach
  have outside : P.nonneg (squaredNorm w - 1) := by
    rw [length_squared]; exact (congrArg P.nonneg (by constructive_ring)).mp (P.add (P.mul nonnegative at_least_one) at_least_one)
  have shorter := reversed_boxes_never_longer_outside_the_unit_circle P w outside N _ rises
  obtain ⟨b, is_b⟩ : ∃ b, b = rsum (fun j => ComplexNumber.ofReal (rsum (fallIncrement h) (j + 1)) * v ^ j) N := ⟨_, rfl⟩
  have size_b : r ^ N * r ^ N * squaredNorm b = r * r * squaredNorm (reversedBoxStack w (fallIncrement h) N) := by
    have same := congrArg squaredNorm (pow_mul_rsum_eq_mul_reversedBoxStack w v turned_back (fallIncrement h) N)
    rw [← is_b, show squaredNorm (w ^ N * b) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _,
      show squaredNorm (w * _) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, ComplexNumber.squaredNorm_pow, length_squared, CommSemiring.mul_pow] at same
    exact same
  have far := mul_sq_le_squaredNorm_sub P back_nonnegative undo N (pow_sub_one_nonneg P at_least_one N) (w * boxStack w (fallIncrement h) N) b
    (p := squaredNorm (boxStack w (fallIncrement h) N))
    (by rw [show squaredNorm (w * _) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, length_squared])
    (by rw [size_b]; exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul (P.mul nonnegative nonnegative) shorter))
  have parts : (w - 1) * (ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (w ^ (j + 1) + v ^ (j + 1))) N)
      = w * boxStack w (fallIncrement h) N - b := by
    rw [sub_one_mul_add_rsum_eq_rsum w v turned_back h N ends_at_zero, is_b, boxStack_eq_rsum, ← rsum_mul, ← rsum_sub]
    exact rsum_congr N fun j _ => by rw [rsum_fallIncrement, Semiring.pow_succ]; constructive_ring
  rw [show squaredNorm ((w - 1) * _) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, parts]
  exact (congrArg P.nonneg (by constructive_ring)).mp
    (P.add (P.mul (ChebyshevCircle.squaredNorm_nonneg P (w - 1)) far) (P.mul reach (P.mul_self (r * (1 - r' ^ N)))))

end Moves.Limits.FallingConcaveWeights
