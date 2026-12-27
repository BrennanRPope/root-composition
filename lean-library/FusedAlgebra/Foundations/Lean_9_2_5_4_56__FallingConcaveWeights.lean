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
  only real zeros. It takes the place of a cited theorem.

  Known: Pólya 1918 (the theorem for curves), Eneström 1893 and Kakeya 1912 (rising coefficients), Schur and Cohn (the
  reduction by one step).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_55__FallingConvexWeights
import FusedAlgebra.Topics.Lean_7_2_12__ChebyshevFromTheCircle

namespace Moves.Limits.FallingConcaveWeights

open Lean.Grind CircleOp CircleOp.E Moves.Limits.FallingConvexWeights
open ComplexNumber (squaredNorm)

attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-! ## 1. Stacks of boxes

Weights that rise with the turn are a stack of boxes: box k has height d k ≥ 0 and covers the turns k, k + 1, …, N − 1. -/

/-- **A stack of boxes on a turning arrow**: box k gives height d k to every turn from k up to N − 1. With g j = d 0 + … + d j
    this is Σ_{j<N} g j·wʲ (`boxStack_eq_rsum`). Standard term: a polynomial written by the increments of its coefficients. -/
def boxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) : ComplexNumber R :=
  rsum (fun k => ComplexNumber.ofReal (d k) * (w ^ k * arrowSum w (N - k))) N
/-- **The same boxes pushed to the other end**: box k covers the turns 0, 1, …, N − 1 − k, so the weights fall with the turn.
    Standard term: the reciprocal polynomial, coefficients in reverse order. -/
def reversedBoxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) : ComplexNumber R :=
  rsum (fun k => ComplexNumber.ofReal (d k) * arrowSum w (N - k)) N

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
    boxStack w d (N + 1) = ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + w * boxStack w (fun k => d (k + 1)) N := by
  show rsum _ (N + 1) = _ + w * rsum _ N
  rw [rsum_shift, ← rsum_mul]
  congr 1
  · show _ * (w ^ 0 * _) = _; rw [Semiring.pow_zero, Semiring.one_mul]; rfl
  · exact rsum_congr N fun k _ => by rw [Nat.add_sub_add_right, Semiring.pow_succ]; constructive_ring

/-- Take the longest box off the pushed stack: what is left is the shorter pushed stack. -/
theorem reversedBoxStack_succ (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    reversedBoxStack w d (N + 1) = ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + reversedBoxStack w (fun k => d (k + 1)) N := by
  show rsum _ (N + 1) = _ + rsum _ N
  rw [rsum_shift]
  congr 1
  exact rsum_congr N fun k _ => by rw [Nat.add_sub_add_right]

/-- The shadow of (turned stack − pushed stack) on h, box by box. -/
theorem re_conjugate_mul_boxStack_sub_reversedBoxStack (w h : ComplexNumber R) (d : Nat → R) (N : Nat) :
    (ComplexNumber.conjugate h * (w * boxStack w d N - reversedBoxStack w d N)).re
      = rsum (fun k => d k * (ComplexNumber.conjugate h * ((w ^ (k + 1) - 1) * arrowSum w (N - k))).re) N := by
  show (_ * (w * rsum _ N - rsum _ N)).re = _
  rw [← rsum_mul, ← rsum_sub, ← rsum_mul]
  rw [map_rsum (fun z : ComplexNumber R => z.re) rfl (fun _ _ => rfl)]
  exact rsum_congr N fun k _ => by
    rw [show ComplexNumber.conjugate h * (w * (ComplexNumber.ofReal (d k) * (w ^ k * arrowSum w (N - k)))
        - ComplexNumber.ofReal (d k) * arrowSum w (N - k))
      = ComplexNumber.ofReal (d k) * (ComplexNumber.conjugate h * ((w ^ (k + 1) - 1) * arrowSum w (N - k))) by
        rw [Semiring.pow_succ]; constructive_ring]
    show d k * _ - 0 * _ = _
    constructive_ring

/-- **How much longer the stack is than its reverse, one box at a time.** Plain words: take the bottom box off. The difference
    of the two squared lengths is what the extra turn adds to the shorter stack, plus the same difference for the shorter
    stack, plus the bottom box against each box above it. Formal: with P′, Q′ the shorter stack and its reverse,
    |P|² − |Q|² = (|w|² − 1)·|P′|² + (|P′|² − |Q′|²) + Σ_{k<N} d 0·d (k+1)·boxExcess w (k+1) (N−k).
    Nothing is divided, so equal weights need no separate case. Standard terms: a Schur–Cohn reduction step, without the
    division. -/
theorem squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    squaredNorm (boxStack w d (N + 1)) - squaredNorm (reversedBoxStack w d (N + 1))
      = (squaredNorm w - 1) * squaredNorm (boxStack w (fun k => d (k + 1)) N)
        + (squaredNorm (boxStack w (fun k => d (k + 1)) N) - squaredNorm (reversedBoxStack w (fun k => d (k + 1)) N))
        + rsum (fun k => d 0 * d (k + 1) * boxExcess w (k + 1) (N - k)) N := by
  have boxes : rsum (fun k => d 0 * d (k + 1) * boxExcess w (k + 1) (N - k)) N
      = 2 * d 0 * (ComplexNumber.conjugate (arrowSum w (N + 1)) * (w * boxStack w (fun k => d (k + 1)) N
          - reversedBoxStack w (fun k => d (k + 1)) N)).re := by
    rw [re_conjugate_mul_boxStack_sub_reversedBoxStack, ← rsum_mul]
    exact rsum_congr N fun k below => by
      rw [← two_mul_re_conjugate_arrowSum_add_mul_eq_boxExcess, show k + 1 + (N - k) = N + 1 by rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt below)]]; constructive_ring
  rw [boxes, boxStack_succ, reversedBoxStack_succ]
  generalize arrowSum w (N + 1) = a; generalize boxStack w _ N = p; generalize reversedBoxStack w _ N = q
  obtain ⟨a1, a2⟩ := a; obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨w1, w2⟩ := w
  simp only [ComplexNumber.conjugate, ComplexNumber.ofReal, squaredNorm, ComplexNumber.re_add, ComplexNumber.im_add,
    ComplexNumber.re_sub, ComplexNumber.im_sub, ComplexNumber.re_mul, ComplexNumber.im_mul]
  constructive_ring

/-- A number at least 1 has every whole power at least 1. -/
theorem pow_sub_one_nonneg (P : NonnegPart R) {s : R} (nonnegative : P.nonneg s) (at_least_one : P.nonneg (s - 1)) : ∀ n : Nat, P.nonneg (s ^ n - 1)
  | 0 => by rw [Semiring.pow_zero, show (1 : R) - 1 = 0 by constructive_ring]; exact P.zero
  | n + 1 => by
    rw [Semiring.pow_succ, show s ^ n * s - 1 = s * (s ^ n - 1) + (s - 1) by constructive_ring]
    exact P.add (P.mul nonnegative (pow_sub_one_nonneg P nonnegative at_least_one n)) at_least_one

/-- The bottom box against the boxes above it: not negative when |w| ≥ 1. -/
theorem rsum_mul_boxExcess_nonneg (P : NonnegPart R) (w : ComplexNumber R) (outside : P.nonneg (squaredNorm w - 1)) (d : Nat → R)
    (N : Nat) (rises : ∀ k, k ≤ N → P.nonneg (d k)) :
    P.nonneg (rsum (fun k => d 0 * d (k + 1) * boxExcess w (k + 1) (N - k)) N) := by
  have far := pow_sub_one_nonneg P (ChebyshevCircle.squaredNorm_nonneg P w) outside
  exact rsum_property P.nonneg P.zero (fun _ _ => P.add) _ N fun k below => P.mul (P.mul (rises 0 (Nat.zero_le _)) (rises (k + 1) below))
      (P.add (P.mul (ChebyshevCircle.squaredNorm_nonneg P _) (far _)) (P.mul (ChebyshevCircle.squaredNorm_nonneg P _) (far _)))

/-- **The reverse of a rising stack is never longer, off the unit circle.** Plain words: weights that rise with the turn, on an
    arrow that grows as it turns, reach at least as far as the same weights in reverse order. Formal: d k ≥ 0 and |w|² ≥ 1
    give |Σ_k d k·S (N−k)|² ≤ |Σ_k d k·wᵏ·S (N−k)|². Standard terms: rising coefficients put a polynomial's zeros in the closed
    unit disk (Eneström 1893, Kakeya 1912), as the inequality |P*| ≤ |P| outside it. -/
theorem reversed_boxes_never_longer_off_the_unit_circle (P : NonnegPart R) (w : ComplexNumber R) (outside : P.nonneg (squaredNorm w - 1)) :
    ∀ (N : Nat) (d : Nat → R), (∀ k, k < N → P.nonneg (d k)) →
      P.nonneg (squaredNorm (boxStack w d N) - squaredNorm (reversedBoxStack w d N))
  | 0, _, _ => by
    show P.nonneg ((0 * 0 + 0 * 0 : R) - (0 * 0 + 0 * 0))
    rw [show ((0 * 0 + 0 * 0 : R) - (0 * 0 + 0 * 0)) = 0 by constructive_ring]; exact P.zero
  | N + 1, d, rises => by
    rw [squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack]
    exact P.add (P.add (P.mul outside (ChebyshevCircle.squaredNorm_nonneg P _))
      (reversed_boxes_never_longer_off_the_unit_circle P w outside N _ fun k below => rises (k + 1) (Nat.succ_lt_succ below)))
      (rsum_mul_boxExcess_nonneg P w outside d N fun k below => rises k (Nat.lt_succ_of_le below))

/-! ## 2. The stack as one sum over the turns -/

/-- One more turn on top: every box so far reaches it. -/
theorem boxStack_succ_eq_add_top (w : ComplexNumber R) (d : Nat → R) (N : Nat) :
    boxStack w d (N + 1) = boxStack w d N + ComplexNumber.ofReal (rsum d (N + 1)) * w ^ N := by
  have tops : rsum (fun k => ComplexNumber.ofReal (d k) * (w ^ k * arrowSum w (N + 1 - k))) N
      = rsum (fun k => ComplexNumber.ofReal (d k) * (w ^ k * arrowSum w (N - k))) N + ComplexNumber.ofReal (rsum d N) * w ^ N := by
    rw [map_rsum ComplexNumber.ofReal rfl (fun a b => ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring)),
      ← rsum_mul_right, ← rsum_add]
    exact rsum_congr N fun k below => by
      obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, (Nat.add_sub_of_le (Nat.le_of_lt below)).symm⟩
      rw [Nat.add_assoc k m 1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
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
  have shifted : rsum (fun k => ComplexNumber.ofReal (d k) * arrowSum w (N + 1 - k)) (N + 1)
      = rsum (fun k => ComplexNumber.ofReal (d k) + w * (ComplexNumber.ofReal (d k) * arrowSum w (N - k))) (N + 1) :=
    rsum_congr (N + 1) fun k below => by
      rw [Nat.succ_sub (Nat.le_of_lt_succ below), arrowSum_succ_eq_one_add_mul]; constructive_ring
  show rsum _ (N + 1) = _
  rw [shifted, rsum_add, rsum_mul,
    map_rsum ComplexNumber.ofReal rfl (fun a b => ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring))]
  congr 2
  show reversedBoxStack w d N + ComplexNumber.ofReal (d N) * arrowSum w (N - N) = _
  rw [Nat.sub_self]; show _ + _ * (0 : ComplexNumber R) = _; constructive_ring

/-- The rising weights on the arrow turned backward (v undoes w), brought forward N turns, are the reversed stack. -/
theorem pow_mul_rsum_eq_mul_reversedBoxStack (w v : ComplexNumber R) (undo : w * v = 1) (d : Nat → R) :
    ∀ N, w ^ N * rsum (fun j => ComplexNumber.ofReal (rsum d (j + 1)) * v ^ j) N = w * reversedBoxStack w d N
  | 0 => by show w ^ 0 * 0 = w * 0; constructive_ring
  | N + 1 => by
    have powers : w ^ N * v ^ N = 1 := by
      rw [← CommSemiring.mul_pow, undo, Semiring.one_pow]
    rw [reversedBoxStack_succ_eq_add_top]
    show w ^ (N + 1) * (rsum _ N + ComplexNumber.ofReal (rsum d (N + 1)) * v ^ N) = _
    calc _ = w * (w ^ N * rsum (fun j => ComplexNumber.ofReal (rsum d (j + 1)) * v ^ j) N)
          + w * ComplexNumber.ofReal (rsum d (N + 1)) * (w ^ N * v ^ N) := by rw [Semiring.pow_succ]; constructive_ring
      _ = _ := by rw [pow_mul_rsum_eq_mul_reversedBoxStack w v undo d N, powers]; constructive_ring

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
    (P.mul (P.mul nonnegative (pow_sub_one_nonneg P nonnegative outside n)) nonnegative_x) (by rw [← same, Semiring.pow_succ]; constructive_ring)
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
    ∀ (N : Nat) (d : Nat → R), (∀ k, k < N → P.nonneg (d k)) → boxStack w d N = 0 → ∀ k, k < N → d k = 0
  | 0, _, _, _, _, below => absurd below (Nat.not_lt_zero _)
  | N + 1, d, rises, vanishes, k, below => by
    have later : ∀ k, k < N → P.nonneg (d (k + 1)) := fun k below => rises (k + 1) (Nat.succ_lt_succ below)
    have account := squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack w d N
    rw [vanishes, show squaredNorm (0 : ComplexNumber R) = 0 by show (0 : R) * 0 + 0 * 0 = 0; constructive_ring] at account
    have inner : (squaredNorm w - 1) * squaredNorm (boxStack w (fun k => d (k + 1)) N) = 0 :=
      P.eq_zero_of_add (P.mul outside (ChebyshevCircle.squaredNorm_nonneg P _))
        (P.add (P.add (reversed_boxes_never_longer_off_the_unit_circle P w outside N _ later) (rsum_mul_boxExcess_nonneg P w outside d N fun k below => rises k (Nat.lt_succ_of_le below)))
          (ChebyshevCircle.squaredNorm_nonneg P (reversedBoxStack w d (N + 1)))) (by
        calc _ = _ + squaredNorm (reversedBoxStack w d (N + 1)) := by rw [← Semiring.add_assoc, ← Semiring.add_assoc, ← account]
          _ = 0 := by constructive_ring)
    have shorter : boxStack w (fun k => d (k + 1)) N = 0 := eq_zero_of_squaredNorm_eq_zero P
      (eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (ChebyshevCircle.squaredNorm_nonneg P _) 0 (by
        rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]; exact inner))
    match k with
    | k + 1 => exact eq_zero_of_boxStack_eq_zero P w outside apart N _ later shorter k (Nat.lt_of_succ_lt_succ below)
    | 0 =>
      rw [boxStack_succ, shorter] at vanishes
      have turned : ComplexNumber.ofReal (d 0) * w ^ (N + 1) = ComplexNumber.ofReal (d 0) := by
        rw [pow_eq_one_add_sub_one_mul_arrowSum]
        calc _ = ComplexNumber.ofReal (d 0) + (w - 1) * (ComplexNumber.ofReal (d 0) * arrowSum w (N + 1) + w * 0) := by constructive_ring
          _ = _ := by rw [vanishes]; constructive_ring
      have sizes := congrArg squaredNorm turned
      rw [show squaredNorm (ComplexNumber.ofReal (d 0) * w ^ (N + 1)) = _ from ComplexNumber.squaredNorm_mul _ _, ComplexNumber.squaredNorm_pow,
        show squaredNorm (ComplexNumber.ofReal (d 0)) = d 0 * d 0 by show d 0 * d 0 + 0 * 0 = _; constructive_ring] at sizes
      exact P.eq_zero_of_mul_self (eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (P.mul_self _) N (by
        calc _ = d 0 * d 0 * squaredNorm w ^ (N + 1) - d 0 * d 0 := by constructive_ring
          _ = 0 := by rw [sizes]; constructive_ring))

/-- **How much each fall of the weights exceeds the one before**: the first fall h 0 − h 1, then the bends counted downward. -/
def fallIncrement (h : Nat → R) : Nat → R
  | 0 => h 0 - h 1
  | k + 1 => -secondDifference h k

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
  have rises : ∀ k, k < N → P.nonneg (fallIncrement h k)
    | 0, _ => first_fall
    | k + 1, below => weights_concave k below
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
  have vanishes : ∀ k, k < N → fallIncrement h k = 0 := by
    match N, rises, turned with
    | 0, _, _ => exact fun k below => absurd below (Nat.not_lt_zero _)
    | M + 1, rises, turned =>
      refine eq_zero_of_boxStack_eq_zero P w outside apart (M + 1) _ rises (eq_zero_of_squaredNorm_eq_zero P ?_)
      have longer := reversed_boxes_never_longer_off_the_unit_circle P w outside (M + 1) _ rises
      rw [← turned, show squaredNorm (w ^ (M + 1) * boxStack w (fallIncrement h) (M + 1)) = _ from ComplexNumber.squaredNorm_mul _ _, ComplexNumber.squaredNorm_pow] at longer
      refine eq_zero_of_pow_sub_one_mul_eq_zero P (ChebyshevCircle.squaredNorm_nonneg P w) outside apart (ChebyshevCircle.squaredNorm_nonneg P _) M (P.eq_zero
        (P.mul (pow_sub_one_nonneg P (ChebyshevCircle.squaredNorm_nonneg P w) outside _) (ChebyshevCircle.squaredNorm_nonneg P _)) ?_)
      exact (congrArg P.nonneg (by constructive_ring)).mp longer
  intro j below
  have falls := rsum_telescope (fun i => h (j + i)) (N - j)
  rw [Nat.add_sub_of_le below, ends_at_zero, rsum_congr (N - j) (g := fun _ => 0) fun i inside => by
    have level : h (j + i) - h (j + i + 1) = 0 := by
      rw [← rsum_fallIncrement, rsum_congr (j + i + 1) (g := fun _ => 0) fun k small => vanishes k (Nat.lt_of_lt_of_le small (Nat.add_lt_of_lt_sub' inside)), rsum_zero]
    show h (j + i + 1) - h (j + i) = 0
    rw [show h (j + i + 1) - h (j + i) = -(h (j + i) - h (j + i + 1)) by constructive_ring, level]; constructive_ring, rsum_zero] at falls
  calc h j = -(0 - h (j + 0)) := by rw [Nat.add_zero]; constructive_ring
    _ = 0 := by rw [← falls]; constructive_ring
end Moves.Limits.FallingConcaveWeights
