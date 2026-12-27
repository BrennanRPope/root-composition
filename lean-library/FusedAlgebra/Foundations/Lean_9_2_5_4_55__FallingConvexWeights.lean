/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_55__FallingConvexWeights: falling, convex weights on a turning arrow
  (tree 9.2.5.4.55)
  ===============================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_55__falling-convex-weights/README.md.

  Take an arrow z on the unit circle and turn it 0, 1, 2, … times. Give the turns weights h 0, h 1, h 2, … and total the
  shadows: h 0 + 2·Σ h j·Re(zʲ). If the weights fall to 0 and bend up, that total is never negative. The reason is an
  exact identity: the total is the bends of the weights, each times the squared length of the arrows laid end to end so
  far. No angle and no cosine is needed, so it holds in every commutative ring with a notion of not negative.

  This is the whole-step form of rung 12 of the ladder in docs/LEE-YANG-BOUNDS.md (a falling, convex curve has a cosine
  area that is not negative).

  Known: Fejér 1900 (the kernel as a squared length), Pólya 1918 and 1949 (the criterion); summation by parts twice.
-/
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber

namespace Moves.Limits.FallingConvexWeights

open Lean.Grind CircleOp CircleOp.E

attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-- **The arrows laid end to end**: 1 + z + z² + … , n arrows. Standard term: a partial sum of the geometric series. -/
def arrowSum (z : ComplexNumber R) (n : Nat) : ComplexNumber R := rsum (fun j => z ^ j) n

/-- **The bend of the weights at j**: how much the fall from j to j + 1 exceeds the next one, above 0 where they bend up.
    (`Moves.Layers.bend` is its opposite for a curve at any stride, read at the middle point: twice the middle less the two
    neighbors.) Standard term: the second forward difference. -/
def secondDifference (h : Nat → R) (j : Nat) : R := h j - 2 * h (j + 1) + h (j + 2)

/-- One more arrow at the front: turn the ones laid so far and start with 1. -/
theorem arrowSum_succ_eq_one_add_mul (z : ComplexNumber R) (n : Nat) : arrowSum z (n + 1) = 1 + z * arrowSum z n := by
  show rsum _ (n + 1) = 1 + z * rsum _ n
  rw [rsum_shift, ← rsum_mul]
  congr 1
  exact rsum_congr n fun j _ => by rw [Semiring.pow_succ]; constructive_ring

/-- On the unit circle, one more arrow adds 1 + 2·Re(z·S) to the squared length. -/
theorem squaredNorm_arrowSum_succ (z : ComplexNumber R) (on_circle : ComplexNumber.squaredNorm z = 1) (n : Nat) :
    ComplexNumber.squaredNorm (arrowSum z (n + 1)) = ComplexNumber.squaredNorm (arrowSum z n) + (1 + 2 * (z * arrowSum z n).re) := by
  rw [arrowSum_succ_eq_one_add_mul]
  calc ComplexNumber.squaredNorm (1 + z * arrowSum z n)
      = ComplexNumber.squaredNorm (ComplexNumber.mul z (arrowSum z n)) + (1 + 2 * (z * arrowSum z n).re) := by
        show (1 + (z * arrowSum z n).re) * (1 + (z * arrowSum z n).re) + (0 + (z * arrowSum z n).im) * (0 + (z * arrowSum z n).im)
          = (z * arrowSum z n).re * (z * arrowSum z n).re + (z * arrowSum z n).im * (z * arrowSum z n).im + _
        constructive_ring
    _ = _ := by rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, on_circle]; constructive_ring

/-- **The weighted total of the shadows is the bends times the squared lengths, plus what is left at the end.**
    Plain words: weigh the shadows of a turning arrow, and the total comes back as each bend of the weights times the
    squared length of the arrows laid so far.
    Formal: for z on the unit circle and S n = 1 + z + … + zⁿ⁻¹,
    h 0 + 2·Σ_{j<N} h (j+1)·Re(zʲ⁺¹) = Σ_{j<N} (h j − 2·h (j+1) + h (j+2))·|S (j+1)|²
      + ((h N − h (N+1))·|S N|² + h N·(1 + 2·Re(z·S N))).
    Shape: the end term is a running account whose change at each step is the difference of the two summands, so the two
    sums differ by its rise (`rsum_telescope`, the collapse move).
    Standard terms: summation by parts twice; the Fejér kernel. -/
theorem weighted_shadow_total_equal_bends_times_squared_lengths (z : ComplexNumber R)
    (on_circle : ComplexNumber.squaredNorm z = 1) (h : Nat → R) (N : Nat) :
    h 0 + 2 * rsum (fun j => h (j + 1) * (z ^ (j + 1)).re) N
      = rsum (fun j => secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1))) N
        + ((h N - h (N + 1)) * ComplexNumber.squaredNorm (arrowSum z N) + h N * (1 + 2 * (z * arrowSum z N).re)) := by
  obtain ⟨account, is_account⟩ : ∃ g : Nat → R, ∀ n, g n
      = (h n - h (n + 1)) * ComplexNumber.squaredNorm (arrowSum z n) + h n * (1 + 2 * (z * arrowSum z n).re) := ⟨_, fun _ => rfl⟩
  have total := rsum_telescope account N
  have step : ∀ j, j < N → account (j + 1) - account j
      = 2 * (h (j + 1) * (z ^ (j + 1)).re) - secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1)) := fun j _ => by
    have shadow : (z * arrowSum z (j + 1)).re = (z * arrowSum z j).re + (z ^ (j + 1)).re := by
      rw [show arrowSum z (j + 1) = arrowSum z j + z ^ j from rfl, Semiring.pow_succ,
        show z * (arrowSum z j + z ^ j) = z * arrowSum z j + z ^ j * z by constructive_ring]; rfl
    rw [is_account, is_account, shadow, squaredNorm_arrowSum_succ z on_circle]
    unfold secondDifference; constructive_ring
  rw [rsum_congr N step, rsum_sub, rsum_mul, is_account 0] at total
  have start : (h 0 - h (0 + 1)) * ComplexNumber.squaredNorm (arrowSum z 0) + h 0 * (1 + 2 * (z * arrowSum z 0).re) = h 0 := by
    show (h 0 - h (0 + 1)) * (0 * 0 + 0 * 0) + h 0 * (1 + 2 * (z.re * 0 - z.im * 0)) = h 0; constructive_ring
  rw [start] at total
  rw [← is_account N]
  calc _ = h 0 + (2 * rsum (fun j => h (j + 1) * (z ^ (j + 1)).re) N
        - rsum (fun j => secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1))) N)
        + rsum (fun j => secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1))) N := by constructive_ring
    _ = _ := by rw [total]; constructive_ring

/-- **Falling, convex weights never give a negative total of shadows.**
    Plain words: weigh the shadows of a turning arrow by weights that bend up and fall to 0. However the arrow turns, the
    total is not negative.
    Formal: for z on the unit circle, weights with h N = 0, h (N+1) not above h N, and no bend below 0 before N,
    h 0 + 2·Σ_{j<N} h (j+1)·Re(zʲ⁺¹) is not negative, for any notion of not negative on a commutative ring.
    The arrow is a pair with squared size 1 as a hypothesis, not a member of `UnitCircle R`, so a pair that is already at hand
    needs no wrapping. Standard terms: the discrete Pólya criterion; positivity of a cosine sum with convex coefficients. -/
theorem falling_convex_weights_give_nonnegative_shadow_total (P : NonnegPart R) (z : ComplexNumber R)
    (on_circle : ComplexNumber.squaredNorm z = 1) (h : Nat → R) (N : Nat) (ends_at_zero : h N = 0)
    (still_falling : P.nonneg (h N - h (N + 1))) (weights_convex : ∀ j, j < N → P.nonneg (secondDifference h j)) :
    P.nonneg (h 0 + 2 * rsum (fun j => h (j + 1) * (z ^ (j + 1)).re) N) := by
  rw [weighted_shadow_total_equal_bends_times_squared_lengths z on_circle h N, ends_at_zero]
  have length : ∀ w : ComplexNumber R, P.nonneg (ComplexNumber.squaredNorm w) := fun w => P.add (P.mul_self _) (P.mul_self _)
  have bends : P.nonneg (rsum (fun j => secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1))) N) := by
    have bound := P.rsum_le (fun _ => 0) (fun j => secondDifference h j * ComplexNumber.squaredNorm (arrowSum z (j + 1))) N
      fun j below => by
        rw [show ∀ x : R, x - 0 = x from fun x => by constructive_ring]; exact P.mul (weights_convex j below) (length _)
    rwa [rsum_zero, show ∀ x : R, x - 0 = x from fun x => by constructive_ring] at bound
  refine P.add bends ?_
  rw [ends_at_zero] at still_falling
  rw [show ∀ x y : R, x + 0 * y = x from fun x y => by constructive_ring]
  exact P.mul still_falling (length _)

end Moves.Limits.FallingConvexWeights
