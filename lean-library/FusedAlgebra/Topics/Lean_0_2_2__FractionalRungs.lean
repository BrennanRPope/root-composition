-- Name note (Dec 8, 2026 review): Nothing fractional is proved here and no fractional rung appears; the file holds
--  ring identities that the page's fractional rungs build on.
/-
  Fused Hyperoperation Algebra: the corner circK and the rungs below addition.
  Core Lean 4 only (no mathlib).

  STATUS: the original file was not compiled where it was written (Nov 25); in the
  shared library it compiles with core Lean 4.37.0-rc1, no `sorry` (the `fuse`
  proofs use core's whole-number facts, without choice). Every statement below is also verified as an
  exact algebraic identity in ../symbolic_proofs.py (sympy), which passes 42 of 42.
  To check: `lean Lean_0_2_2__FractionalRungs.lean` with core Lean 4.37 (`constructive_ring` handles Int).

  LIBRARY NOTE: copied from the finished fractional-rungs file (Nov 25).
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Lean_0_2_1__Rungs
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FractionalRungs

open CircleOp

/-! The corner dial a + b + k·a·b is the circle operation (called weighted mult-add before 1.0) `circK` of FusedAlgebra.Lean_0_1__Base;
  its commutative, associative, identity, lift, rescale and mirror laws are
  circK_comm, circK_assoc, circK_zero, circK_lift, circK_scale and circK_flip there. -/

/-- k = -1 is inclusion–exclusion: 1 - (1-a)(1-b) -/
theorem dial_or (a b : Int) : circK (-1) a b = 1 - (1 - a) * (1 - b) := by
  -- In moves (9.2.5): read the element as 1 − its slope on dial −1, carry the lift through.
  rw [← Moves.unstretch_neg_one (circK (-1) a b)]; view_as_composed_affine_maps [Moves.slope_view_as_affine_map_neg_one]
/-- three at once: layers of the cube weighted 1, k, k² (one per dimension) -/
theorem dial_three {R : Type} [Lean.Grind.CommSemiring R] (k a b c : R) :
    circK k (circK k a b) c = a + b + c + k * (a * b + b * c + c * a) + k * k * (a * b * c) := by
  unfold circK; constructive_ring
/-- KdV: Hirota's weight 1 - A = 4 k1 k2 / (k1+k2)², stated without division -/
theorem kdv_weight (k1 k2 : Int) :
    (k1 + k2) * (k1 + k2) - (k1 - k2) * (k1 - k2) = 4 * k1 * k2 := by constructive_ring

/-! ### Fusing (conjugating by x ↦ 1 + x) leaves the rungs below addition unchanged -/
def fuse (op : Nat → Nat → Nat) (a b : Nat) : Nat := op (a + 1) (b + 1) - 1

theorem fuse_succ (a b : Nat) : fuse (fun _ y => y + 1) a b = b + 1 := by unfold fuse; dsimp only; constructive_linarith
theorem fuse_max (a b : Nat) : fuse max a b = max a b := by unfold fuse; rw [Nat.add_max_add_right, Nat.add_sub_cancel]
theorem fuse_min (a b : Nat) : fuse min a b = min a b := by unfold fuse; rw [Nat.add_min_add_right, Nat.add_sub_cancel]
/-- addition is the first rung the shift touches -/
theorem fuse_add (a b : Nat) : fuse (· + ·) a b = a + b + 1 := by unfold fuse; dsimp only; constructive_linarith
theorem fuse_mul (a b : Nat) : fuse (· * ·) a b = a + b + a * b := by
  unfold fuse; dsimp only
  have : (a + 1) * (b + 1) = a + b + a * b + 1 := by constructive_ring
  constructive_linarith

end FractionalRungs
