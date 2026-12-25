/-
  4.4.36 Content in the size tick: one statement per patch
  ========================================================

  Companion: the README.md one folder up and its checks.py (K1, K2). Core Lean only (no mathlib), no `sorry`, no
  real numbers, no choice, no new axiom.

  What is stated: sizes are given on a grid of light rays, size i j after i light steps to the right and j to the left.
    1. Added over a patch of m by n cells, next + before − right − left leaves only the patch's four corners.
    2. So if every cell obeys next = left + right − before − c·turns, the corner sum of every patch is −c times the
       turns inside it; and with no turns the corners balance.
  Status: a draft, not yet compiled.
-/
import FusedAlgebra.Topics.Lean_0_3_1__E

namespace ContentInTheTick

open CircleOp.E

variable {α : Type} [Lean.Grind.CommRing α]

/-- What one light cell adds: next + before − right − left.
In plain words: how far the cell is from flat.
Formally: the mixed second difference of the size at (i, j). -/
def cellBend (size : Nat → Nat → α) (i j : Nat) : α :=
  size (i + 1) (j + 1) + size i j - size (i + 1) j - size i (j + 1)

/-- One row of cells leaves its two ends. -/
theorem row_of_cells (size : Nat → Nat → α) (m j : Nat) :
    rsum (fun i => cellBend size i j) m = (size m (j + 1) - size m j) - (size 0 (j + 1) - size 0 j) := by
  rw [← rsum_telescope (fun i => size i (j + 1) - size i j) m]
  exact rsum_congr m fun i _ => by unfold cellBend; constructive_ring

/-- **Only the corners are left.** Over a patch of m by n cells the bends add up to last + first − right − left. -/
theorem patch_leaves_corners (size : Nat → Nat → α) (m n : Nat) :
    rsum (fun j => rsum (fun i => cellBend size i j) m) n = size m n + size 0 0 - size m 0 - size 0 n := by
  rw [rsum_congr n fun j _ => row_of_cells size m j]
  rw [rsum_sub (fun j => size m (j + 1) - size m j) (fun j => size 0 (j + 1) - size 0 j) n]
  rw [rsum_telescope (fun j => size m j) n, rsum_telescope (fun j => size 0 j) n]
  constructive_ring

/-- **The bend of a patch is −c times the content turns inside it**, for every size, patch and set of turns, once each
cell obeys next = left + right − before − c·turns. -/
theorem patch_bend_eq_turns_inside (size turns : Nat → Nat → α) (c : α)
    (tick : ∀ i j, size (i + 1) (j + 1) = size i (j + 1) + size (i + 1) j - size i j - c * turns i j) (m n : Nat) :
    size m n + size 0 0 - size m 0 - size 0 n = -c * rsum (fun j => rsum (fun i => turns i j) m) n := by
  rw [← patch_leaves_corners size m n, ← rsum_mul (-c)]
  refine rsum_congr n fun j _ => ?_
  rw [← rsum_mul (-c)]
  refine rsum_congr m fun i _ => ?_
  unfold cellBend; rw [tick i j]; constructive_ring

end ContentInTheTick
