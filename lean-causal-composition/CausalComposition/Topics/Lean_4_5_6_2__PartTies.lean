/-
  4.5.6.2 Meetings that tie only in part: what can change the tie of a stretch
  ============================================================================

  Companion: topics/4__gravity/4_5_6__shared-records/4_5_6_2__part-ties/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The picture. A row of cells holds a record C: how full each cell is, and how strongly each pair of cells is linked. P picks
  out a stretch of the row. The links that run out of the stretch, `cut`, add up to an exact stand-in for its tie, free of logarithms:
  the spread in how much the stretch holds. (The page's entropy needs a logarithm, so it is checked by computer there; the
  same argument covers it.)

  One argument for every row, length and strength: the only facts used are that a trace adds up and doesn't care about
  the order of two factors.

  A. `tie_unchanged_by_steps_on_one_side`: anything that can be undone and doesn't carry over the edge leaves the cut
     unchanged. So no clump of extra meetings inside a stretch can show in its tie, however partly they tie.
  B. `cut_is_spread_of_settled_row`: when the whole row is settled (C C = C), the links cut are the spread within.
  C. `spread_first_law`: adding a clump D changes the spread by a part that is in proportion to D and a part of second order in D.

  Known: the count statistics of free fermions (Klich and Levitov 2009) and the invariance of entanglement under local
  reversible steps. See the page's Known vs new.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace PartTies

open Lean.Grind

variable {R S : Type} [Ring R] [CommRing S]

/-- **A trace:** it adds up, and doesn't care which of two factors comes first.
Plain words: the total of a square table along its diagonal. Formal: t(a + b) = t a + t b and t(ab) = t(ba). -/
structure Trace (t : R → S) : Prop where
  add : ∀ a b, t (a + b) = t a + t b
  swap : ∀ a b, t (a * b) = t (b * a)

/-- The links that run out of the stretch P, added up: t(P C (1 − P) C). -/
def cut (t : R → S) (P C : R) : S := t (P * C * ((1 - P) * C))

/-- The spread in how much the stretch holds: t(P C) − t(P C P C). -/
def spread (t : R → S) (P C : R) : S := t (P * C) - t (P * C * (P * C))

/-- Adding a step and then its undo leaves things as they were: (x + y) + (−y) = x. -/
theorem add_then_undo (x y : R) : (x + y) + -y = x := by
  rw [Semiring.add_assoc, Semiring.add_comm y, Ring.neg_add_cancel, Semiring.add_zero]

/-- **What happens on one side of the edge doesn't change the tie.**
Plain words: let the cells inside a stretch meet as often and as partly as you like, as long as it can be undone and nothing
crosses the edge; the links cut at the edge stay the same in total.
Formal: V' V = 1 and P V = V P, so cut(V C V') = cut(C). -/
theorem tie_unchanged_by_steps_on_one_side {t : R → S} (ht : Trace t) {P V V' : R} (C : R)
    (undo : V' * V = 1) (h : P * V = V * P) :
    cut t P (V * C * V') = cut t P C := by
  have q : (1 - P) * V = V * (1 - P) := by
    have back : (1 - P) + P = 1 := by
      rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]
    have l : (1 - P) * V + P * V = V := by rw [← Semiring.right_distrib, back, Semiring.one_mul]
    have r : V * (1 - P) + P * V = V := by rw [h, ← Semiring.left_distrib, back, Semiring.mul_one]
    calc (1 - P) * V = ((1 - P) * V + P * V) + -(P * V) := (add_then_undo _ _).symm
      _ = (V * (1 - P) + P * V) + -(P * V) := by rw [l, r]
      _ = V * (1 - P) := add_then_undo _ _
  have a : P * (V * C * V') * ((1 - P) * (V * C * V')) = V * (P * C * ((1 - P) * C) * V') := by
    calc P * (V * C * V') * ((1 - P) * (V * C * V'))
        = (P * V) * C * V' * (((1 - P) * V) * C * V') := by simp only [Semiring.mul_assoc]
      _ = V * P * C * (V' * V) * ((1 - P) * C * V') := by rw [h, q]; simp only [Semiring.mul_assoc]
      _ = V * (P * C * ((1 - P) * C) * V') := by rw [undo, Semiring.mul_one]; simp only [Semiring.mul_assoc]
  unfold cut
  rw [a, ht.swap, Semiring.mul_assoc, undo, Semiring.mul_one]

/-- **The links cut are the spread within, for a settled row.**
Formal: if C C = C then t(P C (1 − P) C) = t(P C) − t(P C P C). -/
theorem cut_is_spread_of_settled_row {t : R → S} (ht : Trace t) (P : R) {C : R} (settled : C * C = C) :
    cut t P C = spread t P C := by
  have e : P * C * ((1 - P) * C) + P * C * (P * C) = P * C := by
    rw [← Semiring.left_distrib, ← Semiring.right_distrib, Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel,
      Semiring.add_zero, Semiring.one_mul, Semiring.mul_assoc, settled]
  have f := ht.add (P * C * ((1 - P) * C)) (P * C * (P * C))
  rw [e] at f
  unfold cut spread; rw [f]; constructive_ring

/-- **The first law for the spread, exactly.**
Plain words: add a clump D to the row. The spread changes by a part in proportion to the clump, set by the empty row
alone, less a part that is second order in the clump, so small clumps count in proportion and large ones don't.
Formal: spread(C + D) = spread(C) + (t(P D) − 2 t(P C P D)) − t(P D P D). -/
theorem spread_first_law {t : R → S} (ht : Trace t) (P C D : R) :
    spread t P (C + D) = spread t P C + (t (P * D) - 2 * t (P * C * (P * D))) - t (P * D * (P * D)) := by
  unfold spread
  rw [Semiring.left_distrib, ht.add, Semiring.left_distrib, Semiring.right_distrib, Semiring.right_distrib,
    ht.add, ht.add, ht.add, ht.swap (P * D) (P * C)]
  constructive_ring

end PartTies
