/-
  4.4.23 The two-way dial: geometry and content moving each other, proved
  ========================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_23__two-way-dial/README.md and its
  checks.py, which checked these on numbers first (T1, T4, T5, T6, T7). Core Lean
  4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.

  The two-way rule writes each cell's value a and dial k in two halves:
    values:  a(t+1) = a_left ∘ undo(a(t−1)) ∘ a_right, composed on the dial k(t)
    dials:   k(t+1) = k_left ∘ undo(k(t−1)) ∘ k_right, composed on the value a(t) as the dial
  Both halves are one shape: the operation ∘_c on one dial c. Undo needs an inverse of the lift
  1 + c·x; it is passed in explicitly (xi with (1 + c·x)·xi = 1), so everything holds in any
  commutative ring.

  What is proved here (the page's T labels in brackets):

    1. Value and dial are the same kind of thing [T1]: 1 + k·a = 1 + a·k, and dials compose
       by the operation with a value as the dial: 1 + a·(k ∘_a j) = (1 + a·k)(1 + a·j).
    2. One half of a write satisfies new ∘ old = left ∘ right on its dial [T4]: the write
       n = l ∘ undo(o) ∘ r gives n ∘_c o = l ∘_c r.
    3. It reads back [T4]: from n ∘_c o = l ∘_c r and an inverse of n's lift, the old entry is
       o = (l ∘_c r) ∘_c undo(n). Every write undoes exactly.
    4. No arrow [T6]: the relation new ∘ old = left ∘ right is symmetric in new and old, so the
       rows read backward obey the same rule, with no undo and no mirror.
    5. One dial in, one dial out [T7]: if the dial half sees k0 in both neighbours and in the
       old entry, the new dial is k0 (given an inverse of the lift 1 + a·k0). A uniform dial
       never moves, and the value half is then the 4.4.20 log on that dial.
    6. The dial pushes back [T5]: over the integers, two cells whose neighbours and old entry
       are the same (value 1, value 1, value 0), but whose own dials are 1 and 2, get next
       lifts 4 and 9. In 4.4.22's one-way rule (`WrittenDial.climb_runs_alone`) equal slopes
       always give equal next slopes.

  What is not proved here, and why:
    - That at first order the two halves are two free waves (T9), and that a smooth start
      grows no clumps (T10): an exact limit check and a floating-point run, kept as checks.
    - That the whole matrix slope runs alone on maps of the plane (T11): it is the textbook
      fact that the linear part of an affine map is a homomorphism, checked on numbers.
    - The light cone (T8): C28's `light_cone` covers rules of this local shape.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

namespace TwoWayDial

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

section Ring
variable {R : Type} [CommRing R]

/-- The undo of x on dial c, given an inverse xi of its slope 1 + c·x: the one that `InvertibleOnDial.ofSlopeInverse` carries (page 0.1.8),
    written out. -/
def undoK (x xi : R) : R := -(x * xi)

/-- 1. Value and dial are the same kind of thing: the lift reads the same either way, and
    dials compose under the operation with a value as the dial. -/
theorem duality (a k j : R) :
    (1 + k * a = 1 + a * k) ∧ (1 + a * circK a k j = (1 + a * k) * (1 + a * j)) := by
  constructor
  · constructive_ring
  · exact slope_of_circK_equal_product_of_slopes a k j

/-- The undo really undoes: o ∘_c undo(o) = 0. -/
theorem undo_cancel (c o oi : R) (h : (1 + c * o) * oi = 1) : circK c o (undoK o oi) = 0 :=
  (InvertibleOnDial.ofSlopeInverse c o oi h).comp_inverse

/-- 2. One half of a write: n = (l ∘_c undo(o)) ∘_c r satisfies n ∘_c o = l ∘_c r. -/
theorem write_relation (c l r o oi : R) (h : (1 + c * o) * oi = 1) :
    circK c (circK c (circK c l (undoK o oi)) r) o = circK c l r := by
  rw [circK_assoc c _ r o, circK_comm c r o, ← circK_assoc]
  exact congrArg (circK c · r) (comp_differenceOnDial l (InvertibleOnDial.ofSlopeInverse c o oi h))

/-- 3. It reads back: if n ∘_c o = l ∘_c r and n's lift has an inverse ni, the old entry is
    (l ∘_c r) ∘_c undo(n). -/
theorem reads_back (c l r n o ni : R) (h : (1 + c * n) * ni = 1)
    (hw : circK c n o = circK c l r) :
    o = circK c (circK c l r) (undoK n ni) :=
  eq_differenceOnDial_of_comp_eq (InvertibleOnDial.ofSlopeInverse c n ni h) ((circK_comm c o n).trans hw)

/-- 4. No arrow: the write relation is symmetric in the new and the old entry, so the record
    read backward (nothing undone, nothing mirrored) obeys the same rule. -/
theorem time_symmetric (c l r n o : R) :
    circK c n o = circK c l r ↔ circK c o n = circK c l r :=
  ⟨fun h => by rw [← circK_comm c n o]; exact h, fun h => by rw [circK_comm c n o]; exact h⟩

/-- 5. One dial in, one dial out: when the dial half (composed on the value a) sees the
    dial k0 in both neighbours and in the old entry, the new dial is k0. -/
theorem fixed_dial_stays (a k0 kn u : R) (h : (1 + a * k0) * u = 1)
    (hw : circK a kn k0 = circK a k0 k0) : kn = k0 :=
  (InvertibleOnDial.ofSlopeInverse a k0 u h).cancel_right hw

/-- 5'. The same through the write itself: k0 ∘ undo(k0) ∘ k0 = k0 on any dial a. -/
theorem fixed_dial_write (a k0 u : R) (h : (1 + a * k0) * u = 1) :
    circK a (circK a k0 (undoK k0 u)) k0 = k0 :=
  comp_differenceOnDial k0 (InvertibleOnDial.ofSlopeInverse a k0 u h)

end Ring

/-- 6. The dial pushes back on the climb. Neighbours with value 1 and an old entry with
    value 0 (lift 1, so its undo is 0): on the cell's dial 1 the next value is 1 ∘_1 1 = 3,
    lift 4; on dial 2 it is 1 ∘_2 1 = 4, lift 9. The cell's own slope can be the same in
    both (give it value 0), so equal slopes everywhere, different dial, different climb. -/
theorem climb_feels_dial :
    1 + (1 : Int) * circK 1 (circK 1 1 0) 1 = 4 ∧
    1 + (2 : Int) * circK 2 (circK 2 1 0) 1 = 9 := by
  unfold circK; constructor <;> constructive_ring

end TwoWayDial
