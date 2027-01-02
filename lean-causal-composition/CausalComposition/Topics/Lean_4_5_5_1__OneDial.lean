/-
  4.5.5.1 Why only one complex dial?
  ==================================

  Companion: topics/4__gravity/4_5_5__spin-networks/4_5_5_1__one-dial/README.md, checks.py and
  figures.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `grind` does the ring
  arithmetic; `decide` does the integer quaternion witness.

  The question (Dec 1, 2026): why would there be only one single complex dial?
  Page 4.5.5 found that only 3 + 1 has a Lorentz algebra that is one complex dial. This page
  asks which number system the dial lives in, and why. What is proved here:

    1. The split-complex law is two plain laws (`split_law_u`, `split_law_v`): with values
       x + y·u, u² = 1, and a real dial k, the coordinates x + y and x − y each compose by the
       plain law. A split dial is two dials. Its wall has two lines because (1 + u)(1 − u) = 0
       (`split_zero_divisor`).
    2. Complex sizes multiply (`complex_size`): |zw|² = |z|²|w|², written out over any
       commutative ring. Over the reals a complex lift is zero only at one point.
    3. A quaternion dial breaks the operation's grouping (`quat_law_not_grouped`): with k = i,
       a = j, b = c = 1 the two bracketings differ (by −2j); quaternions do not commute
       (`quat_ij_ne_ji`). So the operation keeps its grouping on quaternion values only with a dial
       that commutes with everything, which is a real dial.

  What is not proved here: the classification of the motions that keep an axis (checked in
  checks.py, A1), that turns about an axis in d ≥ 4 space directions do not commute (R1a), the
  general identity (a∘b)∘c − a∘(b∘c) = k(ka − ak)bc (R1b, numerically), and that past and
  future come apart only with one time direction (R2c). Those are standard facts, checked there.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace OneDial

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- Split-complex values x + y·u with u² = 1 and a real dial k: the coordinate x + y composes by
    the plain law. -/
theorem split_law_u (k a1 a2 b1 b2 : R) :
    (a1 + b1 + k * (a1 * b1 + a2 * b2)) + (a2 + b2 + k * (a1 * b2 + a2 * b1))
      = circK k (a1 + a2) (b1 + b2) := by
  unfold circK; constructive_ring

/-- ... and so does x − y, on its own: the split law is two plain laws side by side. -/
theorem split_law_v (k a1 a2 b1 b2 : R) :
    (a1 + b1 + k * (a1 * b1 + a2 * b2)) - (a2 + b2 + k * (a1 * b2 + a2 * b1))
      = circK k (a1 - a2) (b1 - b2) := by
  unfold circK; constructive_ring

/-- (1 + u)(1 − u) = 0 for u² = 1: the split numbers have zero divisors, so the operation's wall is a
    pair of lines, not a point. -/
theorem split_zero_divisor : (1 : R) * 1 + 1 * (-1) = 0 ∧ (1 : R) * (-1) + 1 * 1 = 0 :=
  ⟨by constructive_ring, by constructive_ring⟩

/-- Complex sizes multiply: (x1² + y1²)(x2² + y2²) is the size of the product. -/
theorem complex_size (x1 y1 x2 y2 : R) :
    (x1 * x2 - y1 * y2) * (x1 * x2 - y1 * y2) + (x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)
      = (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
  constructive_ring

/-- Integer quaternions (w, x, y, z) = w + x·i + y·j + z·k. -/
def qmul (p q : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := p; let (e, f, g, h) := q
  (a * e - b * f - c * g - d * h,
   a * f + b * e + c * h - d * g,
   a * g - b * h + c * e + d * f,
   a * h + b * g - c * f + d * e)

def qadd (p q : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := p; let (e, f, g, h) := q
  (a + e, b + f, c + g, d + h)

/-- The operation with a quaternion dial: a ∘ b = a + b + (k a) b. -/
def circQ (k : Int × Int × Int × Int) : Int × Int × Int × Int → Int × Int × Int × Int → Int × Int × Int × Int :=
  @CircleOp.composeWithCrossTerm _ ⟨qadd⟩ fun a b => qmul (qmul k a) b

/-- i j = k but j i = −k. -/
theorem quat_ij_ne_ji : qmul (0, 1, 0, 0) (0, 0, 1, 0) ≠ qmul (0, 0, 1, 0) (0, 1, 0, 0) := by
  decide

/-- With the dial k = i, a = j and b = c = 1, (a ∘ b) ∘ c = 2 + i + 2k and a ∘ (b ∘ c) = 2 + i + 2j + 2k:
    the operation does not group. -/
theorem quat_law_not_grouped :
    circQ (0, 1, 0, 0) (circQ (0, 1, 0, 0) (0, 0, 1, 0) (1, 0, 0, 0)) (1, 0, 0, 0) = (2, 1, 0, 2) ∧
    circQ (0, 1, 0, 0) (0, 0, 1, 0) (circQ (0, 1, 0, 0) (1, 0, 0, 0) (1, 0, 0, 0)) = (2, 1, 2, 2) := by
  decide

end OneDial
