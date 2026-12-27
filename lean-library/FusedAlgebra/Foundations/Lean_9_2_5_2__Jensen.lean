/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Jensen: Jensen's inequality, in moves (tree 9.2.5.2)
  ============================================================================================

  Step two of the showcase (Dec 10, 2026), taken in the order Rouché, Brouwer, Jensen: proofs mostly covered by the
  moves.

  The picture. A bowl-shaped curve has a straight line touching it at the average point and lying under it
  everywhere else. Averaging can't lift a point above the curve's floor: each value of φ sits on or above the line,
  so their weighted average sits on or above the line's average, and the line's average is the line at the average
  point. Together that is **yield weighted average on same side of line** with a slanted floor (its line setting,
  `yield_bound_by_line`). So the average of φ is at least φ of the average.

  Assumption choice: convexity is taken as "a line under the curve at the average point" (a supporting line), not
  the chord form; for convex functions on an interval the two agree, but getting the line from chords needs a limit
  of slopes, which the finite rational core doesn't build. Known math: Jensen (1906); the supporting-line proof is
  standard. Core Lean 4 only (no mathlib, no `sorry`, no axiom of choice); stated over any ordered field.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_1__Curves
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
namespace Moves.Jensen
open Lean.Grind Moves.Curves

section Jensen
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- The line setting of **yield weighted average on same side of line** (was the candidate yield bound by line, merged
    Dec 13, 2026): if every point (x, φ x) sits on or above the line y = s·x + b, the weighted
    average point does too. Mathlib: `ConvexOn.map_sum_le` (Jensen; a line needs no convexity). -/
theorem yield_bound_by_line (φ : K → K) (s b : K) (l : List (K × K)) (hw : ∀ q ∈ l, 0 ≤ q.1)
    (h : ∀ q ∈ l, s * q.2 + b ≤ φ q.2) : s * wsum l + b * wtot l ≤ wsum (mapv φ l) :=
  yield_weighted_average_on_same_side_of_line .above φ s b l hw h

/-- **Jensen's inequality, by a line under the curve**: if the line y = φ(m) + s·(x − m) touches φ at the average m
    and stays under it, the average of φ is at least φ of the average. -/
theorem jensen (φ : K → K) (l : List (K × K)) (hw : ∀ q ∈ l, 0 ≤ q.1) (m s : K)
    (hm : wsum l = m * wtot l) (hs : ∀ x, φ m + s * (x - m) ≤ φ x) :
    φ m * wtot l ≤ wsum (mapv φ l) := by
  have k := yield_bound_by_line φ s (φ m - s * m) l hw (fun q _ => by
    have := hs q.2
    rw [show φ m + s * (q.2 - m) = s * q.2 + (φ m - s * m) by constructive_ring] at this; exact this)
  rw [hm, show s * (m * wtot l) + (φ m - s * m) * wtot l = φ m * wtot l by constructive_ring] at k; exact k

/-- The plain proof, for the side-by-side: one induction that carries the line and the weights together. -/
theorem jensen_plain (φ : K → K) (m s : K) (hs : ∀ x, φ m + s * (x - m) ≤ φ x) :
    ∀ l : List (K × K), (∀ q ∈ l, 0 ≤ q.1) → s * wsum l + (φ m - s * m) * wtot l ≤ wsum (mapv φ l)
  | [] => fun _ => by
    show s * 0 + (φ m - s * m) * 0 ≤ 0
    exact OrderedFieldFacts.le_of_eq (by constructive_ring)
  | q :: l => fun hw => by
    have ih := jensen_plain φ m s hs l (fun r hr => hw r (List.mem_cons_of_mem _ hr))
    have h1 : q.1 * (φ m + s * (q.2 - m)) ≤ q.1 * φ q.2 :=
      yield_product_monotone_in_one_input .weak .second (hs q.2) (hw q List.mem_cons_self)
    show s * (q.1 * q.2 + wsum l) + (φ m - s * m) * (q.1 + wtot l) ≤ q.1 * φ q.2 + wsum (mapv φ l)
    rw [show s * (q.1 * q.2 + wsum l) + (φ m - s * m) * (q.1 + wtot l) =
      q.1 * (φ m + s * (q.2 - m)) + (s * wsum l + (φ m - s * m) * wtot l) by constructive_ring]
    constructive_linarith

/-- Worked case: φ(x) = x², with the line of slope 2m at m. Jensen then says the weighted average of the squares is
    at least the square of the average (the spread can't be negative). -/
theorem jensen_square (l : List (K × K)) (hw : ∀ q ∈ l, 0 ≤ q.1) (m : K) (hm : wsum l = m * wtot l) :
    m * m * wtot l ≤ wsum (mapv (fun x => x * x) l) :=
  jensen (fun x => x * x) l hw m (2 * m) hm (fun x => by
    have := OrderedFieldFacts.mul_self_nonneg (x - m)
    show m * m + 2 * m * (x - m) ≤ x * x
    rw [show x * x = m * m + 2 * m * (x - m) + (x - m) * (x - m) by constructive_ring]
    constructive_linarith)

end Jensen

example : (5 : Rat) * 5 * wtot ([(1, 3), (1, 7)] : List (Rat × Rat)) ≤ wsum (mapv (fun x : Rat => x * x) ([(1, 3), (1, 7)] : List (Rat × Rat))) :=
  jensen_square ([(1, 3), (1, 7)] : List (Rat × Rat)) (by decide) 5 (by decide +kernel)

end Moves.Jensen
