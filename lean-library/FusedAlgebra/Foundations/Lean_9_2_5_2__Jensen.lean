/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Jensen: Jensen's inequality, in moves (tree 9.2.5.2)
  ============================================================================================

  Brennan, Dec 10, 2026 (call): step two of the showcase, "Rouché first, then Brouwer, then Jensen" (his order as the
  thread took it); proofs mostly covered by our moves.

  The picture. A bowl-shaped curve has a straight line touching it at the average point and lying under it
  everywhere else. Averaging can't lift a point above the curve's floor: each value of φ sits on or above the line,
  so their weighted average sits on or above the line's average, and the line's average is the line at the average
  point. Together that is the hull move with a slanted floor (`yield_bound_by_line`, new candidate, built from
  `yield_bound_by_hull_below` and `wsum_line`). So the average of φ is at least φ of the average.

  Assumption choice: convexity is taken as "a line under the curve at the average point" (a supporting line), not
  the chord form; for convex functions on an interval the two agree, but getting the line from chords needs a limit
  of slopes, which the finite rational core doesn't build. Known math: Jensen (1906); the supporting-line proof is
  standard. Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_1__Curves
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
namespace Moves.Jensen
open Lean.Grind Moves.Curves

/-- Apply φ to every value, keeping the weights. -/
def mapv (φ : Rat → Rat) (l : List (Rat × Rat)) : List (Rat × Rat) := l.map (fun q => (q.1, φ q.2))

/-- **The line's average is the line at the average**: a weighted sum of y = s·x + b is s times the weighted sum
    of x plus b times the total weight. -/
theorem wsum_line (s b : Rat) : ∀ l : List (Rat × Rat), wsum (mapv (fun x => s * x + b) l) = s * wsum l + b * wtot l
  | [] => by simp only [mapv, List.map, wsum, wtot]; grind
  | q :: l => by
    have ih := wsum_line s b l
    simp only [mapv, List.map, wsum, wtot] at *; rw [ih]; grind

theorem wsum_sub (φ ψ : Rat → Rat) : ∀ l : List (Rat × Rat),
    wsum (mapv (fun x => φ x - ψ x) l) = wsum (mapv φ l) - wsum (mapv ψ l)
  | [] => by simp only [mapv, List.map, wsum]; grind
  | q :: l => by
    have ih := wsum_sub φ ψ l
    simp only [mapv, List.map, wsum] at *; rw [ih]; grind

theorem wtot_mapv (φ : Rat → Rat) : ∀ l : List (Rat × Rat), wtot (mapv φ l) = wtot l
  | [] => rfl
  | q :: l => by simp only [mapv, List.map, wtot] at *; rw [← wtot_mapv φ l]; rfl

/-- **Bound by a line** (new candidate): the hull move with a slanted floor. If every point (x, φ x) sits on or above
    the line y = s·x + b, the weighted average point does too. Proved as the hull move on the heights above the
    line, plus the line's average.
Mathlib: `ConvexOn.map_sum_le` (Jensen; a line needs no convexity). -/
theorem yield_bound_by_line (φ : Rat → Rat) (s b : Rat) (l : List (Rat × Rat)) (hw : ∀ q ∈ l, 0 ≤ q.1)
    (h : ∀ q ∈ l, s * q.2 + b ≤ φ q.2) : s * wsum l + b * wtot l ≤ wsum (mapv φ l) := by
  have k := yield_bound_by_hull_below 0 (mapv (fun x => φ x - (s * x + b)) l) (by
    intro q hq
    simp only [mapv, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨hw r hr, by have := h r hr; dsimp only; grind⟩)
  rw [wsum_sub, wsum_line, wtot_mapv] at k
  grind

/-- **Jensen's inequality, by a line under the curve**: if the line y = φ(m) + s·(x − m) touches φ at the average m
    and stays under it, the average of φ is at least φ of the average. -/
theorem jensen (φ : Rat → Rat) (l : List (Rat × Rat)) (hw : ∀ q ∈ l, 0 ≤ q.1) (m s : Rat)
    (hm : wsum l = m * wtot l) (hs : ∀ x, φ m + s * (x - m) ≤ φ x) :
    φ m * wtot l ≤ wsum (mapv φ l) := by
  have k := yield_bound_by_line φ s (φ m - s * m) l hw (fun q _ => by have := hs q.2; grind)
  rw [hm] at k; grind

/-- The plain proof, for the side-by-side: one induction that carries the line and the weights together. -/
theorem jensen_plain (φ : Rat → Rat) (m s : Rat) (hs : ∀ x, φ m + s * (x - m) ≤ φ x) :
    ∀ l : List (Rat × Rat), (∀ q ∈ l, 0 ≤ q.1) → s * wsum l + (φ m - s * m) * wtot l ≤ wsum (mapv φ l)
  | [] => fun _ => by simp only [mapv, List.map, wsum, wtot]; grind
  | q :: l => fun hw => by
    have ih := jensen_plain φ m s hs l (fun r hr => hw r (List.mem_cons_of_mem _ hr))
    have h1 := yield_product_monotone_in_one_input .weak .second (hs q.2) (hw q List.mem_cons_self)
    simp only [mapv, List.map, wsum, wtot] at *; grind

/-- Worked case: φ(x) = x², with the line of slope 2m at m. Jensen then says the weighted average of the squares is
    at least the square of the average (the spread can't be negative). -/
theorem jensen_square (l : List (Rat × Rat)) (hw : ∀ q ∈ l, 0 ≤ q.1) (m : Rat) (hm : wsum l = m * wtot l) :
    m * m * wtot l ≤ wsum (mapv (fun x => x * x) l) :=
  jensen (fun x => x * x) l hw m (2 * m) hm (fun x => by have := Moves.Missing.sq_nonneg (x - m); grind)

example : (5 : Rat) * 5 * wtot [(1, 3), (1, 7)] ≤ wsum (mapv (fun x => x * x) [(1, 3), (1, 7)]) :=
  jensen_square [(1, 3), (1, 7)] (by decide) 5 (by decide +kernel)

end Moves.Jensen
