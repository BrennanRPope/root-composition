/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Brouwer: Brouwer's fixed point theorem in the plane, in moves (tree 9.2.5.2)
  ===================================================================================================================

  Step two of the showcase (Dec 10, 2026), taken in the order Rouché, Brouwer, Jensen; proofs mostly covered by our moves.

  The winding proof. If f maps the disc into itself with no fixed point, its move g(w) = f(w) − w is never zero. On
  the rim, g points inward, within 90° of −z (`rim_inward`, one split of |f(z) − z|²), so by Rouché's own bound
  through linear interpolation (`rouche_through_linear_interpolation`) g turns round the rim as −z does: once. Shrinking the rim to the centre through
  frames (`rouche_frames`) keeps that turn count, but at the centre g is a single point's move, which turns zero times
  (`yield_winding_number_of_constant_loop_equal_zero`, new candidate). One against zero.

  Discrete form: the rim and the shrinking circles are sampled, and "f moves nearby points nearly the same way" is
  the hypothesis that every frame is a fine curve and neighbouring frames are within 45°; so the conclusion reads
  "some sampled point is fixed, or the sampling is too coarse". Known math: Brouwer (1910); the winding proof in the
  plane is standard. Core Lean 4 only (no mathlib, no `sorry`, no axiom of choice); stated over any ordered field.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Brouwer

open Lean.Grind Moves.Shortcuts Moves.Roots Moves.Animate Moves.Rouche

section Brouwer
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] OrderedFieldFacts.decLtOfDecLE

theorem pos_of_ne {w : K × K} (h : ¬(w.1 = 0 ∧ w.2 = 0)) : 0 < size2 w := by
  rcases OrderedFieldFacts.lt_or_eq_of_le (size2_nonneg w) with h1 | h1
  · exact h1
  · have e := size2_eq_zero h1.symm
    exact absurd (by rw [e]; exact ⟨rfl, rfl⟩) h

/-- On the rim, a map into the disc that moves the point pushes it inward: f(z) − z is within 90° of −z. By the
    split of |f(z) − z|² (polarization): 2·dot(−z, f(z) − z) = |z|² − |f(z)|² + |f(z) − z|². -/
theorem rim_inward {z w : K × K} (hd : size2 w ≤ size2 z) (hm : ¬((csub w z).1 = 0 ∧ (csub w z).2 = 0)) :
    0 < dot (smul (-1) z) (csub w z) := by
  have hp := pos_of_ne hm
  have e : 2 * dot (smul (-1) z) (csub w z) = size2 z - size2 w + size2 (csub w z) := by
    unfold dot smul csub size2; dsimp only; constructive_ring
  constructive_linarith

/-- **Brouwer's fixed point theorem in the plane, in moves (discrete form)**. Sample the rim of the disc at n points
    z i that go round the centre (−z turns a nonzero number of times), let f map those points into the disc, and
    shrink the rim to the centre through frames S R (the rim's moves f(z) − z), …, S 0 (a single point's move c).
    If every frame is a fine curve (so no sampled point is fixed) and neighbouring frames are within 45°, and the
    rim's straight-line interpolation to −z has enough fine frames, we reach a contradiction: some sampled point is fixed, or the sampling
    is too coarse. -/
theorem brouwer {n R N : Nat} (hN : 0 < N) (f : K × K → K × K) (z : Nat → K × K) (c : K × K)
    (hturn : turnSum 8 n (reading (fun i => smul (-1) (z i))) ≠ 0)
    (hdisc : ∀ i < n, size2 (f (z i)) ≤ size2 (z i))
    (S : Nat → Nat → K × K) (hSR : ∀ i, S R i = csub (f (z i)) (z i)) (hS0 : ∀ i, S 0 i = c)
    (hSfine : ∀ r ≤ R, FineCurve n (S r)) (hSnear : ∀ r < R, ∀ i < n, CloseWithinEighthTurn (S r i) (S (r + 1) i))
    (hBfine : ∀ j ≤ N, FineCurve n (fun i => interpolate_linearly N j (smul (-1) (z i)) (csub (f (z i)) (z i))))
    (hRoom : ∀ i < n, Room N (smul (-1) (z i)) (csub (f (z i)) (z i))) : False := by
  -- the rim: the moves turn as −z does (Rouché through linear interpolation)
  have rim := rouche_through_linear_interpolation (f := fun i => csub (f (z i)) (z i)) (g := fun i => smul (-1) (z i)) hN hBfine
    (fun i hi => rim_inward (hdisc i hi) (by have := (hSfine R (Nat.le_refl R) i hi).1; rw [hSR] at this; exact this))
    hRoom
  -- the shrink: the moves turn as a single point's move does, which is not at all
  have shrink := rouche_frames S R hSfine hSnear
  have e0 : reading (S 0) = fun _ => oct c := by funext i; unfold reading; rw [hS0]
  have eR : reading (S R) = reading (fun i => csub (f (z i)) (z i)) := by funext i; unfold reading; rw [hSR]
  rw [e0, yield_winding_number_of_constant_loop_equal_zero (by decide), eR, rim] at shrink
  exact hturn shrink
end Brouwer

end Moves.Brouwer
