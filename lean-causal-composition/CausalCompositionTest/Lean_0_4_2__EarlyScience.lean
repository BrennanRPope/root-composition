/-
  Tests of Lean_0_4_2__EarlyScience: the ray matrices of optics.
  Every value is worked out by hand: a ray at height h with angle t goes to (h, t − P·h) at a lens and to (h + d·t, t)
  over a gap. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_0_4_2__EarlyScience

open CircleOp SimpleLaws

-- A lens of power 2 bends each ray by −2 times its height; one of power 0 does nothing. A gap of 3 moves it by 3 times its angle.
#guard lens 2 = ⟨1, 0, -2, 1⟩
#guard lens 0 = .one
#guard gap 3 = ⟨1, 3, 0, 1⟩

-- Lens 2, a gap of 3, then lens 5: total power 2 + 5 − 3·2·5 = −23, so the bottom left entry is 23.
#guard ((lens 5).mul ((gap 3).mul (lens 2))) = ⟨-5, 3, 23, -14⟩
