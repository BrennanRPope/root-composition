/-
  Tests of Lean_4_1_2__TwistedBoosts: the boost on each dial, the twist and the sum of two half-velocities.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_2__TwistedBoosts

open TwistedBoosts

-- (1 − 2i)(3 + 4i) = 11 − 2i: the dot part 1·3 + 2·4 and the cross part 1·4 − 2·3.
#guard dot ⟨1, 2⟩ ⟨3, 4⟩ = 11
#guard cross ⟨1, 2⟩ ⟨3, 4⟩ = -2

-- The boost of 1 + 2i on the dials −1, 0 and 1: the bottom left entry is 1 − 2i, 0 and −1 + 2i.
#guard boost (-1) ⟨1, 2⟩ = ⟨1, ⟨1, 2⟩, ⟨1, -2⟩, 1⟩
#guard boost 0 ⟨1, 2⟩ = ⟨1, ⟨1, 2⟩, 0, 1⟩
#guard boost 1 ⟨1, 2⟩ = ⟨1, ⟨1, 2⟩, ⟨-1, 2⟩, 1⟩

-- Two boosts on dial −1: X = 1 + 11 and Y = 2, and the speeds add off the diagonal.
#guard boost (-1) ⟨1, 2⟩ * boost (-1) ⟨3, 4⟩ = ⟨⟨12, 2⟩, ⟨4, 6⟩, ⟨4, -6⟩, ⟨12, -2⟩⟩

-- The same X and Y from the sum's divisor, 1 + (1 − 2i)(3 + 4i) = 12 − 2i, and the size |α|² + q|β|² kept: 5 − 25.
#guard den (-1) ⟨1, 2⟩ ⟨3, 4⟩ = ⟨12, -2⟩
#guard sdet (-1) ⟨1, 2⟩ ⟨3, 4⟩ = -20

-- The shape on dial 1: −(3 − 4i) below, and the conjugate of 1 + 2i at the bottom right.
#guard shape 1 ⟨1, 2⟩ ⟨3, 4⟩ = ⟨⟨1, 2⟩, ⟨3, 4⟩, ⟨-3, 4⟩, ⟨1, -2⟩⟩

-- Half-velocities a half along each axis, on dial −1: den = 1 + i/4 has squared norm 17/16. The two orders give
-- (10 + 6i)/17 and (6 + 10i)/17, and the twist (15 − 8i)/17 turns the second into the first.
#guard den (-1) ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ = ⟨1, 1 / 4⟩
#guard oplus (-1) ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ = ⟨10 / 17, 6 / 17⟩
#guard oplus (-1) ⟨0, 1 / 2⟩ ⟨1 / 2, 0⟩ = ⟨6 / 17, 10 / 17⟩
#guard twist (-1) ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ = ⟨15 / 17, -8 / 17⟩

-- The edge: at rest nothing twists, and the sum gives the other speed back.
#guard twist (-1) 0 ⟨0, 1 / 2⟩ = 1
#guard oplus (-1) 0 ⟨0, 1 / 2⟩ = ⟨0, 1 / 2⟩
