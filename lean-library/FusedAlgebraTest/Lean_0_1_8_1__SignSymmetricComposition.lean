/-
  Tests of Lean_0_1_8_1__SignSymmetricComposition: the operation read so that a loss mirrors a gain.
  A gain keeps its number on the dial, and a loss x becomes x/(1 + k·|x|). How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_8_1__SignSymmetricComposition

open SignSymmetric Moves

-- The loss and the gain of a number: how far it is below 0, and how far above.
#guard negPart (-3 : Fraction) = 3
#guard negPart (3 : Fraction) = 0
#guard negPart (0 : Fraction) = 0
#guard negPart (1 / 2 : Fraction) = 0
#guard negPart (-1 / 2 : Fraction) = 1 / 2
#guard posPart (3 : Fraction) = 3
#guard posPart (-3 : Fraction) = 0
#guard posPart (0 : Fraction) = 0

/-! ## Inside the walls -/

private instance (k x : Fraction) : Decidable (InsideWalls k x) := by unfold InsideWalls; infer_instance

-- On dial −1 the walls are at 1 and −1, and a number on a wall isn't inside. On dial −2 they are at 1/2 and −1/2.
#guard InsideWalls (-1 : Fraction) (1 / 2)
#guard InsideWalls (-1 : Fraction) (-1 / 2)
#guard ¬ InsideWalls (-1 : Fraction) 1
#guard ¬ InsideWalls (-1 : Fraction) (-1)
#guard InsideWalls (-2 : Fraction) (1 / 3)
#guard ¬ InsideWalls (-2 : Fraction) (3 / 4)
#guard ¬ InsideWalls (-2 : Fraction) (-3 / 4)
-- On a dial above 0 there are none.
#guard InsideWalls (1 : Fraction) (-5)
#guard InsideWalls (1 : Fraction) 5

/-! ## To the dial and back -/

-- A gain of 3 stays 3. A loss of 3 is −3/(1 + 3k): −3/4 on dial 1, −3/7 on dial 2, and −3 on dial 0, where nothing bends.
#guard toDial (1 : Fraction) 3 = 3
#guard toDial (1 : Fraction) (-3) = -3 / 4
#guard toDial (2 : Fraction) (-3) = -3 / 7
#guard toDial (0 : Fraction) (-3) = -3
#guard toDial (1 : Fraction) 0 = 0
-- On dial −1 a loss of 1/2 is −(1/2)/(1/2) = −1. A loss of 1 stands at the wall: it divides by 0, which gives 0 by convention.
#guard toDial (-1 : Fraction) (-1 / 2) = -1
#guard toDial (-1 : Fraction) (-1) = 0

-- The way back from each: u/(1 − k·|u|) for a loss.
#guard ofDial (1 : Fraction) 3 = 3
#guard ofDial (1 : Fraction) (-3 / 4) = -3
#guard ofDial (2 : Fraction) (-3 / 7) = -3
#guard ofDial (0 : Fraction) (-3) = -3
#guard ofDial (1 : Fraction) 0 = 0
#guard ofDial (-1 : Fraction) (-1) = -1 / 2
-- −1 is the wall of dial 1, and no loss stands for it. It divides by 0 too.
#guard ofDial (1 : Fraction) (-1) = 0

/-! ## Composing gains and losses -/

-- Two gains compose as on the dial, 2 + 3 + 6 = 11, and two losses mirror them.
#guard signSymmetricComp (1 : Fraction) 2 3 = 11
#guard signSymmetricComp (1 : Fraction) (-2) (-3) = -11
-- A gain of 2 and a loss of 3: 2 ∘ (−3/4) = −1/4 on the dial, which stands for a loss of 1/3. In the other order, the same.
#guard signSymmetricComp (1 : Fraction) 2 (-3) = -1 / 3
#guard signSymmetricComp (1 : Fraction) (-3) 2 = -1 / 3
-- A gain of 3 and a loss of 2: on dial 2, 3 ∘ (−2/5) = 1/5; on dial 0 it is plain adding.
#guard signSymmetricComp (2 : Fraction) 3 (-2) = 1 / 5
#guard signSymmetricComp (0 : Fraction) 3 (-2) = 1
-- On dial −1, 1/2 for and 1/3 against: −1/3 becomes −1/2, and 1/2 ∘ (−1/2) = 1/4.
#guard signSymmetricComp (-1 : Fraction) (1 / 2) (-1 / 3) = 1 / 4
-- A loss of 3 undoes a gain of 3, and 0 changes nothing.
#guard signSymmetricComp (2 : Fraction) 3 (-3) = 0
#guard signSymmetricComp (2 : Fraction) (-3) 0 = -3

-- The undo a number carries on dial 2: for a gain of 3 it is −3/7, and for a loss of 3 it is 3.
#guard (undoOfToDial (insideWalls_of_dial_nonneg (k := (2 : Fraction)) (by decide) 3)).inverse = -3 / 7
#guard (undoOfToDial (insideWalls_of_dial_nonneg (k := (2 : Fraction)) (by decide) (-3))).inverse = 3
