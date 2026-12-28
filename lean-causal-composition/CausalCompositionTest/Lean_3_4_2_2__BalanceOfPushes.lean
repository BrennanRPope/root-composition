/-
  Tests for Lean_3_4_2_2__BalanceOfPushes: worked values, by hand.
-/
import CausalComposition.Topics.Lean_3_4_2_2__BalanceOfPushes

namespace BalanceOfPushes

open EvenHere TotalOfClocks

-- Stairs: 1 + 2 + 3 = 6. Below nought: (−3)(−2)/2 = 3, and 6 + 3 = 9 = 3². One step up costs 1, one down nothing.
#guard triangle 3 = 6
#guard triangle (-3) = 3
#guard [triangle 0, triangle 1, triangle (-1)] = [0, 1, 0]

-- Three clocks in a line, each linked to the next with strength one.
private def line (i j : Fin 3) : Int := if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
private def lineOnce (i j : Fin 3) : Int := if i.val + 1 = j.val then 1 else 0
-- They show 0 1 2, then 2 4 5. The ticks: 2·2 − 0 + (4 − 2) = 6; 2·4 − 1 + (2 − 4) + (5 − 4) = 6; 2·5 − 2 + (4 − 5) = 7.
private def rows : List (List Int) := [[0, 1, 2], [2, 4, 5], [6, 6, 7]]
private def shown (t : Nat) (j : Fin 3) : Int := (rows.getD t []).getD j.val 0
private def history (moved : Fin 3 → Int) (e : Fin 3 × Fin 3) : Int := shown e.1.val e.2 + if e.1.val = 1 then moved e.2 else 0
private def only (j : Fin 3) (by_how_much : Int) (i : Fin 3) : Int := if i = j then by_how_much else 0

#guard ∀ j, shown 2 j = 2 * shown 1 j - shown 0 j + 0 + pullOn line (shown 1) j

-- The middle clock in the middle: itself after, itself before, a neighbour then, a neighbour earlier, itself now.
#guard [((2 : Fin 3), (1 : Fin 3)), (0, 1), (1, 0), (0, 0), (1, 1)].map (eventStrength line ((1 : Fin 3), (1 : Fin 3))) = [1, 1, -1, 0, 0]
-- Counted once, only the step forward and the link as it is listed.
#guard [((2 : Fin 3), (1 : Fin 3)), (0, 1), (1, 0), (1, 2)].map (forwardLeg lineOnce ((1 : Fin 3), (1 : Fin 3))) = [1, 0, 0, -1]
#guard [((2 : Fin 3), (1 : Fin 3)), (0, 1), (1, 0), (1, 2)].map (bothWays (forwardLeg lineOnce) ((1 : Fin 3), (1 : Fin 3))) = [1, 1, -1, -1]

-- The four pushes on the middle clock in the middle: 6 − 4, 1 − 4, −(2 − 4), −(5 − 4). They come to nought.
#guard pullOn (eventStrength line) (history (only 0 0)) ((1 : Fin 3), (1 : Fin 3)) = 0

-- Squares. Steps: 4 + 9 + 9 and 16 + 4 + 4. Stretches: 1 + 1, 4 + 1, 0 + 1. 46 − 8 = 38.
#guard legAction (eventStrength line) (history (only 0 0)) = 38
-- The first clock one up or one down: 44 − 5 and 52 − 13. The same.
#guard legAction (eventStrength line) (history (only 0 1)) = 39
#guard legAction (eventStrength line) (history (only 0 (-1))) = 39
-- A history that misses its tick (the last reading of the middle clock is 7): there up and down differ.
private def withError (moved : Int) (e : Fin 3 × Fin 3) : Int := history (only 1 moved) e + if e = (2, 1) then 1 else 0
#guard legAction (eventStrength line) (withError 1) ≠ legAction (eventStrength line) (withError (-1))

-- Halves, each leg once. Steps: 3 + 6 + 6 and 10 + 3 + 3. Stretches: 1 + 1, 3 + 1, 0 + 1. 31 − 7 = 24.
#guard legAction (forwardLeg lineOnce) (history (only 0 0)) = 24
-- The middle clock one up: 3 + 10 + 6 + 10 + 1 + 3 − (2 + 6 + 1) = 24, as the change by itself costs 1 + 0 − (1 + 0) = 0.
#guard legAction (forwardLeg lineOnce) (history (only 1 1)) = 24

-- One clock pulls and isn't pulled back: it ticks, and no action stands behind it.
example : ¬ ∃ (action : (Fin 3 × Fin 3 → Int) → Int) (own : Fin 3 × Fin 3 → Int), ∀ shown e, IsInner (moments := 1) e →
    action (fun f => shown f + AnyNumberOfSteps.unit e f) = action shown + own e - 2 * 1 * pullOn (eventStrength lineOnce) shown e :=
  fun h => absurd ((clocks_have_one_action_if_and_only_if_pushes_returned (moments := 1) (by decide) lineOnce fun _ => 1).1 h 0 1) (by decide)

-- Half a turn for each step of action. Four places with actions 0, 1, 3, 6, and 10 back at the start: −2 + 0 + 2 + 0.
private def halfTurns (a : Int) : Int := if a % 2 = 0 then 1 else -1
#guard (List.range 4).map (fun b : Nat => halfTurns (triangle b) * (halfTurns (triangle ((b : Int) + 1) - triangle b) - 1)) = [-2, 0, 2, 0]

-- Why the either-or needs numbers where a product is nought only if a part is. Take pairs of numbers, and let a step turn the second by a half and leave the first alone.
-- Over four places a push of one leaves (4, 0), the turn less one is (0, −2), and the round closes. The product is (0, 0), and neither part is.
private def pairTurn (a : Int) : Int × Int := (1, halfTurns a)
#guard pairTurn 4 = pairTurn 0
#guard (((List.range 4).map fun b : Nat => (pairTurn b).1).sum, ((List.range 4).map fun b : Nat => (pairTurn b).2).sum) = (4, 0)
#guard ((pairTurn 1).1 - 1, (pairTurn 1).2 - 1) = (0, -2)

-- Balanced and not least. One clock over four ticks, tied to a still partner with strength one, both at rest at nought, so every push is nought. Let it go 1, 2, 1 and back.
-- Steps: 1 + 1 + 1 + 1. Stretches: 1 + 4 + 1. 4 − 6 = −2, below the 0 of staying put.
private def tied (i j : Fin 2) : Int := if i = j then 0 else 1
private def awayAndBack (e : Fin 5 × Fin 2) : Int := if e.2 = 0 then [0, 1, 2, 1, 0].getD e.1.val 0 else 0
#guard ∀ t : Fin 5, ∀ j : Fin 2, pullOn (eventStrength tied) (fun _ => 0) (t, j) = 0
#guard legAction (eventStrength tied) (fun _ : Fin 5 × Fin 2 => 0) = 0
#guard legAction (eventStrength tied) awayAndBack = -2

end BalanceOfPushes
