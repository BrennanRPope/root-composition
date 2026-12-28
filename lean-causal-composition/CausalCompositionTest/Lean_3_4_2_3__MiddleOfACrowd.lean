/-
  Tests for Lean_3_4_2_3__MiddleOfACrowd: worked values, by hand.
-/
import CausalComposition.Topics.Lean_3_4_2_3__MiddleOfACrowd

namespace MiddleOfACrowd

private def pair (a b : Int) (i : Fin 2) : Int := if i = 0 then a else b
private def weighed (history : Fin 2 → Int) : Int := history 0 + 10 * history 1

-- Nothing free: the one history itself. The first event free over three places, from 5: 25 + 26 + 27.
#guard addedOver 3 [] weighed (pair 5 2) = 25
#guard addedOver 3 [0] weighed (pair 5 2) = 78
-- Both free over two places, from nought: 0 + 10 + 1 + 11. No places at all: nothing to add.
#guard addedOver 2 [0, 1] weighed (pair 0 0) = 22
#guard addedOver 0 [0] weighed (pair 5 2) = 0

-- Two clocks linked with strength one, the first with a rest of one. They show 2 and 5, then 4 and 4. Steps: 4 + 1. The link: 3 squared, once. Rests: twice 2. 5 − 9 + 4.
#guard tickAction (fun i j : Fin 2 => if i = j then 0 else 1) (pair 1 0) (pair 2 5) (pair 4 4) = 0
#guard tickAction (fun i j : Fin 2 => if i = j then 0 else 1) (pair 0 0) (pair 2 5) (pair 4 4) = -4
-- One to the left of a clock that steps by 3, two below one that steps by 1: twice 1·3 − 2·1.
#guard slant (pair 3 1) (pair 1 (-2)) = 2

-- One clock on two places, half a turn for each unit of action. The crowd has 3 at even places and 5 at odd ones. To an even place: 3 − 5. To an odd one: −3 + 5.
private def halfTurns (a : Int) : Int := if a % 2 = 0 then 1 else -1
private def threeOrFive (now : Fin 1 → Int) : Int := if now 0 % 2 = 0 then 3 else 5
private def next (place : Int) (_ : Fin 1) : Int := place
#guard [0, 1, 2, -1].map (fun place => afterTick halfTurns 2 (fun _ _ => 0) (fun _ => 0) threeOrFive (next place)) = [-2, 2, -2, 2]
-- Again: from −2 and 2, to an even place −2 − 2, to an odd one 2 + 2.
#guard [0, 1].map (fun place => afterTicks halfTurns 2 (fun _ _ => 0) (fun _ => 0) threeOrFive 2 (next place)) = [-4, 4]
#guard afterTicks halfTurns 2 (fun _ _ => 0) (fun _ => 0) threeOrFive 0 (next 1) = 5

-- A crowd can vanish. The same arrow at both of two places: 1 − 1 at each place after a tick.
#guard [0, 1].map (fun place => afterTick halfTurns 2 (fun _ _ => 0) (fun _ => 0) (fun _ : Fin 1 → Int => 1) (next place)) = [0, 0]
-- With a turn that is one everywhere every place is a middle after a tick: all arrows come out as the whole crowd, 3 + 5.
#guard [0, 1].map (fun place => afterTick (fun _ => 1) 2 (fun _ _ => 0) (fun _ => 0) threeOrFive (next place)) = [8, 8]

end MiddleOfACrowd
