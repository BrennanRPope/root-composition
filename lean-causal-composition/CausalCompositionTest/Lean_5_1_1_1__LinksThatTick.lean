/-
  Tests of Lean_5_1_1_1__LinksThatTick: new zeros on a link, the ways round it, the pull, the tick, the count at a point, and the kept squares.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_5_1_1_1__LinksThatTick

open LinksThatTick EvenHere

/-- A point of a sheet, endless or wrapped, by its two places. -/
private def pointAt {C : Type} (x y : C) : Fin 2 → C := fun direction => if direction = 0 then x else y

private instance {n : Nat} {C : Type} [DecidableEq C] : DecidableEq (Fin n → C) := fun u v => decidable_of_iff (∀ i, u i = v i) ⟨funext, fun same i => congrFun same i⟩

-- One step along, one step back, and round the edge of a grid three points round.
#guard (forward (pointAt (4 : Int) 7) 0) 0 = 5 ∧ (forward (pointAt (4 : Int) 7) 0) 1 = 7 ∧ (backward (pointAt (4 : Int) 7) 1) 1 = 6
#guard (forward (pointAt (2 : Fin 3) 1) 0) 0 = 0 ∧ (backward (pointAt (2 : Fin 3) 0) 1) 1 = 2

/-- Readings on the endless sheet. The link at (0, 0) along direction 0 reads 1. Above it: up 2, along 5, and up again at its end 3. Below it: 7, 11 and 13. -/
private def linkReadings (link : Link (Fin 2) Int) : Int :=
  match link.1 0, link.1 1, link.2 with
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => 5 | 1, 0, 1 => 3
  | 0, -1, 1 => 7 | 0, -1, 0 => 11 | 1, -1, 1 => 13 | _, _, _ => 0
private def middleLink : Link (Fin 2) Int := (pointAt 0 0, 0)

-- By the one side 2 + 5 − 3 = 4, and by the other −7 + 11 + 13 = 17. Left over: 3 and 16. Together 19.
#guard [wayRound linkReadings middleLink 1 true, wayRound linkReadings middleLink 1 false] = [4, 17]
#guard [leftOver linkReadings middleLink 1 true, leftOver linkReadings middleLink 1 false] = [3, 16]
-- The link's own direction adds nothing.
#guard [leftOver linkReadings middleLink 0 true, leftOver linkReadings middleLink 0 false] = [0, 0]
#guard pullTowardWaysRound linkReadings middleLink = 19
-- It read 4 before. With strength 2: 2 · 1 − 4 + 2 · 19 = 36.
#guard linkTick 2 4 linkReadings middleLink = 36

-- New zeros: x · x + 10 · y. Along direction 0 from (0, 0) the gap is 1, and up from (1, 0) it is 10. Every reading moves, and the pull doesn't.
private def zeros (point : Fin 2 → Int) : Int := point 0 * point 0 + 10 * point 1
#guard [zeroGap zeros middleLink, zeroGap zeros (pointAt 1 0, 1), zeroGap zeros (pointAt 2 5, 0)] = [1, 10, 5]
#guard pullTowardWaysRound (fun link => linkReadings link + zeroGap zeros link) middleLink = 19

-- Pulled toward the links beside it, as a clock is toward its neighbors, it would move by (5 − 1) + (11 − 1) = 14. New zeros x · y · y add 1 to the link above and 1 to the link below, and make that 16. The pull toward the ways round stays 19.
private def pullTowardLinksBeside (reading : Link (Fin 2) Int → Int) : Int := (reading (pointAt 0 1, 0) - reading middleLink) + (reading (pointAt 0 (-1), 0) - reading middleLink)
private def bent (point : Fin 2 → Int) : Int := point 0 * point 1 * point 1
#guard [pullTowardLinksBeside linkReadings, pullTowardLinksBeside fun link => linkReadings link + zeroGap bent link] = [14, 16]
#guard pullTowardWaysRound (fun link => linkReadings link + zeroGap bent link) middleLink = 19

-- Three directions: a link has four squares. A 1 on one far link leaves 1 over, and a 1 on the link itself takes 1 off each of the four.
private def linkInSpace : Link (Fin 3) Int := ((fun _ => 0), 0)
#guard pullTowardWaysRound (fun link : Link (Fin 3) Int => if link = (forward linkInSpace.1 2, 0) then (1 : Int) else 0) linkInSpace = 1
#guard pullTowardWaysRound (fun link : Link (Fin 3) Int => if link = linkInSpace then (1 : Int) else 0) linkInSpace = -4
#guard onFarSide linkInSpace 2 true (9 : Int) (forward linkInSpace.1 2, 0) = 9 ∧ onFarSide linkInSpace 2 true (9 : Int) (backward linkInSpace.1 2, 0) = 0 ∧ onFarSide linkInSpace 0 true (9 : Int) (forward linkInSpace.1 0, 0) = 0
-- One direction: no square, no pull.
#guard pullTowardWaysRound (fun link : Link (Fin 1) Int => link.1 0 * link.1 0) ((fun _ => 3), 0) = 0

-- In a mirror across direction 0, the link from (2, 5) along 0 starts at (−3, 5) and turns over. The one along 1 starts at (−2, 5) and doesn't.
#guard (mirrorLink 0 ((pointAt (2 : Int) 5), (0 : Fin 2))).1 0 = -3 ∧ (mirrorLink 0 ((pointAt (2 : Int) 5), (1 : Fin 2))).1 0 = -2
#guard [mirrorValue 0 (pointAt (2 : Int) 5, (0 : Fin 2)) (6 : Int), mirrorValue 0 (pointAt (2 : Int) 5, (1 : Fin 2)) 6] = [-6, 6]
#guard (swapLink 0 1 ((pointAt (2 : Int) 5), (0 : Fin 2))).1 0 = 5 ∧ (swapLink 0 1 ((pointAt (2 : Int) 5), (0 : Fin 2))).2 = 1 ∧ (shiftLink (pointAt 10 20) ((pointAt (2 : Int) 5), (0 : Fin 2))).1 1 = 25

-- The count at (0, 0): out 1 and 2, in from the left 0 and from below 7. 3 − 7 = −4. Round the square there: 1 + 3 − 5 − 2 = −3.
#guard countAt linkReadings (pointAt 0 0) = -4
#guard roundSquare linkReadings (pointAt 0 0) 0 1 = -3 ∧ roundSquare linkReadings (pointAt 0 0) 1 0 = 3

/-- The nine points of a sheet three points round. -/
private instance nine : Entries (Fin 2 → Fin 3) where
  list := (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => pointAt x y
  once := by decide +kernel
  all point := List.mem_flatMap.2 ⟨point 0, List.mem_finRange _, List.mem_map.2 ⟨point 1, List.mem_finRange _, funext fun direction => match direction with | 0 => rfl | 1 => rfl⟩⟩

-- One link reads 1 now, and nothing read anything before. Motion 1, squared 1, twice 2. Nothing was left over before. 2.
private def single (link : Link (Fin 2) (Fin 3)) : Int := if link = (pointAt 0 0, 0) then 1 else 0
private def still (_ : Link (Fin 2) (Fin 3)) : Int := 0
#guard keptByLinks 1 single still = 2
-- Strength 1. Next, the link itself: 2 − 0 − 2 = 0. The links above and below it: 1 each. The four up links at its corners: 1, −1, −1, 1. Motions: −1 and six of size 1, so 7, twice 14.
-- Left over next times left over now: the single link has a square above (1) and one below (−1). Next, those squares hold −3 and 3 (0 less 1, and 1 and 1 off for the sides). So −3 − 3 = −6, each pair counted both ways: −12. 14 − 12 = 2 again.
private def next (link : Link (Fin 2) (Fin 3)) : Int := linkTick 1 (still link) single link
#guard [next (pointAt 0 0, 0), next (pointAt 0 1, 0), next (pointAt 0 2, 0), next (pointAt 0 0, 1), next (pointAt 1 0, 1), next (pointAt 0 2, 1), next (pointAt 1 2, 1)] = [0, 1, 1, 1, -1, -1, 1]
#guard [roundSquare single (pointAt 0 0) 0 1, roundSquare next (pointAt 0 0) 0 1, roundSquare next (pointAt 0 2) 0 1] = [1, -3, 3]
#guard keptByLinks 1 next single = 2
-- The count: the link sends 1 out of (0, 0) and into (1, 0), and after the tick the motions still do.
#guard [countAt single (pointAt 0 0), countAt single (pointAt 1 0), countAt single (pointAt 1 1)] = [1, -1, 0]
#guard [countAt (fun link => next link - single link) (pointAt 0 0), countAt (fun link => next link - single link) (pointAt 1 0), countAt (fun link => next link - single link) (pointAt 1 1)] = [1, -1, 0]

-- With links in time: a link that went from 2 to 7 while the zeros at its ends moved on by 1 and 4 moved 7 − 2 − 3 = 2.
#guard motionThroughTime (fun _ => 2) (fun _ => 7) (fun point : Fin 2 → Int => if point 0 = 1 then (4 : Int) else 1) middleLink = 2

-- The theorem's two conditions on numbers hold for whole numbers and fractions, so it speaks of them: here, three directions on the endless grid.
example (update : Moves.Fraction → (Link (Fin 3) Int → Moves.Fraction) → Link (Fin 3) Int → Moves.Fraction) : TicksByTheClocksRules update ↔ ∃ strength, update = linkTick strength :=
  link_ticks_by_the_clocks_rules_if_and_only_if_pulled_toward_ways_round (by decide) noHalfRound_fraction addingScales_fraction update
-- And on one wrapped round after three points.
example (update : Int → (Link (Fin 3) (Fin 3) → Int) → Link (Fin 3) (Fin 3) → Int) : TicksByTheClocksRules update ↔ ∃ strength, update = linkTick strength :=
  link_ticks_by_the_clocks_rules_if_and_only_if_pulled_toward_ways_round (by decide) noHalfRound_int addingScales_int update
-- A grid two points round is left out.
#guard (1 : Fin 2) + 1 = 0
-- Without its own motion a link may just stay where it is: nobody can tell the order, and it isn't this tick.
example : ¬ KeepsOwnMotion (fun (_ : Int) (now : Link (Fin 2) Int → Int) link => now link) := fun keeps => absurd (keeps zeros 0 (fun _ => 0) middleLink) (by decide)
-- Links alone: every link at 5 stays at 5. With hands all at 3 and a weight of 2, 5 + 2 · (0 − 5) = −5. New zeros x · x + 10 · y move the hands too: the link along 0 gains 1, and −5 becomes −4.
#guard linkTick 1 (5 : Int) (fun _ => 5) middleLink = 5 ∧ linkTickPulledByClocks 1 2 (fun _ => 3) (5 : Int) (fun _ => 5) middleLink = -5
#guard linkTickPulledByClocks 1 2 (fun point => 3 + zeros point) 6 (fun link => 5 + zeroGap zeros link) middleLink = -4
-- A rule whose zeros may be chosen anew at every tick: the tick with the links in time put back.
example (strength : Int) : KeepsZerosOfEachTick fun before (now : Link (Fin 2) Int → Int) time_before time_now link => linkTick strength (before + zeroGap time_before link) now link + zeroGap time_now link := by
  intro zero_before zero_now zero_next before now time_before time_now link
  have level := pullTowardWaysRound_add_zeroGap zero_now now link
  simp only [linkTick, level]; simp only [zeroGap]; constructive_ring
