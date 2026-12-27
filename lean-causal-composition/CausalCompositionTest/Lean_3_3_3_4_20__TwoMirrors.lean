/-
  Tests of Lean_3_3_3_4_20__TwoMirrors: a mirror on the cells of a small world, done once and twice, and the tick it makes.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_20__TwoMirrors

open EvenHere SquaresHere HandsOnALine TwoMirrors

/-! ## A small world -/

/-- Three by three cells, closed up both ways. -/
private abbrev SmallWorld := Fin 3 × Fin 3

/-- The first direction steps through the first place, and every other one through the second. -/
private def direction : Nat → Row SmallWorld
  | 0 => ⟨fun j => (j.1 + 1, j.2), fun j => (j.1 + 2, j.2), fun ⟨a, b⟩ => by revert a b; decide, fun ⟨a, b⟩ => by revert a b; decide⟩
  | _ + 1 => ⟨fun j => (j.1, j.2 + 1), fun j => (j.1, j.2 + 2), fun ⟨a, b⟩ => by revert a b; decide, fun ⟨a, b⟩ => by revert a b; decide⟩

/-- The weights 3 and 5. What stays has weight 2. -/
private def weight (i : Nat) : Int := [3, 5].getD i 7

/-- The corners for two directions: the second direction in or out, then the first. -/
private def corners : List (Corner 2) := [(false, false, ()), (false, true, ()), (true, false, ()), (true, true, ())]

/-- Where arrows stand: the number of the corner, the cell, and the arrow, leaving out zeros. -/
private def liveArrows (arrows : Corner 2 → SmallWorld → Int) : List (Nat × SmallWorld × Int) :=
  corners.zipIdx.flatMap fun (corner, number) => (Entries.list : List SmallWorld).filterMap fun cell =>
    if arrows corner cell = 0 then none else some (number, cell, arrows corner cell)

-- One arrow of the set with no direction, at (1, 1).
#guard liveArrows (only (false, false, ()) (1, 1)) = [(0, (1, 1), 1)]
-- It stays with 2, and is passed into each set at the cell one step before.
#guard liveArrows (mirror 2 weight direction 2 (only (false, false, ()) (1, 1))) = [(0, (1, 1), 2), (1, (0, 1), 3), (2, (1, 0), 5)]
-- Of the set with both directions: it stays with two minus signs, and is passed out one step on, the first direction with one minus.
#guard liveArrows (mirror 2 weight direction 2 (only (true, true, ()) (1, 1))) = [(1, (1, 2), 5), (2, (2, 1), -3), (3, (1, 1), 2)]
-- Inside the cells nothing moves.
#guard liveArrows (inside 2 weight 2 (false, false, ()) (1, 1)) = [(0, (1, 1), 2), (1, (1, 1), 3), (2, (1, 1), 5)]
#guard liveArrows (mirror 2 weight (stay SmallWorld) 2 (only (false, false, ()) (1, 1))) =
  liveArrows (inside 2 weight 2 (false, false, ()) (1, 1))

-- 4, 4 + 9 and 4 + 9 + 25.
#guard [0, 1, 2].map (whole 2 weight) = [4, 13, 38]
-- Twice gives back 38 of what there was.
#guard liveArrows (mirror 2 weight direction 2 (mirror 2 weight direction 2 (only (true, false, ()) (1, 2)))) = [(2, (1, 2), 38)]

/-! ## The neighbours, added up -/

/-- One, ten times the first place and a hundred times the second, added up. -/
private def height (j : SmallWorld) : Int := 1 + 10 * j.1.val + 100 * j.2.val

-- At (2, 1), 121: the neighbours along the first direction are 101 and 111, and along the second 221 and 21.
-- 8·121, then 9·212 more, then 25·242 more.
#guard [0, 1, 2].map (fun n => spread 2 weight direction n height (2, 1)) = [968, 2876, 8926]
-- At (2, 2), 221: 201 and 211 are 30 behind, and 21 and 121 are 300 behind.
#guard [0, 1, 2].map (fun n => pulls weight direction n height (2, 2)) = [0, -270, -7770]

/-! ## Steps in any order -/

example : Trades direction 2 (direction 1).next := fun i below ⟨a, b⟩ => by
  match i, below with
  | 0, _ | 1, _ => revert a b; decide

/-- A step round three cells, and an exchange of the first two. They don't trade places. -/
private def crossing : Nat → Row (Fin 3)
  | 0 => ⟨fun j => j + 1, fun j => j + 2, by decide, by decide⟩
  | _ + 1 => ⟨fun j => [1, 0, 2].getD j.val 0, fun j => [1, 0, 2].getD j.val 0, by decide, by decide⟩
example : ¬ Space crossing 2 := fun trade => absurd ((trade 1 (by decide)).1 0 (by decide) 0).1 (by decide)
-- One direction alone always trades places with itself.
example : Space crossing 1 := fun k below => by
  match k, below with
  | 0, _ => exact ⟨fun i below => by match i, below with | 0, _ => decide, fun i below => by match i, below with | 0, _ => decide⟩

/-! ## The tick -/

/-- The corners for one direction, and the same reading as above. -/
private def liveInOne (arrows : Corner 1 → SmallWorld → Int) : List (Nat × SmallWorld × Int) :=
  [(false, ()), (true, ())].zipIdx.flatMap fun (corner, number) => (Entries.list : List SmallWorld).filterMap fun cell =>
    if arrows corner cell = 0 then none else some (number, cell, arrows corner cell)

-- Inside, 2 and 3 at (1, 1). Then 2·2 stays and 3·3 goes one step on; 3·2 goes in one step before, and 2·3 stays with a minus.
#guard liveInOne (tick 2 weight direction 1 (only (false, ()) (1, 1))) = [(0, (1, 1), 4), (0, (2, 1), 9), (1, (0, 1), 6), (1, (1, 1), -6)]

-- As much goes from one place to another as back. What stays in the set stays with a minus.
#guard mirrorTable 2 weight direction 1 ((true, ()), (0, 1)) ((false, ()), (1, 1)) = 3
#guard mirrorTable 2 weight direction 1 ((false, ()), (1, 1)) ((true, ()), (0, 1)) = 3
#guard mirrorTable 2 weight direction 1 ((true, ()), (1, 1)) ((true, ()), (1, 1)) = -2

-- (2, 1) lies beside (1, 1) along the first direction and not along the second. (1, 1) isn't beside itself.
example : BesideOnly direction 2 0 (1, 1) (2, 1) := ⟨by decide, fun m below other => by
  match m, below with
  | 0, _ => exact absurd rfl other
  | 1, _ => decide⟩
example : ¬ BesideOnly direction 2 1 (1, 1) (2, 1) := fun beside => (beside.2 0 (by decide) (by decide)).2 (by decide)
example : ¬ BesideOnly direction 2 0 (1, 1) (1, 1) := fun beside => beside.1 rfl
