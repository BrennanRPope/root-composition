/-
  Tests of Lean_4_1_7_11__ArrowsAlongLinks: the turn of a way of links, two ways one after the other, new zeros, zeros that fit, and one moment for a runner.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_11__ArrowsAlongLinks

open ArrowsAlongLinks ClockSync

/-- Three places in a ring, any two of them neighbors. The links 0-1, 1-2 and 2-0 multiply by 2, 3 and -5, and every other one by 7. -/
def ringLink (a b : Fin 3) : Int := if a = 0 ∧ b = 1 then 2 else if a = 1 ∧ b = 2 then 3 else if a = 2 ∧ b = 0 then -5 else 7
def AnyTwo (_ _ : Fin 3) : Prop := True
/-- One link, and nowhere to go: the way with no link. -/
def link (a b : Fin 3) : WayOfLinks AnyTwo a b := .oneLink trivial
def staying (a : Fin 3) : WayOfLinks AnyTwo a a := ⟨fun _ => a, 0, rfl, rfl, fun _ few => absurd few (Nat.not_lt_zero _)⟩

-- No link, no turn. One link, its own. 2 · 3 from 0 to 2, and -5 more to close the ring. A way with no link in front or behind changes nothing.
#guard (staying 1).turn ringLink = 1 ∧ (link 0 1).turn ringLink = 2 ∧ ((link 0 1).andThen (link 1 2)).turn ringLink = 6 ∧ (((link 0 1).andThen (link 1 2)).andThen (link 2 0)).turn ringLink = -30
#guard ((staying 0).andThen (link 0 1)).turn ringLink = 2 ∧ ((link 0 1).andThen (staying 1)).turn ringLink = 2
-- The places on the way, in order, and it stays at the last one. Two links and two links are four.
#guard (List.range 6).map ((link 0 1).andThen ((link 1 2).andThen (link 2 0))).place = [0, 1, 2, 0, 0, 0] ∧ (((link 0 1).andThen (link 1 2)).andThen ((link 2 0).andThen (link 0 1))).links = 4

/-- Half a turn to the zeros of 0 and 2. -/
def halfTurned : LocalClocks Int (Fin 3) := ⟨fun place => if place = 1 then 1 else -1, fun place => if place = 1 then 1 else -1, show ∀ place : Fin 3, _ from by decide⟩
-- One end is turned: -2. Both ends are: 6 as before. The place between isn't felt, and the whole ring keeps its -30.
#guard (link 0 1).turn (relink halfTurned ringLink) = -2 ∧ ((link 0 1).andThen (link 1 2)).turn (relink halfTurned ringLink) = 6 ∧ (((link 0 1).andThen (link 1 2)).andThen (link 2 0)).turn (relink halfTurned ringLink) = -30
#guard [(0 : Fin 3), 1, 2].map (readAgainst halfTurned fun place => 10 + place.val) = [-10, 11, -12]

/-- Links with nothing left over: each is half a turn, or none, as its two ends are read unlike or alike by `halfTurned`. -/
def evenLink (a b : Fin 3) : Int := halfTurned.clock a * halfTurned.clock b
theorem evenLink_isALevel : IsALevel AnyTwo evenLink :=
  (zeros_that_fit_exist_if_and_only_if_level ⟨link 0, fun place => link place 0⟩).1 ⟨halfTurned, show ∀ a b, True → _ from fun a b _ => by revert a b; decide +kernel⟩
-- Zeros carried from place 0: only place 1 is turned against it. From them every link is blank, and from the old ones not.
#guard [(0 : Fin 3), 1, 2].map (zerosThatFit evenLink_isALevel ⟨link 0, fun place => link place 0⟩).clock = [1, -1, 1]
#guard ([(0, 1), (1, 2), (2, 0), (0, 0)] : List (Fin 3 × Fin 3)).map (fun ends => relink (zerosThatFit evenLink_isALevel ⟨link 0, fun place => link place 0⟩) evenLink ends.1 ends.2) = [1, 1, 1, 1] ∧ evenLink 0 1 = -1

instance (q : Moves.Fraction) (leg a b : SpeedRuler.V) : Decidable (OneMomentFor q leg a b) := inferInstanceAs (Decidable (_ = _))
-- Along (5, 3), from (1, 1): three later and five on is the same moment, 5 · 3 = 3 · 5, and so is the place itself. Five on at the same time isn't, and for a thing at rest it is.
#guard OneMomentFor 1 ⟨5, 3⟩ ⟨1, 1⟩ ⟨4, 6⟩ ∧ OneMomentFor 1 ⟨5, 3⟩ ⟨1, 1⟩ ⟨1, 1⟩ ∧ ¬ OneMomentFor 1 ⟨5, 3⟩ ⟨1, 1⟩ ⟨1, 6⟩ ∧ OneMomentFor 1 ⟨1, 0⟩ ⟨1, 1⟩ ⟨1, 6⟩
