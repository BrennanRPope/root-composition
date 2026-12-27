/-
  4.1.7.4 The turns make the tick
  ================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  The picture. A path at the speed of light has no ticks of its own. Let one zigzag to the right and to the left, a step at a time. Each step it goes on or turns, and each has a weight in the arrow. Add the arrows of all the zigzags, and a clock that waits comes out, ticking once at each step.

  1. `light_speed_leg_has_no_ticks`: so whatever ticks here, it isn't the legs.
  2. `arrows_added_over_all_zigzags_make_one_mark_for_each_step`: over so many steps the total is one fixed mark, once for each step. Going on and turning make that mark together.
  3. `waits_keep_length_if_and_only_if_turn_at_right_angle`: arrows of waits keep their length just when the weight of a turn is a quarter turn from that of going on, and the two squares make one. Then all the zigzags, twice as many for each step more, come to one arrow's length: `arrows_of_all_zigzags_come_to_one_arrow`. How large a turn weighs stays open: `size_of_turn_weight_is_left_open`.
  4. `little_square_of_zigzags`: how zigzags to one place are counted by their turns. Both results that follow rest on it.
  5. For relativity, `square_of_ticks_counts_zigzags_with_one_turn_back`. For quantum theory, `total_of_arrows_goes_round_little_square_of_zigzags`.
  6. `arrow_of_one_zigzag_does_not_go_by_ticks`: for one zigzag alone, "the arrow goes only by the clock's count" can't hold.

  Known physics: Feynman's checkerboard, where the weight of a turn is the mass, and the wave rule of a particle with mass on a grid of light. That the arrows of different paths add is put in by hand. So are the square tiles that the zigzags run on: they stand still, with one line of space, and are borrowed from the checkerboard to list every path once.
-/
import CausalComposition.Topics.Lean_4_1_7_3__OuterArrowsCancel

namespace TurnsMakeTheTick

open NumberJobs SpeedRuler CausalOrder Moves CircleOp TicksAlongAPath BentPaths

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## Zigzags at the speed of light -/

/-- **A leg at the speed of light has no ticks.** Plain words: one of its two light readings is nought, so their product is, and no whole number of ticks fits it. -/
theorem light_speed_leg_has_no_ticks {c : Fraction} {step : V} (at_light_speed : plus c step = 0 ∨ minus c step = 0) (ticks : Nat) : ¬ WholeTicks c step ticks := fun whole => by
  have counted : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 whole.1
  have square := OrderedFieldFacts.mul_pos counted counted
  rw [← whole.2.2] at square
  rcases at_light_speed with nought | nought
  · rw [nought, Fraction.zero_mul] at square; exact OrderedFieldFacts.lt_irrefl _ square
  · rw [nought, Fraction.mul_zero] at square; exact OrderedFieldFacts.lt_irrefl _ square

/-- The zigzags with one step more to the right, from those with fewer: the first step goes right, or it goes left. -/
def oneMoreRight (fewer : Nat → List (List Bool)) : Nat → List (List Bool)
  | 0 => (fewer 0).map (true :: ·)
  | left + 1 => (fewer (left + 1)).map (true :: ·) ++ (oneMoreRight fewer left).map (false :: ·)

/-- **Every zigzag to one place**: all orders of so many steps to the right and so many to the left, each at the speed of light. `true` is a step to the right. -/
def zigzags : Nat → Nat → List (List Bool)
  | 0 => fun left => [List.replicate left false]
  | right + 1 => oneMoreRight (zigzags right)

/-- **How often a zigzag turns back**: how many times a step to the right is followed by one to the left. -/
def turnsBack : List Bool → Nat
  | [] => 0
  | [_] => 0
  | first :: second :: rest => (if first && !second then 1 else 0) + turnsBack (second :: rest)

variable {α : Type} [Lean.Grind.CommRing α]

/-- Add up what `f` gives for the turns back of each zigzag to one place. -/
def overZigzags (right left : Nat) (f : Nat → α) : α := ((zigzags right left).map fun zigzag => f (turnsBack zigzag)).sum

/-- A step to the left before a zigzag adds no turn back. -/
theorem turnsBack_false_cons (zigzag : List Bool) : turnsBack (false :: zigzag) = turnsBack zigzag := by
  cases zigzag with
  | nil => rfl
  | cons first rest => show 0 + _ = _; exact Nat.zero_add _

/-- Nor does a step to the right before another. -/
theorem turnsBack_true_true_cons (zigzag : List Bool) : turnsBack (true :: true :: zigzag) = turnsBack (true :: zigzag) := Nat.zero_add _

/-- A step to the right before one to the left adds a turn back. -/
theorem turnsBack_true_false_cons (zigzag : List Bool) : turnsBack (true :: false :: zigzag) = turnsBack zigzag + 1 := by
  show 1 + turnsBack (false :: zigzag) = _; rw [turnsBack_false_cons, Nat.add_comm]

/-- The sum of two lists, one after the other, is the two sums added. -/
theorem sum_append (first second : List α) : (first ++ second).sum = first.sum + second.sum := by
  induction first with
  | nil => show second.sum = 0 + second.sum; constructive_ring
  | cons one rest known => show one + (rest ++ second).sum = one + rest.sum + second.sum; rw [known]; constructive_ring

/-- With no step to the right there is one zigzag, and it never turns back. -/
theorem overZigzags_zero_left (f : Nat → α) (left : Nat) : overZigzags 0 left f = f 0 := by
  have none : ∀ left : Nat, turnsBack (List.replicate left false) = 0 := fun left => by
    induction left with
    | zero => rfl
    | succ left known => rw [List.replicate_succ, turnsBack_false_cons, known]
  show f (turnsBack (List.replicate left false)) + 0 = f 0
  rw [none]; constructive_ring

/-- A first step to the left changes nothing. -/
theorem sum_map_turnsBack_false_cons (f : Nat → α) (group : List (List Bool)) : ((group.map (false :: ·)).map fun zigzag => f (turnsBack zigzag)).sum = (group.map fun zigzag => f (turnsBack zigzag)).sum := by
  rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun zigzag _ => congrArg f (turnsBack_false_cons zigzag))

/-- With no step to the left there is one zigzag, and it never turns back. -/
theorem overZigzags_right_zero (f : Nat → α) : ∀ right, overZigzags right 0 f = f 0
  | 0 => overZigzags_zero_left f 0
  | 1 => by show f 0 + 0 = f 0; constructive_ring
  | right + 2 => by
    rw [← overZigzags_right_zero f (right + 1)]
    show (((zigzags (right + 1) 0).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum = ((zigzags (right + 1) 0).map fun zigzag => f (turnsBack zigzag)).sum
    show ((((zigzags right 0).map (true :: ·)).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum = (((zigzags right 0).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum
    rw [List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun zigzag _ => congrArg f (turnsBack_true_true_cons zigzag))

/-- **Round a little square, a turn back is what is left over.** Plain words: take the four corners of a little square on the grid of light, one step right and one step left. Add up any `f` of the turns over the zigzags to the far corner and to the near one, and take off the two beside. What is left is the same sum over the zigzags to the near corner, with one turn back more for each: those that go right and then left round the square.

*Shape:* the zigzags to the far corner come through one side corner or the other. *Formally:* it holds for every `f`, so it says how many zigzags there are with each number of turns. *Known:* lattice paths counted by their corners. -/
theorem little_square_of_zigzags (f : Nat → α) (right left : Nat) :
    overZigzags (right + 1) (left + 1) f + overZigzags right left f = overZigzags right (left + 1) f + overZigzags (right + 1) left f + overZigzags right left fun turns => f (turns + 1) := by
  have split (group : List (List Bool)) (rest : List (List Bool)) : (((group ++ rest)).map fun zigzag => f (turnsBack zigzag)).sum = (group.map fun zigzag => f (turnsBack zigzag)).sum + (rest.map fun zigzag => f (turnsBack zigzag)).sum := by
    rw [List.map_append, sum_append]
  have first : overZigzags (right + 1) (left + 1) f = (((zigzags right (left + 1)).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum + overZigzags (right + 1) left f := by
    show ((((zigzags right (left + 1)).map (true :: ·)) ++ (zigzags (right + 1) left).map (false :: ·)).map fun zigzag => f (turnsBack zigzag)).sum = _
    rw [split, sum_map_turnsBack_false_cons]; rfl
  have second : (((zigzags right (left + 1)).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum + overZigzags right left f = overZigzags right (left + 1) f + overZigzags right left fun turns => f (turns + 1) := by
    cases right with
    | zero =>
      rw [overZigzags_zero_left, overZigzags_zero_left, overZigzags_zero_left]
      show f (turnsBack (true :: false :: List.replicate left false)) + 0 + f 0 = f 0 + f (0 + 1)
      have := overZigzags_zero_left f left
      rw [turnsBack_true_false_cons]
      have none : turnsBack (List.replicate left false) = 0 := by
        clear this split first
        induction left with
        | zero => rfl
        | succ left known => rw [List.replicate_succ, turnsBack_false_cons, known]
      rw [none]; constructive_ring
    | succ right =>
      have whole : zigzags (right + 1) (left + 1) = (zigzags right (left + 1)).map (true :: ·) ++ (zigzags (right + 1) left).map (false :: ·) := rfl
      have onward : (((zigzags right (left + 1)).map (true :: ·)).map (true :: ·)).map (fun zigzag => f (turnsBack zigzag)) = ((zigzags right (left + 1)).map (true :: ·)).map fun zigzag => f (turnsBack zigzag) := by
        rw [List.map_map, List.map_map, List.map_map]; exact List.map_congr_left fun zigzag _ => congrArg f (turnsBack_true_true_cons zigzag)
      have turning : (((zigzags (right + 1) left).map (false :: ·)).map (true :: ·)).map (fun zigzag => f (turnsBack zigzag)) = (zigzags (right + 1) left).map fun zigzag => f (turnsBack zigzag + 1) := by
        rw [List.map_map, List.map_map]; exact List.map_congr_left fun zigzag _ => congrArg f (turnsBack_true_false_cons zigzag)
      unfold overZigzags
      rw [whole, List.map_append, split, onward, turning, split, sum_map_turnsBack_false_cons]; constructive_ring
  rw [first]
  calc _ = (((zigzags right (left + 1)).map (true :: ·)).map fun zigzag => f (turnsBack zigzag)).sum + overZigzags right left f + overZigzags (right + 1) left f := by constructive_ring
    _ = _ := by rw [second]; constructive_ring

/-- **How many zigzags turn back once**: as many as the steps to the right times the steps to the left. *Shape:* the one turn back sits at any corner of a grid of so many by so many. -/
theorem number_of_zigzags_with_one_turn_back (right left : Nat) : overZigzags right left (fun turns => if turns = 1 then (1 : α) else 0) = right * left := by
  have without : ∀ right left : Nat, overZigzags right left (fun turns => if turns + 1 = 1 then (1 : α) else 0) = 1 := fun right => by
    induction right with
    | zero => exact fun left => (overZigzags_zero_left _ left).trans (ite_eq_left rfl)
    | succ right known =>
      intro left
      induction left with
      | zero => exact (overZigzags_right_zero _ _).trans (ite_eq_left rfl)
      | succ left before =>
        have square := little_square_of_zigzags (fun turns => if turns + 1 = 1 then (1 : α) else 0) right left
        have never : overZigzags right left (fun turns => if turns + 1 + 1 = 1 then (1 : α) else 0) = 0 := by
          unfold overZigzags
          generalize zigzags right left = group
          induction group with
          | nil => rfl
          | cons one rest more =>
            rw [List.map_cons, List.sum_cons, more]
            show (if turnsBack one + 1 + 1 = 1 then (1 : α) else 0) + 0 = 0
            rw [ite_eq_right (by constructive_linarith_cases)]; constructive_ring
        rw [before, known, known, never] at square
        calc _ = overZigzags (right + 1) (left + 1) (fun turns => if turns + 1 = 1 then (1 : α) else 0) + 1 - 1 := by constructive_ring
          _ = 1 := by rw [square]; constructive_ring
  induction right generalizing left with
  | zero => rw [overZigzags_zero_left]; show (0 : α) = _; rw [Lean.Grind.Semiring.natCast_zero]; constructive_ring
  | succ right known =>
    induction left with
    | zero => rw [overZigzags_right_zero]; show (0 : α) = _; rw [Lean.Grind.Semiring.natCast_zero]; constructive_ring
    | succ left before =>
      have square := little_square_of_zigzags (fun turns => if turns = 1 then (1 : α) else 0) right left
      rw [before, known, known, without] at square
      calc _ = overZigzags (right + 1) (left + 1) (fun turns => if turns = 1 then (1 : α) else 0) + right * left - right * left := by constructive_ring
        _ = _ := by rw [square, Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.natCast_succ]; constructive_ring

/-! ## One result for each side -/

/-- **The square of a straight path's ticks counts the zigzags that turn back once.** For relativity. Plain words: take a straight path of whole ticks whose two light readings are whole numbers of steps. Count the zigzags at the speed of light to the same end that turn back just once. There are as many as the square of the straight path's ticks. An observer who moves past reads other steps and draws other zigzags, and counts as many, since no observer disputes the ticks.

*Shape:* the rectangle of 4.1.7.2, whose area is the ticks squared. Its little squares are the places to turn. -/
theorem square_of_ticks_counts_zigzags_with_one_turn_back {c : Fraction} {step : V} {ticks right left : Nat} (whole : WholeTicks c step ticks) (forward : plus c step = right) (backward : minus c step = left) :
    overZigzags right left (fun turns => if turns = 1 then (1 : Fraction) else 0) = (ticks : Fraction) * ticks := by
  rw [number_of_zigzags_with_one_turn_back, ← whole.2.2, forward, backward]

/-- **The total of the arrows spreads as a wave with mass.** For quantum theory. Plain words: give each turn back a weight in the arrow, and add the arrows of all the zigzags to a place, which is quantum theory's own rule and is put in here. Then round every little square of the grid of light the total is uneven by the weight times what stands at the near corner. With no weight for a turn, so that no zigzag turns, nothing holds the wave back.

*Known:* the wave rule of a particle with mass on a grid (Klein and Gordon). It is exact here, for steps of any size. -/
theorem total_of_arrows_goes_round_little_square_of_zigzags (weight : ComplexNumber Fraction) (right left : Nat) :
    overZigzags (right + 1) (left + 1) (fun turns => weight ^ turns) - overZigzags right (left + 1) (fun turns => weight ^ turns) - overZigzags (right + 1) left (fun turns => weight ^ turns) + overZigzags right left (fun turns => weight ^ turns) = weight * overZigzags right left (fun turns => weight ^ turns) := by
  have square := little_square_of_zigzags (fun turns => weight ^ turns) right left
  have onward : overZigzags right left (fun turns => weight ^ (turns + 1)) = weight * overZigzags right left (fun turns => weight ^ turns) := by
    unfold overZigzags
    generalize zigzags right left = group
    induction group with
    | nil => show (0 : ComplexNumber Fraction) = weight * 0; constructive_ring
    | cons one rest known =>
      rw [List.map_cons, List.sum_cons, known, List.map_cons, List.sum_cons]
      show weight ^ (turnsBack one + 1) + _ = weight * (weight ^ turnsBack one + _)
      rw [Lean.Grind.Semiring.pow_succ]; constructive_ring
  rw [onward] at square
  calc _ = (overZigzags (right + 1) (left + 1) (fun turns => weight ^ turns) + overZigzags right left (fun turns => weight ^ turns)) - overZigzags right (left + 1) (fun turns => weight ^ turns) - overZigzags (right + 1) left (fun turns => weight ^ turns) := by constructive_ring
    _ = _ := by rw [square]; constructive_ring

/-! ## All zigzags together -/

/-- Every way to go so many steps, turning before a step (`true`) or going on (`false`). The first step has one too, so a zigzag comes in with a direction. `Checkerboard.allLists` lists the same things in another order. -/
def stepsWithOrWithoutTurn : Nat → List (List Bool)
  | 0 => [[]]
  | steps + 1 => (stepsWithOrWithoutTurn steps).map (true :: ·) ++ (stepsWithOrWithoutTurn steps).map (false :: ·)

/-- A zigzag's arrow: the weight of a turn for each turn and the weight of going on for each step without one, multiplied. -/
def weightOfZigzag (stay turn : α) (zigzag : List Bool) : α := (zigzag.map fun turned => if turned then turn else stay).foldr (· * ·) 1

/-- **All zigzags together make one mark for each step.** Plain words: over so many steps, add the arrows of all the zigzags, wherever they end. The total is one fixed mark, put on once for each step. That mark is the weight of going on and the weight of a turn, added. So this is a clock that waits, as on 4.1.7, and its tick is made by going on and turning together, though no leg has a tick.

*Shape:* each step doubles the zigzags, and each half is the whole before it, once for going on and once for a turn. *Formally:* the sum of the binomials with their weights is (stay + turn)ⁿ. -/
theorem arrows_added_over_all_zigzags_make_one_mark_for_each_step (stay turn : α) (steps : Nat) :
    ((stepsWithOrWithoutTurn steps).map (weightOfZigzag stay turn)).sum = (stay + turn) ^ steps := by
  have scaled (first : Bool) (group : List (List Bool)) : ((group.map (first :: ·)).map (weightOfZigzag stay turn)).sum = (if first then turn else stay) * (group.map (weightOfZigzag stay turn)).sum := by
    induction group with
    | nil => show (0 : α) = _ * 0; constructive_ring
    | cons one rest known =>
      simp only [List.map_cons, List.sum_cons] at known ⊢
      rw [known]; show (if first then turn else stay) * weightOfZigzag stay turn one + _ = _; constructive_ring
  induction steps with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; show 1 + (0 : α) = 1; constructive_ring
  | succ steps known =>
    show ((((stepsWithOrWithoutTurn steps).map (true :: ·)) ++ (stepsWithOrWithoutTurn steps).map (false :: ·)).map (weightOfZigzag stay turn)).sum = _
    rw [List.map_append, sum_append, scaled, scaled, known, Lean.Grind.Semiring.pow_succ]
    show turn * _ + stay * _ = _; constructive_ring

/-- **Waits keep their length just when a turn weighs a quarter turn.** Plain words: a clock can wait in two ways, with its two directions alike or opposed. Turning then adds to the mark of a step or takes from it. Ask that both marks have length one, so that waiting changes no arrow's length. That is so exactly when the squares of the two weights make one, and the weight of a turn stands at a right angle to the weight of going on.

*Shape:* the two diagonals of a box are equal only if its corner is square. *Known:* the factor i for each corner in Feynman's checkerboard. Here it isn't put in: it follows from keeping the length. -/
theorem waits_keep_length_if_and_only_if_turn_at_right_angle (stay turn : ComplexNumber Fraction) :
    (ComplexNumber.squaredNorm (stay + turn) = 1 ∧ ComplexNumber.squaredNorm (stay - turn) = 1) ↔ (ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm turn = 1 ∧ (SinePullOnArrows.gap stay turn).re = 0) := by
  have sum : ComplexNumber.squaredNorm (stay + turn) = ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm turn + 2 * (SinePullOnArrows.gap stay turn).re := by
    show (stay.re + turn.re) * (stay.re + turn.re) + (stay.im + turn.im) * (stay.im + turn.im) = (stay.re * stay.re + stay.im * stay.im) + (turn.re * turn.re + turn.im * turn.im) + 2 * (stay.re * turn.re - -stay.im * turn.im)
    constructive_ring
  have difference : ComplexNumber.squaredNorm (stay - turn) = ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm turn - 2 * (SinePullOnArrows.gap stay turn).re := by
    show (stay.re - turn.re) * (stay.re - turn.re) + (stay.im - turn.im) * (stay.im - turn.im) = (stay.re * stay.re + stay.im * stay.im) + (turn.re * turn.re + turn.im * turn.im) - 2 * (stay.re * turn.re - -stay.im * turn.im)
    constructive_ring
  rw [sum, difference]
  exact ⟨fun ⟨one, other⟩ => ⟨by constructive_linarith, by constructive_linarith⟩, fun ⟨one, other⟩ => ⟨by constructive_linarith, by constructive_linarith⟩⟩

/-- **All zigzags, however often they turn, come to one arrow's length.** Plain words: over so many steps there are two times two times two and so on zigzags. With the weights just found their arrows cancel so well that the total is exactly one arrow long, after any number of steps. -/
theorem arrows_of_all_zigzags_come_to_one_arrow {stay turn : ComplexNumber Fraction} (whole : ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm turn = 1) (right_angle : (SinePullOnArrows.gap stay turn).re = 0) (steps : Nat) :
    (stepsWithOrWithoutTurn steps).length = 2 ^ steps ∧ ComplexNumber.squaredNorm ((stepsWithOrWithoutTurn steps).map (weightOfZigzag stay turn)).sum = 1 := by
  refine ⟨?_, ?_⟩
  · induction steps with
    | zero => rfl
    | succ steps known => show (((stepsWithOrWithoutTurn steps).map (true :: ·)) ++ (stepsWithOrWithoutTurn steps).map (false :: ·)).length = _; rw [List.length_append, List.length_map, List.length_map, known, Nat.pow_succ, Nat.mul_two]
  · rw [arrows_added_over_all_zigzags_make_one_mark_for_each_step]
    exact WhatSetsAClocksRate.squaredNorm_pow_of_one ((waits_keep_length_if_and_only_if_turn_at_right_angle stay turn).2 ⟨whole, right_angle⟩).1 steps

/-! ## What stays open, and what fails -/

/-- **How large a turn weighs is left open.** Plain words: four fifths for going on and three fifths of a quarter turn for turning keep every wait's length, and so do three fifths and four fifths. Their marks of one step differ. So keeping the length gives the quarter turn, and not the size. In the known physics the size is the mass. -/
theorem size_of_turn_weight_is_left_open :
    let first : ComplexNumber Fraction × ComplexNumber Fraction := (⟨4 / 5, 0⟩, ⟨0, 3 / 5⟩)
    let second : ComplexNumber Fraction × ComplexNumber Fraction := (⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩)
    (∀ weights ∈ [first, second], ComplexNumber.squaredNorm weights.1 + ComplexNumber.squaredNorm weights.2 = 1 ∧ (SinePullOnArrows.gap weights.1 weights.2).re = 0) ∧ first.1 + first.2 ≠ second.1 + second.2 := by
  decide +kernel

/-- **One zigzag's arrow doesn't go by its clock.** Plain words: right and then left, or left and then right. The two zigzags end at the same place, and neither has a tick. One turns back and the other doesn't, so if a turn back has a weight at all, their arrows differ. So "the arrow goes only by the clock's count", asked on 4.1.7.1 of paths whose legs tick, can't be asked of a single zigzag. It comes back for all of them together. -/
theorem arrow_of_one_zigzag_does_not_go_by_ticks {weight : ComplexNumber Fraction} (weight_ne_one : weight ≠ 1) :
    zigzags 1 1 = [[true, false], [false, true]] ∧ weight ^ turnsBack [true, false] ≠ weight ^ turnsBack [false, true] := by
  refine ⟨rfl, ?_⟩
  show weight ^ 1 ≠ weight ^ 0
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
  exact fun equal => weight_ne_one ((show weight = 1 * weight by constructive_ring).trans equal)

end TurnsMakeTheTick
