/-
  4.1.7.10 The ticks round a loop on a spinning thing
  ====================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_10__spinning-earth-test/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. No measured number is in this file.

  The picture. Walk round the edge of a turning roundabout. Seen from the ground you cover more ground going with the turn than going against it. More ground, fewer ticks.

  The statement, `way_round_part_near_twice_spin_times_area`. Take a road of straight legs, as many as you like, on a thing that spins steadily, run both ways in the same times and at one even pace. Call half of (ticks back - ticks forth) its way-round part. With q = 1/c²,
      | way-round part - 2·q·spin·(area gone round) |  ≤  2·q·spin·[ (a - 1)·(area gone round) + (spread + bend·a)·(area swept) ].
  a, `timeOfTick`: how much time passes outside for each tick. Far below light's speed it is 1 and a tiny share. `spread`: how uneven that is from leg to leg. `bend`: how far a leg's sine falls short of its angle. All three are conditions in the statement (`EvenPace`, `TurnsSteadily`), so "far below light's speed" is a stated number. The area swept is the same triangles from the axis, all counted as plus. No term grows with the number of legs.

  What goes in:
    - a leg's ticks squared are its time squared less q times its distance squared (page 4.1.7; `ticks_of_carried_leg_are_whole_ticks_of_step`), with the distance by Pythagoras in space;
    - legs come in whole ticks, forth and back; the tick may be as short as one likes;
    - the thing spins against what doesn't, and carries the goal of each leg along (`carriedBySpin`); that a spin keeps distances is proved;
    - corners cost no ticks (page 4.1.7.1): `ticksForth` and `ticksBack` add up the legs and nothing more;
    - for the arrow only: a tick turns it (`TurnsAnArrow` of page 4.1.7.8.2). That a thing has an arrow at all is put in. These are Tick and Arrow, both under review, and Arrow is the first half of the proposed crowd rule (docs/AXIOMS.md). Its second half, Alike, isn't used.

  What isn't covered: a smooth curve is reached only by more and shorter legs, and no limit is taken. That roads of whole ticks come near every shape isn't proved; one is shown. The part that is the same both ways (speed over the ground, height, the spin's outward pull) isn't worked out, since it drops out.

  1. One leg, exactly.  2. One leg, with a stated leftover.  3. Roads and loops.  4. The area is the loop's own, wherever the axis is.
  5. The two readings: two clocks sent opposite ways, and one neutron's two roads.  6. Counts that can't tell the ways apart.  7. The assumptions hold together.

  Known physics throughout: the leftover round a turning loop, Sagnac 1913 for light, and since then for clocks and for waves of matter.
-/
import CausalComposition.Topics.Lean_4_1_7_1__BentPaths
import CausalComposition.Topics.Lean_4_1_7_8_2__MostTicksFromArrows
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct

namespace TicksRoundALoop

open Moves.Limits.SeriesProduct (size size_nonneg)
open NumberJobs SpeedRuler Moves CircleOp TicksAlongAPath BentPaths

/-! ## 1. A leg on a spinning thing, seen from where nothing spins -/

/-- **A place on the spinning thing**, read from its axis: two ways across, and one along the axis. -/
structure Place where
  across : Fraction
  up : Fraction
  along : Fraction

/-- Pythagoras, for two places. Put in: page 4.1.7 has one line of space. It is used in space, since the area is the one seen along the axis. -/
def distanceSquare (start stop : Place) : Fraction :=
  (stop.across - start.across) * (stop.across - start.across) + (stop.up - start.up) * (stop.up - start.up) + (stop.along - start.along) * (stop.along - start.along)

/-- **Where the spin has carried a place**, seen from outside. The turn is a cosine and a sine whose squares add to one. -/
def carriedBySpin (turn : UnitCircle Fraction) (place : Place) : Place :=
  ⟨turn.1.re * place.across - turn.1.im * place.up, turn.1.im * place.across + turn.1.re * place.up, place.along⟩

/-- **A spin keeps distances.** Turn both ends alike, and they are as far apart as before. So each leg may be read from the moment it starts, however far the spin has gone by then. -/
theorem distance_square_of_carried_places (turn : UnitCircle Fraction) (start stop : Place) : distanceSquare (carriedBySpin turn start) (carriedBySpin turn stop) = distanceSquare start stop := by
  have unit : turn.1.re * turn.1.re + turn.1.im * turn.1.im = 1 := turn.2
  have : distanceSquare (carriedBySpin turn start) (carriedBySpin turn stop) - distanceSquare start stop
      = (turn.1.re * turn.1.re + turn.1.im * turn.1.im - 1) * ((stop.across - start.across) * (stop.across - start.across) + (stop.up - start.up) * (stop.up - start.up)) := by
    simp only [distanceSquare, carriedBySpin]; constructive_ring
  rw [unit] at this
  constructive_linarith

/-- **The ticks of a carried leg.** Plain words: a thing goes from one place to another while the spin carries the goal along. Seen from outside it goes a straight leg, to where the goal is by then. Its ticks are the count of page 4.1.7: time squared, less distance squared over light's speed squared. -/
def TicksOfCarriedLeg (q : Fraction) (turn : UnitCircle Fraction) (time : Fraction) (start stop : Place) (ticks : Nat) : Prop :=
  0 < ticks ∧ 0 < time ∧ time * time - q * distanceSquare start (carriedBySpin turn stop) = (ticks : Fraction) * ticks

/-- **It is page 4.1.7's count.** For a leg whose distance is a number y, these are the whole ticks of page 4.1.7, for the step (time, y). -/
theorem ticks_of_carried_leg_are_whole_ticks_of_step {q c : Fraction} (light : q * (c * c) = 1) {turn : UnitCircle Fraction} {time y : Fraction} {start stop : Place} {ticks : Nat}
    (distance_squared : y * y = distanceSquare start (carriedBySpin turn stop)) : TicksOfCarriedLeg q turn time start stop ticks ↔ WholeTicks c ⟨time, y⟩ ticks := by
  have product : plus c ⟨time, y⟩ * minus c ⟨time, y⟩ = time * time - q * (y * y) := by
    rw [← size_is_walls q c light]; simp only [psize]; constructive_ring
  unfold TicksOfCarriedLeg WholeTicks
  rw [product, distance_squared]

/-- **Twice the triangle** that a leg makes with the axis, as seen along the axis. It counts as plus when the leg goes round with the spin. -/
def areaTwiceSwept (start stop : Place) : Fraction := start.across * stop.up - start.up * stop.across

/-- **What the spin does to a leg's length.** Plain words: seen from outside, the square of the distance is the one on the ground, with a part that is the same both ways, and a part that goes by the triangle swept and changes sign with the way. Exact, for a turn of any size. -/
theorem distance_square_of_carried_leg (turn : UnitCircle Fraction) (start stop : Place) :
    distanceSquare start (carriedBySpin turn stop) = distanceSquare start stop + 2 * (1 - turn.1.re) * (start.across * stop.across + start.up * stop.up) + 2 * turn.1.im * areaTwiceSwept start stop := by
  have unit : turn.1.re * turn.1.re + turn.1.im * turn.1.im = 1 := turn.2
  have : distanceSquare start (carriedBySpin turn stop) - (distanceSquare start stop + 2 * (1 - turn.1.re) * (start.across * stop.across + start.up * stop.up) + 2 * turn.1.im * areaTwiceSwept start stop)
      = (turn.1.re * turn.1.re + turn.1.im * turn.1.im - 1) * (stop.across * stop.across + stop.up * stop.up) := by
    simp only [distanceSquare, carriedBySpin, areaTwiceSwept]; constructive_ring
  rw [unit] at this
  constructive_linarith

/-- **There and back differ by the triangle alone.** Exact: (back - forth)·(back + forth) = 4·q·sine·(twice the triangle). All that is the same both ways has dropped out: the speed over the ground, and the spin's outward pull. -/
theorem back_less_forth_times_sum_equal_four_times_sine_times_swept_area {q time : Fraction} {turn : UnitCircle Fraction} {start stop : Place} {forth back : Nat} (goes : TicksOfCarriedLeg q turn time start stop forth) (returns : TicksOfCarriedLeg q turn time stop start back) :
    ((back : Fraction) - forth) * (back + forth) = 4 * q * turn.1.im * areaTwiceSwept start stop := by
  have there := goes.2.2; have home := returns.2.2
  rw [distance_square_of_carried_leg] at there home
  have : ((back : Fraction) - forth) * (back + forth) = back * back - forth * forth := by constructive_ring
  rw [this, ← there, ← home]
  simp only [distanceSquare, areaTwiceSwept]; constructive_ring

/-! ## 2. Far below light's speed, with a stated leftover -/

/-- A number lies between its size and less its size. -/
theorem number_and_its_undoing_at_most_size (number : Fraction) : number ≤ size number ∧ -number ≤ size number := by
  unfold size; split
  · constructor <;> constructive_linarith
  · rename_i negative; have := OrderedFieldFacts.lt_of_not_le negative
    constructor <;> constructive_linarith

/-- **An even pace.** Plain words: the time that passes outside for each tick, taken over both ways of a leg, is one number for the whole road, give or take a spread. Far below light's speed that number is hardly more than one. -/
def EvenPace (timeOfTick spread time : Fraction) (forth back : Nat) : Prop :=
  (timeOfTick - spread) * ((back : Fraction) + forth) ≤ 2 * time ∧ 2 * time ≤ (timeOfTick + spread) * ((back : Fraction) + forth)

/-- **A steady spin**: in a time the thing turns by an angle spin · time. Of the angle only the sine shows, and it is less than the angle, by at most the share `bend`. The shorter the legs, the smaller that share. Only the sine is bound here, and nothing more is needed. -/
def TurnsSteadily (spin bend time : Fraction) (turn : UnitCircle Fraction) : Prop :=
  (1 - bend) * (spin * time) ≤ turn.1.im ∧ turn.1.im ≤ spin * time

/-- **Slow is enough.** Plain words: if a leg's distance, seen from outside, is a small part of what light would go, then hardly less than one tick passes for each unit of time. With q·distance² ≤ slow·time², at least the share 1 - slow of the time is ticks. -/
theorem slow_leg_keeps_nearly_all_ticks {q time slow : Fraction} (slow_not_below_nought : 0 ≤ slow) (slow_at_most_one : slow ≤ 1) {turn : UnitCircle Fraction} {start stop : Place} {ticks : Nat} (goes : TicksOfCarriedLeg q turn time start stop ticks)
    (far_below : q * distanceSquare start (carriedBySpin turn stop) ≤ slow * (time * time)) : (1 - slow) * time ≤ ticks := by
  refine OrderedFieldFacts.le_of_lt_imp_false fun fewer => ?_
  have counted : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 goes.1
  have kept : 0 ≤ (1 - slow) * time := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.le_of_lt goes.2.1)
  have first := OrderedFieldFacts.mul_lt_mul_of_pos_left fewer counted
  have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_of_lt fewer) kept
  have third : 0 ≤ slow * (1 - slow) * (time * time) := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg slow_not_below_nought (by constructive_linarith)) (OrderedFieldFacts.mul_self_nonneg _)
  have := goes.2.2
  constructive_linarith

/-- No carried leg has more ticks than the time it takes. -/
theorem ticks_at_most_time {q time : Fraction} (positive : 0 < q) {turn : UnitCircle Fraction} {start stop : Place} {ticks : Nat} (goes : TicksOfCarriedLeg q turn time start stop ticks) : (ticks : Fraction) ≤ time := by
  refine OrderedFieldFacts.le_of_lt_imp_false fun more => ?_
  have counted : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 goes.1
  have far : 0 ≤ q * distanceSquare start (carriedBySpin turn stop) := by
    refine OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) ?_
    unfold distanceSquare
    exact OrderedFieldFacts.add_nonneg (OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_self_nonneg _) (OrderedFieldFacts.mul_self_nonneg _)) (OrderedFieldFacts.mul_self_nonneg _)
  have first := OrderedFieldFacts.mul_lt_mul_of_pos_left more goes.2.1
  have second := OrderedFieldFacts.mul_lt_mul_of_pos_right more counted
  have := goes.2.2
  constructive_linarith

/-- **So slow legs have an even pace**, by speed alone: a is 1, and the spread is `spread` as soon as (1 - slow)·(1 + spread) is at least 1. (For slow = one part in a million, a spread of hardly more than one part in a million will do.) -/
theorem even_pace_of_slow_leg {q time slow spread : Fraction} (light : 0 < q) (slow_not_below_nought : 0 ≤ slow) (slow_at_most_one : slow ≤ 1) (spread_not_below_nought : 0 ≤ spread) (enough : 1 ≤ (1 - slow) * (1 + spread)) {turn : UnitCircle Fraction} {start stop : Place} {forth back : Nat}
    (goes : TicksOfCarriedLeg q turn time start stop forth) (returns : TicksOfCarriedLeg q turn time stop start back)
    (slow_forth : q * distanceSquare start (carriedBySpin turn stop) ≤ slow * (time * time)) (slow_back : q * distanceSquare stop (carriedBySpin turn start) ≤ slow * (time * time)) : EvenPace 1 spread time forth back := by
  have at_most := ticks_at_most_time light goes; have at_most_back := ticks_at_most_time light returns
  have least := slow_leg_keeps_nearly_all_ticks slow_not_below_nought slow_at_most_one goes slow_forth
  have least_back := slow_leg_keeps_nearly_all_ticks slow_not_below_nought slow_at_most_one returns slow_back
  have stretch : 0 ≤ 1 + spread := by constructive_linarith
  have up := OrderedFieldFacts.mul_le_mul_of_nonneg_left least stretch
  have up_back := OrderedFieldFacts.mul_le_mul_of_nonneg_left least_back stretch
  have all := OrderedFieldFacts.mul_le_mul_of_nonneg_right enough (OrderedFieldFacts.le_of_lt goes.2.1)
  have lost : 0 ≤ spread * ((back : Fraction) + forth) := OrderedFieldFacts.mul_nonneg spread_not_below_nought (OrderedFieldFacts.add_nonneg OrderedFieldFacts.natCast_nonneg OrderedFieldFacts.natCast_nonneg)
  unfold EvenPace
  constructor <;> constructive_linarith

/-- **The part of a leg's length that is the same both ways**: the distance over the ground, and what the spin's outward pull adds. -/
def sameBothWays (turn : UnitCircle Fraction) (start stop : Place) : Fraction := distanceSquare start stop + 2 * (1 - turn.1.re) * (start.across * stop.across + start.up * stop.up)

/-- **How even the pace is follows from the speeds, and from how little forth and back differ.** Plain words: let the part of the length that is the same both ways be between two shares of what light would go, `least` and `most` (in squares), and let forth and back differ by at most a tiny share of their sum (in squares, `apart`). Then the time for each tick lies between `low` and `high`, for any two numbers with low²·(1 - least) ≤ 1 and 1 + apart ≤ high²·(1 - most). So the spread goes by how much the speed *differs* along the road, and not by the speed. -/
theorem even_pace_of_even_speed {q time least most apart low high : Fraction} {turn : UnitCircle Fraction} {start stop : Place} {forth back : Nat} (goes : TicksOfCarriedLeg q turn time start stop forth) (returns : TicksOfCarriedLeg q turn time stop start back)
    (at_least : least * (time * time) ≤ q * sameBothWays turn start stop) (at_most : q * sameBothWays turn start stop ≤ most * (time * time)) (near : ((back : Fraction) - forth) * (back - forth) ≤ apart * (((back : Fraction) + forth) * (back + forth)))
    (positive : 0 < high) (low_enough : low * low * (1 - least) ≤ 1) (high_enough : 1 + apart ≤ high * high * (1 - most)) : EvenPace ((low + high) / 2) ((high - low) / 2) time forth back := by
  have there := goes.2.2; have home := returns.2.2
  rw [distance_square_of_carried_leg] at there home
  have squares : ((back : Fraction) + forth) * (back + forth) + (back - forth) * (back - forth) = 4 * (time * time - q * sameBothWays turn start stop) := by
    have : ((back : Fraction) + forth) * (back + forth) + (back - forth) * (back - forth) = 2 * (back * back) + 2 * (forth * forth) := by constructive_ring
    rw [this, ← there, ← home]; simp only [sameBothWays, distanceSquare, areaTwiceSwept]; constructive_ring
  have counted : (0 : Fraction) < back + forth := OrderedFieldFacts.add_pos_of_pos_of_nonneg (OrderedFieldFacts.natCast_pos.2 returns.1) OrderedFieldFacts.natCast_nonneg
  have time_square : 0 ≤ time * time := OrderedFieldFacts.mul_self_nonneg _
  have apart_square : 0 ≤ ((back : Fraction) - forth) * (back - forth) := OrderedFieldFacts.mul_self_nonneg _
  have two_time : 0 < 2 * time := by have := goes.2.1; constructive_linarith
  unfold EvenPace
  rw [show (low + high) / 2 - (high - low) / 2 = low by constructive_field, show (low + high) / 2 + (high - low) / 2 = high by constructive_field]
  generalize (back : Fraction) + forth = sum at *
  generalize ((back : Fraction) - forth) * (back - forth) = gap at *
  have lower : low * sum ≤ 2 * time := by
    refine Moves.Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt two_time) ?_
    have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith : sum * sum ≤ 4 * (1 - least) * (time * time)) (OrderedFieldFacts.mul_self_nonneg low)
    have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right low_enough time_square
    constructive_linarith
  have upper : 2 * time ≤ high * sum := by
    refine Moves.Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos positive counted)) ?_
    refine OrderedFieldFacts.le_of_lt_imp_false fun fewer => ?_
    have stretch : 0 ≤ high * high := OrderedFieldFacts.mul_self_nonneg high
    have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith : 4 * (1 - most) * (time * time) ≤ (1 + apart) * (sum * sum)) stretch
    have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right high_enough time_square
    have apart_nonneg : 0 ≤ 1 + apart := by
      refine OrderedFieldFacts.le_of_lt_imp_false fun negative => ?_
      have := OrderedFieldFacts.mul_lt_mul_of_pos_right negative (OrderedFieldFacts.mul_pos counted counted)
      have := OrderedFieldFacts.mul_pos counted counted
      constructive_linarith
    have ratio : 0 < 1 + apart := by
      rcases OrderedFieldFacts.lt_or_eq_of_le apart_nonneg with above | nought
      · exact above
      · exfalso
        have := OrderedFieldFacts.mul_pos counted counted
        have square : gap ≤ (-1) * (sum * sum) := by rw [show (-1 : Fraction) = apart by constructive_linarith]; exact near
        constructive_linarith
    have third := OrderedFieldFacts.mul_lt_mul_of_pos_left fewer ratio
    constructive_linarith
  exact ⟨lower, upper⟩

/-- The bound for numbers alone, for a leg that goes with the spin. -/
theorem difference_lies_between_from_product_with_sum {q spin timeOfTick spread bend time sine area difference sum : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (with_spin : 0 ≤ area) (spin_not_below_nought : 0 ≤ spin)
    (exact_ : difference * sum = 4 * q * sine * area) (sum_above_nought : 0 < sum) (time_at_least : (timeOfTick - spread) * sum ≤ 2 * time) (time_at_most : 2 * time ≤ (timeOfTick + spread) * sum) (least : (1 - bend) * (spin * time) ≤ sine) (most : sine ≤ spin * time) :
    (timeOfTick - (spread + bend * timeOfTick)) * (2 * q * spin * area) ≤ difference ∧ difference ≤ (timeOfTick + spread) * (2 * q * spin * area) := by
  have weight : 0 ≤ 4 * q * area := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by decide +kernel) (OrderedFieldFacts.le_of_lt light)) with_spin
  have gain : 0 ≤ 2 * q * spin * area := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by decide +kernel) (OrderedFieldFacts.le_of_lt light)) spin_not_below_nought) with_spin
  constructor
  · refine OrderedFieldFacts.le_of_mul_le_mul_right ?_ sum_above_nought
    have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left least weight
    have second := OrderedFieldFacts.mul_le_mul_of_nonneg_left time_at_least (OrderedFieldFacts.mul_nonneg (by constructive_linarith : 0 ≤ 1 - bend) gain)
    have both : 0 ≤ bend * spread * (2 * q * spin * area) * sum := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg bend_not_below_nought spread_not_below_nought) gain) (OrderedFieldFacts.le_of_lt sum_above_nought)
    rw [exact_]; constructive_linarith
  · refine OrderedFieldFacts.le_of_mul_le_mul_right ?_ sum_above_nought
    have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left most weight
    have second := OrderedFieldFacts.mul_le_mul_of_nonneg_left time_at_most gain
    rw [exact_]; constructive_linarith

/-- **One leg.** Back less forth is timeOfTick·2·q·spin·(twice the triangle), give or take the spread and the bend. -/
theorem back_less_forth_of_leg_near_twice_spin_times_swept_area {q spin timeOfTick spread bend time : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (time_not_below_nought : 0 ≤ timeOfTick) (spin_not_below_nought : 0 ≤ spin) {turn : UnitCircle Fraction} (steady : TurnsSteadily spin bend time turn) {start stop : Place} {forth back : Nat}
    (goes : TicksOfCarriedLeg q turn time start stop forth) (returns : TicksOfCarriedLeg q turn time stop start back) (even : EvenPace timeOfTick spread time forth back) :
    -((spread + bend * timeOfTick) * (2 * q * spin * size (areaTwiceSwept start stop))) ≤ ((back : Fraction) - forth) - timeOfTick * (2 * q * spin * areaTwiceSwept start stop) ∧ ((back : Fraction) - forth) - timeOfTick * (2 * q * spin * areaTwiceSwept start stop) ≤ (spread + bend * timeOfTick) * (2 * q * spin * size (areaTwiceSwept start stop)) := by
  have exact_ := back_less_forth_times_sum_equal_four_times_sine_times_swept_area goes returns
  have counted : (0 : Fraction) < back + forth := OrderedFieldFacts.add_pos_of_pos_of_nonneg (OrderedFieldFacts.natCast_pos.2 returns.1) OrderedFieldFacts.natCast_nonneg
  have extra {area : Fraction} (plus : 0 ≤ area) : 0 ≤ bend * timeOfTick * (2 * q * spin * area) := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg bend_not_below_nought time_not_below_nought) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by decide +kernel) (OrderedFieldFacts.le_of_lt light)) spin_not_below_nought) plus)
  unfold size; split
  · rename_i with_spin
    have ⟨low, high⟩ := difference_lies_between_from_product_with_sum light bend_not_below_nought bend_at_most_one spread_not_below_nought with_spin spin_not_below_nought exact_ counted even.1 even.2 steady.1 steady.2
    have := extra with_spin
    constructor <;> constructive_linarith
  · rename_i negative
    have against : 0 ≤ -areaTwiceSwept start stop := by have := OrderedFieldFacts.lt_of_not_le negative; constructive_linarith
    have ⟨low, high⟩ := difference_lies_between_from_product_with_sum (difference := (forth : Fraction) - back) (area := -areaTwiceSwept start stop) light bend_not_below_nought bend_at_most_one spread_not_below_nought against spin_not_below_nought
      (by have : ((forth : Fraction) - back) * (back + forth) = -(((back : Fraction) - forth) * (back + forth)) := by constructive_ring
          rw [this, exact_]; constructive_ring) counted even.1 even.2 steady.1 steady.2
    have := extra against
    constructor <;> constructive_linarith

/-! ## 3. A road of many legs, and a loop -/

/-- **A leg of a road**: where it ends, how long it takes, how far the spin turns meanwhile, and the ticks counted on it when it is run forth and when it is run back. -/
structure RoadLeg where
  stop : Place
  time : Fraction
  turn : UnitCircle Fraction
  forth : Nat
  back : Nat

/-- **A road run both ways** at one even pace, on a thing that spins steadily. Each leg is counted by `TicksOfCarriedLeg`, and by nothing else. -/
def RunBothWays (q spin timeOfTick spread bend : Fraction) : Place → List RoadLeg → Prop
  | _, [] => True
  | here, leg :: rest => TurnsSteadily spin bend leg.time leg.turn ∧ TicksOfCarriedLeg q leg.turn leg.time here leg.stop leg.forth ∧ TicksOfCarriedLeg q leg.turn leg.time leg.stop here leg.back ∧
      EvenPace timeOfTick spread leg.time leg.forth leg.back ∧ RunBothWays q spin timeOfTick spread bend leg.stop rest

/-- All ticks of the road, run forth. Turning a corner costs none (page 4.1.7.1). -/
def ticksForth (road : List RoadLeg) : Nat := (road.map RoadLeg.forth).sum
/-- All ticks of the road, run back. -/
def ticksBack (road : List RoadLeg) : Nat := (road.map RoadLeg.back).sum

/-- **The part that depends on the way round**: half of back less forth. -/
def wayRoundPart (road : List RoadLeg) : Fraction := ((ticksBack road : Fraction) - ticksForth road) / 2

/-- Where a road ends. -/
def endOfRoad : Place → List RoadLeg → Place
  | here, [] => here
  | _, leg :: rest => endOfRoad leg.stop rest

/-- **The area a road goes round**, as seen along the axis: the triangles that its legs make with the axis, added up with their signs. -/
def areaRound : Place → List RoadLeg → Fraction
  | _, [] => 0
  | here, leg :: rest => areaTwiceSwept here leg.stop / 2 + areaRound leg.stop rest

/-- The same triangles, all counted as plus. -/
def areaSwept : Place → List RoadLeg → Fraction
  | _, [] => 0
  | here, leg :: rest => size (areaTwiceSwept here leg.stop) / 2 + areaSwept leg.stop rest

/-- The same, before the time of a tick is set to nearly one. -/
theorem way_round_part_near_time_of_tick_times_twice_spin_times_area {q spin timeOfTick spread bend : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (time_not_below_nought : 0 ≤ timeOfTick) (spin_not_below_nought : 0 ≤ spin) : ∀ (start : Place) (road : List RoadLeg), RunBothWays q spin timeOfTick spread bend start road →
    -((spread + bend * timeOfTick) * (2 * q * spin * areaSwept start road)) ≤ wayRoundPart road - timeOfTick * (2 * q * spin * areaRound start road) ∧ wayRoundPart road - timeOfTick * (2 * q * spin * areaRound start road) ≤ (spread + bend * timeOfTick) * (2 * q * spin * areaSwept start road)
  | start, [], _ => by
    simp only [wayRoundPart, ticksBack, ticksForth, areaRound, areaSwept, List.map_nil, List.sum_nil]
    have : ((0 : Nat) : Fraction) = 0 := rfl
    rw [this]; constructor <;> constructive_linarith
  | start, leg :: rest, ⟨steady, goes, returns, even, others⟩ => by
    have ⟨low, high⟩ := back_less_forth_of_leg_near_twice_spin_times_swept_area light bend_not_below_nought bend_at_most_one spread_not_below_nought time_not_below_nought spin_not_below_nought steady goes returns even
    have ⟨rest_low, rest_high⟩ := way_round_part_near_time_of_tick_times_twice_spin_times_area light bend_not_below_nought bend_at_most_one spread_not_below_nought time_not_below_nought spin_not_below_nought leg.stop rest others
    have split_part : wayRoundPart (leg :: rest) = ((leg.back : Fraction) - leg.forth) / 2 + wayRoundPart rest := by
      unfold wayRoundPart
      rw [show ticksBack (leg :: rest) = leg.back + ticksBack rest from rfl, show ticksForth (leg :: rest) = leg.forth + ticksForth rest from rfl, OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_add]
      simp only [OrderedFieldFacts.div_def]; constructive_ring
    rw [split_part]; simp only [areaRound, areaSwept]
    constructor <;> constructive_linarith

/-- **What is left over**: the slowness times the loop's own area, and the unevenness times the area swept from the axis. Each times 2·q·spin. -/
def leftover (q spin timeOfTick spread bend : Fraction) (start : Place) (road : List RoadLeg) : Fraction :=
  2 * q * spin * ((timeOfTick - 1) * size (areaRound start road) + (spread + bend * timeOfTick) * areaSwept start road)

/-- **Twice the spin times the area, over light's speed squared.** Plain words: take any road of straight legs, as many as you like, on a thing that spins steadily, run at one even pace. The part of its count that depends on the way round is 2·q·spin·area, and what is left over is at most `leftover`. That is as small as you like, for things slow enough, legs short enough and a pace even enough. Going with the spin costs ticks. -/
theorem way_round_part_near_twice_spin_times_area {q spin timeOfTick spread bend : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (time_at_least_one : 1 ≤ timeOfTick) (spin_not_below_nought : 0 ≤ spin) {start : Place} {road : List RoadLeg} (run : RunBothWays q spin timeOfTick spread bend start road) :
    -leftover q spin timeOfTick spread bend start road ≤ wayRoundPart road - 2 * q * spin * areaRound start road ∧ wayRoundPart road - 2 * q * spin * areaRound start road ≤ leftover q spin timeOfTick spread bend start road := by
  have ⟨low, high⟩ := way_round_part_near_time_of_tick_times_twice_spin_times_area light bend_not_below_nought bend_at_most_one spread_not_below_nought (OrderedFieldFacts.le_trans (by decide +kernel) time_at_least_one) spin_not_below_nought start road run
  have ⟨one, two⟩ := number_and_its_undoing_at_most_size (areaRound start road)
  have gain : 0 ≤ (timeOfTick - 1) * (2 * q * spin) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by decide +kernel) (OrderedFieldFacts.le_of_lt light)) spin_not_below_nought)
  have up := OrderedFieldFacts.mul_le_mul_of_nonneg_left one gain
  have down := OrderedFieldFacts.mul_le_mul_of_nonneg_left two gain
  unfold leftover
  constructor <;> constructive_linarith

/-! ## 4. The area is the loop's own, wherever the axis is -/

/-- Moving a place by a step. -/
def shifted (step place : Place) : Place := ⟨place.across + step.across, place.up + step.up, place.along + step.along⟩

/-- Moving a whole road by a step. Times, turns and ticks play no part in the area. -/
def shiftedRoad (step : Place) (road : List RoadLeg) : List RoadLeg := road.map fun leg => { leg with stop := shifted step leg.stop }

/-- Moving a road changes its area only by where it starts and ends. -/
theorem area_round_of_shifted_road (step : Place) : ∀ (start : Place) (road : List RoadLeg), areaRound (shifted step start) (shiftedRoad step road) =
    areaRound start road + (step.across * ((endOfRoad start road).up - start.up) - step.up * ((endOfRoad start road).across - start.across)) / 2
  | start, [] => by simp only [shiftedRoad, List.map_nil, areaRound, endOfRoad, OrderedFieldFacts.div_def]; constructive_ring
  | start, leg :: rest => by
    have next := area_round_of_shifted_road step leg.stop rest
    unfold shiftedRoad at next ⊢
    simp only [List.map_cons, areaRound, endOfRoad]
    rw [next]; simp only [areaTwiceSwept, shifted, OrderedFieldFacts.div_def]; constructive_ring

/-- **A loop's area doesn't depend on where the axis is.** Plain words: a loop in a laboratory far from the Earth's axis has the area it has on the table. -/
theorem area_round_of_loop_is_same_wherever_axis_is (step start : Place) {road : List RoadLeg} (closed : endOfRoad start road = start) : areaRound (shifted step start) (shiftedRoad step road) = areaRound start road := by
  rw [area_round_of_shifted_road, closed, OrderedFieldFacts.div_def]; constructive_ring

/-- **It is the area of school.** A triangle with one corner on the axis, a base laid along `across` and a height above it: half of base times height. -/
theorem area_round_triangle_equal_half_base_times_height (base height foot along : Fraction) (time : Fraction) (turn : UnitCircle Fraction) (forth back : Nat) :
    areaRound ⟨0, 0, along⟩ [⟨⟨base, 0, along⟩, time, turn, forth, back⟩, ⟨⟨foot, height, along⟩, time, turn, forth, back⟩, ⟨⟨0, 0, along⟩, time, turn, forth, back⟩] = base * height / 2 := by
  simp only [areaRound, areaTwiceSwept, OrderedFieldFacts.div_def]; constructive_ring

/-- **Areas add.** Going on along a second road adds its area. So a loop can be cut into triangles. -/
theorem area_round_of_joined_roads (second : List RoadLeg) : ∀ (start : Place) (first : List RoadLeg), areaRound start (first ++ second) = areaRound start first + areaRound (endOfRoad start first) second
  | start, [] => by simp only [List.nil_append, areaRound, endOfRoad]; constructive_ring
  | start, leg :: rest => by simp only [List.cons_append, areaRound, endOfRoad]; rw [area_round_of_joined_roads second leg.stop rest]; constructive_ring

/-! ## 5. The two readings -/

/-- **The clock's reading.** Plain words: send two clocks round one loop, opposite ways, at the same pace. When they are back, they differ by 4·q·spin·area, give or take what is left over. The one that went against the spin is ahead. -/
theorem clocks_sent_opposite_ways_differ_by_four_times_spin_times_area {q spin timeOfTick spread bend : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (time_at_least_one : 1 ≤ timeOfTick) (spin_not_below_nought : 0 ≤ spin) {start : Place} {loop : List RoadLeg} (run : RunBothWays q spin timeOfTick spread bend start loop) :
    -(2 * leftover q spin timeOfTick spread bend start loop) ≤ ((ticksBack loop : Fraction) - ticksForth loop) - 4 * q * spin * areaRound start loop ∧ ((ticksBack loop : Fraction) - ticksForth loop) - 4 * q * spin * areaRound start loop ≤ 2 * leftover q spin timeOfTick spread bend start loop := by
  have ⟨low, high⟩ := way_round_part_near_twice_spin_times_area light bend_not_below_nought bend_at_most_one spread_not_below_nought time_at_least_one spin_not_below_nought run
  unfold wayRoundPart at low high
  constructor <;> constructive_linarith

/-- A road run the other way, as a road of its own. -/
def runBackwards : Place → List RoadLeg → List RoadLeg
  | _, [] => []
  | here, leg :: rest => runBackwards leg.stop rest ++ [⟨here, leg.time, leg.turn, leg.back, leg.forth⟩]

theorem end_of_joined_roads (second : List RoadLeg) : ∀ (start : Place) (first : List RoadLeg), endOfRoad start (first ++ second) = endOfRoad (endOfRoad start first) second
  | _, [] => rfl
  | _, leg :: rest => end_of_joined_roads second leg.stop rest

theorem road_run_backwards_ends_at_start : ∀ (start : Place) (road : List RoadLeg), endOfRoad (endOfRoad start road) (runBackwards start road) = start
  | _, [] => rfl
  | start, leg :: rest => by
    show endOfRoad (endOfRoad leg.stop rest) (runBackwards leg.stop rest ++ [_]) = start
    rw [end_of_joined_roads]; rfl

theorem joined_roads_run_both_ways {q spin timeOfTick spread bend : Fraction} {second : List RoadLeg} : ∀ {start : Place} {first : List RoadLeg}, RunBothWays q spin timeOfTick spread bend start first → RunBothWays q spin timeOfTick spread bend (endOfRoad start first) second → RunBothWays q spin timeOfTick spread bend start (first ++ second)
  | _, [], _, runs => runs
  | _, _ :: _, ⟨steady, goes, returns, even, others⟩, runs => ⟨steady, goes, returns, even, joined_roads_run_both_ways others runs⟩

/-- An even pace is even the other way round too. -/
theorem even_pace_is_even_the_other_way {timeOfTick spread time : Fraction} {forth back : Nat} (even : EvenPace timeOfTick spread time forth back) : EvenPace timeOfTick spread time back forth := by
  unfold EvenPace at even ⊢; constructor <;> constructive_linarith

theorem road_run_backwards_runs_both_ways {q spin timeOfTick spread bend : Fraction} : ∀ {start : Place} {road : List RoadLeg}, RunBothWays q spin timeOfTick spread bend start road → RunBothWays q spin timeOfTick spread bend (endOfRoad start road) (runBackwards start road)
  | _, [], _ => trivial
  | start, leg :: rest, ⟨steady, goes, returns, even, others⟩ => by
    refine joined_roads_run_both_ways (road_run_backwards_runs_both_ways others) ?_
    rw [show endOfRoad (endOfRoad start (leg :: rest)) (runBackwards leg.stop rest) = leg.stop from road_run_backwards_ends_at_start leg.stop rest]
    exact ⟨steady, returns, goes, even_pace_is_even_the_other_way even, trivial⟩

theorem ticks_of_joined_roads_add (first second : List RoadLeg) : ticksForth (first ++ second) = ticksForth first + ticksForth second ∧ ticksBack (first ++ second) = ticksBack first + ticksBack second := by
  constructor
  · simp only [ticksForth, List.map_append, List.sum_append]
  · simp only [ticksBack, List.map_append, List.sum_append]

theorem ticks_of_road_run_backwards_swap : ∀ (start : Place) (road : List RoadLeg), ticksForth (runBackwards start road) = ticksBack road ∧ ticksBack (runBackwards start road) = ticksForth road
  | _, [] => ⟨rfl, rfl⟩
  | _, leg :: rest => by
    have ⟨one, two⟩ := ticks_of_road_run_backwards_swap leg.stop rest
    constructor
    · show ticksForth (runBackwards leg.stop rest ++ [_]) = leg.back + ticksBack rest
      rw [(ticks_of_joined_roads_add _ _).1, one, Nat.add_comm]; rfl
    · show ticksBack (runBackwards leg.stop rest ++ [_]) = leg.forth + ticksForth rest
      rw [(ticks_of_joined_roads_add _ _).2, two, Nat.add_comm]; rfl

/-- **Two roads that part and meet make one loop**: out along the first, and home along the second. -/
def loopOfTwoRoads (start : Place) (first second : List RoadLeg) : List RoadLeg := first ++ runBackwards start second

/-- The loop closes. -/
theorem loop_of_two_roads_closes {start : Place} {first second : List RoadLeg} (meet : endOfRoad start first = endOfRoad start second) : endOfRoad start (loopOfTwoRoads start first second) = start := by
  unfold loopOfTwoRoads; rw [end_of_joined_roads, meet, road_run_backwards_ends_at_start]

/-- **The two roads' gap is the loop's leftover.** The way-round part of the first road, less that of the second, is the way-round part of the loop. -/
theorem way_round_part_of_loop_of_two_roads (start : Place) (first second : List RoadLeg) : wayRoundPart (loopOfTwoRoads start first second) = wayRoundPart first - wayRoundPart second := by
  have ⟨one, two⟩ := ticks_of_joined_roads_add first (runBackwards start second)
  have ⟨three, four⟩ := ticks_of_road_run_backwards_swap start second
  unfold wayRoundPart loopOfTwoRoads
  rw [one, two, three, four, OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_add]
  simp only [OrderedFieldFacts.div_def]; constructive_ring

/-- **The neutron's reading, in ticks.** Plain words: one neutron, two roads that part and meet. The part of the gap between their counts that changes sign with the way round is 2·q·spin·(the area between the roads), give or take what is left over. It is the same theorem as the clock's, for the loop that the two roads make. In ticks it holds for any two roads. Read of one neutron, it rests on *Arrow*, that a thing has one, which is put in and under review (docs/AXIOMS.md). -/
theorem gap_of_two_roads_near_twice_spin_times_area {q spin timeOfTick spread bend : Fraction} (light : 0 < q) (bend_not_below_nought : 0 ≤ bend) (bend_at_most_one : bend ≤ 1) (spread_not_below_nought : 0 ≤ spread) (time_at_least_one : 1 ≤ timeOfTick) (spin_not_below_nought : 0 ≤ spin) {start : Place} {first second : List RoadLeg}
    (run_first : RunBothWays q spin timeOfTick spread bend start first) (run_second : RunBothWays q spin timeOfTick spread bend start second) (meet : endOfRoad start first = endOfRoad start second) :
    -leftover q spin timeOfTick spread bend start (loopOfTwoRoads start first second) ≤ (wayRoundPart first - wayRoundPart second) - 2 * q * spin * areaRound start (loopOfTwoRoads start first second) ∧
      (wayRoundPart first - wayRoundPart second) - 2 * q * spin * areaRound start (loopOfTwoRoads start first second) ≤ leftover q spin timeOfTick spread bend start (loopOfTwoRoads start first second) := by
  rw [← way_round_part_of_loop_of_two_roads start first second]
  exact way_round_part_near_twice_spin_times_area light bend_not_below_nought bend_at_most_one spread_not_below_nought time_at_least_one spin_not_below_nought (joined_roads_run_both_ways run_first (by rw [meet]; exact road_run_backwards_runs_both_ways run_second))

/-- **The neutron's reading, as an arrow.** A tick turns the arrow (`turn`, put in, and nothing about spin is in it). Run one road forth and the other back, or both the other way round: the arrow of the loop turns further by twice the way-round part. No second rule about spin comes in. Read of a neutron, it rests on *Arrow*, that a thing has one, which is put in and under review (docs/AXIOMS.md). -/
theorem arrow_turns_by_twice_the_way_round_part {K : Type} [Lean.Grind.CommRing K] {turn : Fraction → K} (turns : MostTicksFromArrows.TurnsAnArrow turn) (loop : List RoadLeg) :
    turn (ticksBack loop) = turn (ticksForth loop) * turn (2 * wayRoundPart loop) := by
  rw [← turns.together]; refine congrArg turn ?_
  unfold wayRoundPart; constructive_field

/-! ## 6. Rivals that can't tell the two ways round apart -/

/-- A count that goes by a rule for each leg, added up along the road, run forth and run back. -/
def countThereBy (rule : Place → Place → Fraction → Fraction) : Place → List RoadLeg → Fraction
  | _, [] => 0
  | here, leg :: rest => rule here leg.stop leg.time + countThereBy rule leg.stop rest
def countBackBy (rule : Place → Place → Fraction → Fraction) : Place → List RoadLeg → Fraction
  | _, [] => 0
  | here, leg :: rest => rule leg.stop here leg.time + countBackBy rule leg.stop rest

/-- **A rule that reads the same both ways leaves no way-round part.** So a hill of any shape doesn't (it goes by place and by how long one stays), and neither does speed over the ground. -/
theorem rule_that_is_same_both_ways_has_no_way_round_part {rule : Place → Place → Fraction → Fraction} (same : ∀ start stop time, rule start stop time = rule stop start time) : ∀ (start : Place) (road : List RoadLeg), countBackBy rule start road = countThereBy rule start road
  | _, [] => rfl
  | start, leg :: rest => by simp only [countThereBy, countBackBy]; rw [same leg.stop start, rule_that_is_same_both_ways_has_no_way_round_part same leg.stop rest]

/-- The hill: a rate that goes by place only, read at both ends of the leg, times the time. -/
def hill (rate : Place → Fraction) (start stop : Place) (time : Fraction) : Fraction := time * ((rate start + rate stop) / 2)
/-- The square of the count by speed over the ground, spin left out. -/
def squareByOwnSpeed (q : Fraction) (start stop : Place) (time : Fraction) : Fraction := time * time - q * distanceSquare start stop

theorem hill_and_own_speed_read_the_same_both_ways (rate : Place → Fraction) (q : Fraction) (start stop : Place) (time : Fraction) : hill rate start stop time = hill rate stop start time ∧ squareByOwnSpeed q start stop time = squareByOwnSpeed q stop start time := by
  constructor
  · simp only [hill, OrderedFieldFacts.div_def]; constructive_ring
  · simp only [squareByOwnSpeed, distanceSquare]; constructive_ring

/-! ## 7. The assumptions hold together -/

/-- **A steady spin has such turns, for legs as short as you like.** For an angle a = spin·time, half the angle's fraction a/2 gives a turn whose sine is a/(1 + a²/4): less than a, by a share of at most a²/4. The usual sine lies in the same band. -/
theorem steady_turn_exists {spin time bend : Fraction} (spin_not_below_nought : 0 ≤ spin) (time_not_below_nought : 0 ≤ time) (legs_are_short : spin * time * (spin * time) ≤ 4 * bend) : ∃ turn : UnitCircle Fraction, TurnsSteadily spin bend time turn := by
  have angle_nonneg : 0 ≤ spin * time := OrderedFieldFacts.mul_nonneg spin_not_below_nought time_not_below_nought
  unfold TurnsSteadily
  generalize spin * time = angle at *
  have square_nonneg := OrderedFieldFacts.mul_self_nonneg angle
  have positive : 0 < 4 + angle * angle := by constructive_linarith
  have inverse := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt positive)
  have inverse_positive := OrderedFieldFacts.inv_pos_of_pos positive
  generalize (4 + angle * angle)⁻¹ = part at *
  refine ⟨⟨⟨(4 - angle * angle) * part, 4 * angle * part⟩, ?_⟩, ?_, ?_⟩
  · show (4 - angle * angle) * part * ((4 - angle * angle) * part) + 4 * angle * part * (4 * angle * part) = 1
    calc _ = ((4 + angle * angle) * part) * ((4 + angle * angle) * part) := by constructive_ring
      _ = 1 := by rw [inverse]; constructive_ring
  · show (1 - bend) * angle ≤ 4 * angle * part
    have small := OrderedFieldFacts.mul_le_mul_of_nonneg_left legs_are_short angle_nonneg
    have less : 4 * part ≤ 1 := by have := OrderedFieldFacts.mul_nonneg square_nonneg (OrderedFieldFacts.le_of_lt inverse_positive); constructive_linarith
    have cube : 0 ≤ angle * (angle * angle) := OrderedFieldFacts.mul_nonneg angle_nonneg square_nonneg
    have lost := OrderedFieldFacts.mul_le_mul_of_nonneg_right less cube
    have whole : angle = 4 * angle * part + angle * (angle * angle) * part := by
      calc angle = angle * ((4 + angle * angle) * part) := by rw [inverse]; constructive_ring
        _ = _ := by constructive_ring
    constructive_linarith
  · show 4 * angle * part ≤ angle
    have : 0 ≤ angle * (angle * angle) * part := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg angle_nonneg square_nonneg) (OrderedFieldFacts.le_of_lt inverse_positive)
    have whole : angle = 4 * angle * part + angle * (angle * angle) * part := by
      calc angle = angle * ((4 + angle * angle) * part) := by rw [inverse]; constructive_ring
        _ = _ := by constructive_ring
    constructive_linarith

/-- A turn with cosine 816/865 and sine 287/865. -/
def exampleTurn : UnitCircle Fraction := ⟨⟨816 / 865, 287 / 865⟩, by decide +kernel⟩
/-- A square round the axis. Each side takes 145 units of time, and counts 143 ticks with the spin and 144 against it. -/
def exampleLoop : List RoadLeg := [⟨⟨-14, 9 / 2, 0⟩, 145, exampleTurn, 143, 144⟩, ⟨⟨-9 / 2, -14, 0⟩, 145, exampleTurn, 143, 144⟩, ⟨⟨14, -9 / 2, 0⟩, 145, exampleTurn, 143, 144⟩, ⟨⟨9 / 2, 14, 0⟩, 145, exampleTurn, 143, 144⟩]
/-- How fast it spins: 287 parts in 125425 of a unit angle for each unit of time. -/
def exampleSpin : Fraction := 287 / 125425

/-- **All that is assumed of a road can be had at once,** in whole ticks: this loop closes, runs both ways, and has the way-round part 2 where 2·spin·area is 2 less a hundredth or two. -/
theorem assumptions_hold_together : endOfRoad ⟨9 / 2, 14, 0⟩ exampleLoop = ⟨9 / 2, 14, 0⟩ ∧ RunBothWays 1 exampleSpin (290 / 287) 0 0 ⟨9 / 2, 14, 0⟩ exampleLoop ∧ wayRoundPart exampleLoop = 2 ∧ areaRound ⟨9 / 2, 14, 0⟩ exampleLoop = 865 / 2 := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel⟩
  unfold exampleLoop RunBothWays
  simp only [RunBothWays, TurnsSteadily, TicksOfCarriedLeg, EvenPace]
  decide +kernel

end TicksRoundALoop
