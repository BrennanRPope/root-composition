/-
  4.1.7.8.1 Height in the count
  =============================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_8__two-target-test/4_1_7_8_1__height-in-the-count/README.md.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A stone rests on a ledge, runs down a ramp and off along the ground. It could have set off a little later. Then it would
  have had more ticks on the ledge, where clocks run faster. But it would have had to hurry on the ground, and a hurried clock
  loses ticks. The road that counts the most is where the two just balance.

  The one new assumption, `TakesTheRoadOfMostTicks`: of the roads open to it, a thing left to run takes the one on which it
  counts the most ticks. It is a hypothesis here. 4.1.7.8.2 gets it, for these roads, from the proposed crowd rule, under review.

  1. The balance. `most_ticks_balance`: on such a road the count at each level, times the time that a tick takes on that
     leg, is the same on both levels. `high_clock_equal_low_clock_times_dilation` reads it for the clocks.
  2. Nothing is got from the assumption alone. `no_gain_no_fall`: with a count that is the same at every height, nothing
     would speed up by falling.
  3. The gain. `gain_of_clock_is_fall_rate_times_height`: with things falling at the rate g, the gain of a clock is g times
     the height over the square of light's speed, for every g and every height, to first order. No measured number is used
     up to here.
  4. The test. `clock_target_met`, `neutron_target_met`, and both in one:
     `both_targets_met_if_things_take_the_road_of_most_ticks`. That a neutron's arrow counts ticks as a clock does is put in by hand
     and disputed (4.1.7.8).
  5. Not hollow. `assumptions_hold_together`: some count and some falls keep all the assumptions at once.

  Known physics throughout: a freely falling thing takes the path on which its own clock reads the most, and clocks higher up
  run faster. What is ours is the short proof on whole ticks and fractions, with no derivative and no square root.
-/
import CausalComposition.Topics.Lean_4_1_7_8__TwoTargetTest

namespace HeightInTheCount

open NumberJobs SpeedRuler CausalOrder Moves TicksAlongAPath TwoTargetTest

/-- **A road with a descent.** Plain words: a thing runs along a high level, comes down, and runs on along a low level. Only the two level legs are written down, each a whole number of its own ticks long. The descent between them, turns included, is the same whenever it begins, so it drops out of every comparison here. That a turn adds nothing is assumed on page 4.1.7.1, and that the moment doesn't matter is how the test's count is made: it hears a height and a step, and no moment. -/
structure RoadWithDescent (c : Fraction) where
  highLeg : V
  highTicks : Nat
  highWhole : WholeTicks c highLeg highTicks
  lowLeg : V
  lowTicks : Nat
  lowWhole : WholeTicks c lowLeg lowTicks

/-- The same leg made `times` as long, at the same speed, with `later` more time spent on it. The place it ends at stays. -/
def longerLeg (times : Nat) (later : Fraction) (leg : V) : V := ⟨times * leg.x + later, times * leg.y⟩

/-- **Room for so many ticks.** Plain words: a step has room for n ticks if n is at most what the straight run counts. Bends waste ticks (page 4.1.7.2), so a road with that step can count n. Formally: the step goes forward and n² is at most the product of its two light readings. -/
def HasRoomFor (c : Fraction) (step : V) (ticks : Nat) : Prop :=
  0 < step.x ∧ (ticks : Fraction) * ticks ≤ plus c step * minus c step

/-- **No descent at another moment counts more.** Plain words: begin the descent earlier or later, by any amount, on this road or on one with longer level legs at the same speeds. The two ends stay where they are. The road with straight legs counts at least as much as any of these. Longer legs are asked for because ticks are whole: on a long road a tick is as small a share as one likes. Formally: count(high, a ticks) + count(low, b ticks) ≤ count(high, leg) + count(low, leg) whenever the slid legs have room for a and b ticks. -/
def CountsTheMost (c : Fraction) (count : Fraction → V → Fraction) (high low : Fraction) (road : RoadWithDescent c) : Prop :=
  ∀ (times : Nat) (later : Fraction) (above below : Nat), 0 < times →
    HasRoomFor c (longerLeg times later road.highLeg) above → HasRoomFor c (longerLeg times (-later) road.lowLeg) below →
    count high ⟨(above : Fraction), 0⟩ + count low ⟨(below : Fraction), 0⟩ ≤ count high (longerLeg times 0 road.highLeg) + count low (longerLeg times 0 road.lowLeg)

/-- The two light readings of the longer leg multiply to times²·(those of the leg) + 2·later·times·(its time) + later². -/
theorem product_of_readings_of_longer_leg {c : Fraction} (times : Nat) (later : Fraction) (leg : V) :
    plus c (longerLeg times later leg) * minus c (longerLeg times later leg) = (times : Fraction) * times * (plus c leg * minus c leg) + 2 * later * (times * leg.x) + later * later := by
  unfold plus minus longerLeg
  simp only [OrderedFieldFacts.div_def]
  constructive_ring

/-- A leg of whole ticks, made longer at the same speed, is that many times as many ticks. -/
theorem wholeTicks_longerLeg {c : Fraction} {times ticks : Nat} {leg : V} (positive : 0 < times) (whole : WholeTicks c leg ticks) :
    WholeTicks c (longerLeg times 0 leg) (times * ticks) := by
  refine ⟨Nat.mul_pos positive whole.1, ?_, ?_⟩
  · show 0 < (times : Fraction) * leg.x + 0
    rw [Fraction.add_zero]; exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.natCast_pos.2 positive) whole.2.1
  · rw [product_of_readings_of_longer_leg, whole.2.2, OrderedFieldFacts.natCast_mul]; constructive_ring

/-- A wait of n ticks counts n times one tick. -/
theorem count_of_wait {mark : V → Fraction} (adds : AddsAtRest (· + ·) 0 mark) (ticks : Nat) : mark ⟨(ticks : Fraction), 0⟩ = (ticks : Fraction) * mark tick := by
  rw [eq_marksInARow_of_addsAtRest adds, marksInARow_add_eq_mul]

/-- Two fractions have a common number of parts: a = times·first and b = times·second in whole numbers. -/
theorem exists_two_wholes_over_one {first second : Fraction} (first_nonneg : 0 ≤ first) (second_nonneg : 0 ≤ second) :
    ∃ above below times : Nat, 0 < times ∧ (above : Fraction) = times * first ∧ (below : Fraction) = times * second := by
  have ⟨p, hp⟩ := Fraction.exists_mk first
  have ⟨r, hr⟩ := Fraction.exists_mk second
  have np := Fraction.mk_mul_den p
  have nr := Fraction.mk_mul_den r
  rw [hp] at np; rw [hr] at nr
  have dp : ((p.den.toNat : Nat) : Int) = p.den := Int.toNat_of_nonneg (Int.le_of_lt p.den_pos)
  have dr : ((r.den.toNat : Nat) : Int) = r.den := Int.toNat_of_nonneg (Int.le_of_lt r.den_pos)
  have p_den : ((p.den.toNat : Nat) : Fraction) = (p.den : Fraction) := by rw [← Fraction.intCast_natCast, dp]
  have r_den : ((r.den.toNat : Nat) : Fraction) = (r.den : Fraction) := by rw [← Fraction.intCast_natCast, dr]
  have hpn : 0 ≤ p.num := by
    have h := first_nonneg; rw [← hp] at h
    have h : (0 : Int) * p.den ≤ p.num * 1 := h
    rwa [Int.zero_mul, Int.mul_one] at h
  have hrn : 0 ≤ r.num := by
    have h := second_nonneg; rw [← hr] at h
    have h : (0 : Int) * r.den ≤ r.num * 1 := h
    rwa [Int.zero_mul, Int.mul_one] at h
  have p_num : ((p.num.toNat : Nat) : Fraction) = (p.num : Fraction) := by rw [← Fraction.intCast_natCast, Int.toNat_of_nonneg hpn]
  have r_num : ((r.num.toNat : Nat) : Fraction) = (r.num : Fraction) := by rw [← Fraction.intCast_natCast, Int.toNat_of_nonneg hrn]
  refine ⟨p.num.toNat * r.den.toNat, r.num.toNat * p.den.toNat, p.den.toNat * r.den.toNat, ?_, ?_, ?_⟩
  · have a : 0 < p.den.toNat := Int.ofNat_lt.1 (by rw [dp]; exact p.den_pos)
    have b : 0 < r.den.toNat := Int.ofNat_lt.1 (by rw [dr]; exact r.den_pos)
    exact Nat.mul_pos a b
  · rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_mul, p_num, r_den, p_den, ← np]; constructive_ring
  · rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_mul, r_num, r_den, p_den, ← nr]; constructive_ring

/-- The same comparison in shares of a tick, for the road as it is. A share becomes whole ticks on a road that is long enough. -/
theorem counts_the_most_in_shares_of_a_tick {c : Fraction} {count : Fraction → V → Fraction} {high low q : Fraction} {road : RoadWithDescent c} (light : q * (c * c) = 1)
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height))
    (most : CountsTheMost c count high low road) {later above below : Fraction} (above_nonneg : 0 ≤ above) (below_nonneg : 0 ≤ below)
    (high_time : 0 < road.highLeg.x + later) (low_time : 0 < road.lowLeg.x + -later)
    (room_above : above * above ≤ (road.highTicks : Fraction) * road.highTicks + 2 * later * road.highLeg.x + later * later)
    (room_below : below * below ≤ (road.lowTicks : Fraction) * road.lowTicks + 2 * -later * road.lowLeg.x + -later * -later) :
    above * count high tick + below * count low tick ≤ (road.highTicks : Fraction) * count high tick + (road.lowTicks : Fraction) * count low tick := by
  have ⟨a, b, times, positive, a_eq, b_eq⟩ := exists_two_wholes_over_one above_nonneg below_nonneg
  have times_pos : (0 : Fraction) < times := OrderedFieldFacts.natCast_pos.2 positive
  have square_nonneg := OrderedFieldFacts.mul_self_nonneg (times : Fraction)
  have key := most times (times * later) a b positive ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [count_of_wait (adds _), count_of_wait (adds _), clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive road.highWhole),
      clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive road.lowWhole), a_eq, b_eq, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_mul] at key
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := (times : Fraction)) ?_ times_pos
    calc _ = times * above * count high tick + times * below * count low tick := by constructive_ring
      _ ≤ _ := key
      _ = _ := by constructive_ring
  · show 0 < (times : Fraction) * road.highLeg.x + times * later
    rw [← Fraction.left_distrib]; exact OrderedFieldFacts.mul_pos times_pos high_time
  · rw [product_of_readings_of_longer_leg, road.highWhole.2.2, a_eq]
    calc _ = above * above * (times * times) := by constructive_ring
      _ ≤ _ := OrderedFieldFacts.mul_le_mul_of_nonneg_right room_above square_nonneg
      _ = _ := by constructive_ring
  · show 0 < (times : Fraction) * road.lowLeg.x + -(times * later)
    have := OrderedFieldFacts.mul_pos times_pos low_time
    calc (0 : Fraction) < _ := this
      _ = _ := by constructive_ring
  · rw [product_of_readings_of_longer_leg, road.lowWhole.2.2, b_eq]
    calc _ = below * below * (times * times) := by constructive_ring
      _ ≤ _ := OrderedFieldFacts.mul_le_mul_of_nonneg_right room_below square_nonneg
      _ = _ := by constructive_ring

/-- A leg given `later` more time has room for ticks·(1 + z − z²) ticks, where z is later·time over ticks², when z is at most a third either way. This takes the place of a square root. -/
theorem share_has_room {ticks time later share : Fraction} (is_share : share * (ticks * ticks) = later * time)
    (above : 3 * share ≤ 1) (below : -1 ≤ 3 * share) :
    ticks * (1 + share - share * share) * (ticks * (1 + share - share * share)) ≤ ticks * ticks + 2 * later * time + later * later := by
  have small : 0 ≤ 1 + 2 * share - share * share := by
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le above) (OrderedFieldFacts.sub_nonneg_of_le below)
    constructive_linarith
  have gap := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg (ticks * share)) small
  have square := OrderedFieldFacts.mul_self_nonneg later
  have two : 2 * later * time = 2 * (share * (ticks * ticks)) := by rw [is_share]; constructive_ring
  rw [two]
  constructive_linarith

/-- That number of ticks isn't below nought. -/
theorem ticks_in_slid_leg_are_not_below_nought {ticks share : Fraction} (positive : 0 < ticks) (above : 3 * share ≤ 1) (below : -1 ≤ 3 * share) : 0 ≤ ticks * (1 + share - share * share) := by
  refine OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) ?_
  have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le above) (OrderedFieldFacts.sub_nonneg_of_le below)
  constructive_linarith

/-- A step small enough for several bounds at once. -/
theorem step_small_enough_for_bounds {off scale bound step : Fraction} (scale_nonneg : 0 ≤ scale) (bounded : scale * (1 + off * off) ≤ bound) (positive : 0 < step) (inverse : bound * step = 1) :
    scale * (off * step) ≤ 1 ∧ -1 ≤ scale * (off * step) := by
  have least := OrderedFieldFacts.mul_self_nonneg (off - 1 / 2)
  have most := OrderedFieldFacts.mul_self_nonneg (off + 1 / 2)
  have up : off ≤ 1 + off * off := by constructive_linarith
  have down : -off ≤ 1 + off * off := by constructive_linarith
  have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left up scale_nonneg) bounded) (OrderedFieldFacts.le_of_lt positive)
  have h2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left down scale_nonneg) bounded) (OrderedFieldFacts.le_of_lt positive)
  rw [inverse] at h1 h2
  exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **The balance.** Plain words: on a road of most ticks, what a clock counts at the high level, times the time that a tick takes the thing there, equals the same at the low level. Beginning the descent a little later wins as much above as it costs below. *Shape:* the total, drawn against the moment of descent, is level at its top. Formally: count(high, tick)·(x₁/n₁) = count(low, tick)·(x₂/n₂) for legs of n₁ and n₂ ticks that take the times x₁ and x₂. *Known:* the energy of a falling thing is kept; the rule of refraction, with ticks in place of time. -/
theorem most_ticks_balance {c : Fraction} {count : Fraction → V → Fraction} {high low q : Fraction} {road : RoadWithDescent c} (light : q * (c * c) = 1)
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height))
    (most : CountsTheMost c count high low road) :
    count high tick * (road.highLeg.x / road.highTicks) = count low tick * (road.lowLeg.x / road.lowTicks) := by
  have p1 : (0 : Fraction) < road.highTicks := OrderedFieldFacts.natCast_pos.2 road.highWhole.1
  have p2 : (0 : Fraction) < road.lowTicks := OrderedFieldFacts.natCast_pos.2 road.lowWhole.1
  have t1 := road.highWhole.2.1
  have t2 := road.lowWhole.2.1
  have key := fun later above below => @counts_the_most_in_shares_of_a_tick c count high low q road light same adds most later above below
  generalize count high tick = rh at key ⊢
  generalize count low tick = rl at key ⊢
  generalize (road.highTicks : Fraction) = n1 at *
  generalize (road.lowTicks : Fraction) = n2 at *
  generalize road.highLeg.x = x1 at *
  generalize road.lowLeg.x = x2 at *
  clear most same adds light
  -- inverses
  obtain ⟨i1, i1_eq, i1_pos⟩ : ∃ i, n1 * i = 1 ∧ 0 < i := ⟨n1⁻¹, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt p1), OrderedFieldFacts.inv_pos_of_pos p1⟩
  obtain ⟨i2, i2_eq, i2_pos⟩ : ∃ i, n2 * i = 1 ∧ 0 < i := ⟨n2⁻¹, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt p2), OrderedFieldFacts.inv_pos_of_pos p2⟩
  obtain ⟨j1, j1_eq, j1_pos⟩ : ∃ i, x1 * i = 1 ∧ 0 < i := ⟨x1⁻¹, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt t1), OrderedFieldFacts.inv_pos_of_pos t1⟩
  obtain ⟨j2, j2_eq, j2_pos⟩ : ∃ i, x2 * i = 1 ∧ 0 < i := ⟨x2⁻¹, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt t2), OrderedFieldFacts.inv_pos_of_pos t2⟩
  have d1 : x1 / n1 = x1 * i1 := OrderedFieldFacts.div_eq_of_eq_mul (OrderedFieldFacts.ne_of_gt p1) (by rw [Fraction.mul_assoc, Fraction.mul_comm i1, i1_eq, Fraction.mul_one])
  have d2 : x2 / n2 = x2 * i2 := OrderedFieldFacts.div_eq_of_eq_mul (OrderedFieldFacts.ne_of_gt p2) (by rw [Fraction.mul_assoc, Fraction.mul_comm i2, i2_eq, Fraction.mul_one])
  rw [d1, d2]
  if equal : rh * (x1 * i1) = rl * (x2 * i2) then exact equal else
  refine absurd ?_ (OrderedFieldFacts.lt_irrefl (0 : Fraction))
  generalize off_def : rh * (x1 * i1) - rl * (x2 * i2) = off
  have off_nonzero : off ≠ 0 := fun nought => equal (by rw [nought] at off_def; constructive_linarith)
  let k1 := x1 * i1 * i1
  let k2 := x2 * i2 * i2
  let bend := rh * n1 * (k1 * k1) + rl * n2 * (k2 * k2)
  have k1_nonneg : 0 ≤ k1 := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos t1 i1_pos) i1_pos)
  have k2_nonneg : 0 ≤ k2 := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos t2 i2_pos) i2_pos)
  let room := 1 + off * off
  have room_pos : 0 < room := by have := OrderedFieldFacts.mul_self_nonneg off; show 0 < 1 + off * off; constructive_linarith
  let bound := 2 + bend * bend + (3 * k1) * room + (3 * k2) * room + (2 * j1) * room + (2 * j2) * room
  have three_k1 : 0 ≤ 3 * k1 := by constructive_linarith
  have three_k2 : 0 ≤ 3 * k2 := by constructive_linarith
  have two_j1 : 0 ≤ 2 * j1 := by constructive_linarith
  have two_j2 : 0 ≤ 2 * j2 := by constructive_linarith
  have room_nonneg := OrderedFieldFacts.le_of_lt room_pos
  have a1 := OrderedFieldFacts.mul_nonneg three_k1 room_nonneg
  have a2 := OrderedFieldFacts.mul_nonneg three_k2 room_nonneg
  have a3 := OrderedFieldFacts.mul_nonneg two_j1 room_nonneg
  have a4 := OrderedFieldFacts.mul_nonneg two_j2 room_nonneg
  have a5 := OrderedFieldFacts.mul_self_nonneg bend
  have bound_def : bound = 2 + bend * bend + (3 * k1) * room + (3 * k2) * room + (2 * j1) * room + (2 * j2) * room := rfl
  have bound_pos : 0 < bound := by rw [bound_def]; constructive_linarith
  obtain ⟨step, step_eq, step_pos⟩ : ∃ i, bound * i = 1 ∧ 0 < i := ⟨bound⁻¹, OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt bound_pos), OrderedFieldFacts.inv_pos_of_pos bound_pos⟩
  have ⟨u1, l1⟩ := step_small_enough_for_bounds (off := off) three_k1 (by show _ * room ≤ _; rw [bound_def]; constructive_linarith) step_pos step_eq
  have ⟨u2, l2⟩ := step_small_enough_for_bounds (off := off) three_k2 (by show _ * room ≤ _; rw [bound_def]; constructive_linarith) step_pos step_eq
  have ⟨u3, l3⟩ := step_small_enough_for_bounds (off := off) two_j1 (by show _ * room ≤ _; rw [bound_def]; constructive_linarith) step_pos step_eq
  have ⟨u4, l4⟩ := step_small_enough_for_bounds (off := off) two_j2 (by show _ * room ≤ _; rw [bound_def]; constructive_linarith) step_pos step_eq
  have b1 : bend * step < 1 := by
    have : bend < bound := by have := OrderedFieldFacts.mul_self_nonneg (bend - 1 / 2); rw [bound_def]; constructive_linarith
    rw [← step_eq]; exact OrderedFieldFacts.mul_lt_mul_of_pos_right this step_pos
  generalize later_def : off * step = later at *
  have r1 := key later (n1 * (1 + k1 * later - k1 * later * (k1 * later))) (n2 * (1 + -(k2 * later) - -(k2 * later) * -(k2 * later)))
    (ticks_in_slid_leg_are_not_below_nought p1 (by constructive_linarith) (by constructive_linarith)) (ticks_in_slid_leg_are_not_below_nought p2 (by constructive_linarith) (by constructive_linarith)) ?_ ?_
    (share_has_room ?_ (by constructive_linarith) (by constructive_linarith)) (share_has_room ?_ (by constructive_linarith) (by constructive_linarith))
  · -- conclude
    have e1 : n1 * k1 = x1 * i1 := by show n1 * (x1 * i1 * i1) = _; calc _ = x1 * i1 * (n1 * i1) := by constructive_ring
                                                                        _ = _ := by rw [i1_eq, Fraction.mul_one]
    have e2 : n2 * k2 = x2 * i2 := by show n2 * (x2 * i2 * i2) = _; calc _ = x2 * i2 * (n2 * i2) := by constructive_ring
                                                                        _ = _ := by rw [i2_eq, Fraction.mul_one]
    have gain : later * off ≤ later * later * bend := by
      have expand : n1 * (1 + k1 * later - k1 * later * (k1 * later)) * rh + n2 * (1 + -(k2 * later) - -(k2 * later) * -(k2 * later)) * rl = n1 * rh + n2 * rl + later * (rh * (n1 * k1) - rl * (n2 * k2)) - later * later * bend := by
        show _ = _ + _ - later * later * (rh * n1 * (k1 * k1) + rl * n2 * (k2 * k2)); constructive_ring
      rw [expand, e1, e2, off_def] at r1
      constructive_linarith
    have square : 0 < off * off * step := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_self_pos.2 off_nonzero) step_pos
    have less := OrderedFieldFacts.mul_lt_mul_of_pos_left b1 square
    have left : later * off = off * off * step * 1 := by rw [← later_def]; constructive_ring
    have right : later * later * bend = off * off * step * (bend * step) := by rw [← later_def]; constructive_ring
    rw [left, right] at gain
    exact absurd (OrderedFieldFacts.lt_of_lt_of_le less gain) (OrderedFieldFacts.lt_irrefl _)
  · have := OrderedFieldFacts.mul_lt_mul_of_pos_left (show 0 < 1 + j1 * later by constructive_linarith) t1
    rw [Fraction.mul_zero] at this
    calc (0 : Fraction) < _ := this
      _ = x1 + x1 * j1 * later := by constructive_ring
      _ = _ := by rw [j1_eq, Fraction.one_mul]
  · have := OrderedFieldFacts.mul_lt_mul_of_pos_left (show 0 < 1 + -(j2 * later) by constructive_linarith) t2
    rw [Fraction.mul_zero] at this
    calc (0 : Fraction) < _ := this
      _ = x2 + -(x2 * j2 * later) := by constructive_ring
      _ = _ := by rw [j2_eq, Fraction.one_mul]
  · show x1 * i1 * i1 * later * (n1 * n1) = _
    calc _ = x1 * later * (n1 * i1) * (n1 * i1) := by constructive_ring
      _ = _ := by rw [i1_eq]; constructive_ring
  · show -(x2 * i2 * i2 * later) * (n2 * n2) = _
    calc _ = -(x2 * later * (n2 * i2) * (n2 * i2)) := by constructive_ring
      _ = _ := by rw [i2_eq]; constructive_ring

/-! ## 2. Read for the clocks -/

/-- **How much falling speeds a thing up,** read as time: how much longer one of its ticks takes on the low level than on the high one. It is read off its two legs alone, with no clock at any height. For its tie to speed see `square_of_speed_of_leg`. -/
def dilationByFalling {c : Fraction} (road : RoadWithDescent c) : Fraction := (road.lowLeg.x / road.lowTicks) / (road.highLeg.x / road.highTicks)

/-- A tick takes some time. -/
theorem tick_takes_some_time {c : Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks) : 0 < leg.x / ticks := by
  rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos whole.2.1 (OrderedFieldFacts.inv_pos_of_pos (OrderedFieldFacts.natCast_pos.2 whole.1))

/-- **The high clock is ahead by just what falling adds.** The count of a tick at the high level is that at the low level times the dilation by falling. -/
theorem high_clock_equal_low_clock_times_dilation {c : Fraction} {count : Fraction → V → Fraction} {high low q : Fraction} {road : RoadWithDescent c} (light : q * (c * c) = 1)
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height))
    (most : CountsTheMost c count high low road) : count high tick = count low tick * dilationByFalling road := by
  have nonzero := OrderedFieldFacts.ne_of_gt (tick_takes_some_time road.highWhole)
  refine OrderedFieldFacts.mul_left_cancel_of_ne_zero nonzero ?_
  have balance := most_ticks_balance light same adds most
  have back := OrderedFieldFacts.div_mul_cancel (a := road.lowLeg.x / road.lowTicks) nonzero
  unfold dilationByFalling
  calc _ = count high tick * (road.highLeg.x / road.highTicks) := Fraction.mul_comm _ _
    _ = count low tick * (road.lowLeg.x / road.lowTicks) := balance
    _ = count low tick * (road.lowLeg.x / road.lowTicks / (road.highLeg.x / road.highTicks) * (road.highLeg.x / road.highTicks)) := by rw [back]
    _ = _ := by constructive_ring

/-- **A count that is the same at every height lets nothing speed up by falling.** Plain words: take today's count, and let things take the road of most ticks. Then a thing runs as fast at the bottom as at the top. So the assumption alone gives no gain and has no height in it. The gain comes from the fact that things fall. -/
theorem no_gain_no_fall {c : Fraction} {mark : V → Fraction} {high low q : Fraction} {road : RoadWithDescent c} (light : q * (c * c) = 1)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (goes_on : mark tick ≠ 0)
    (most : CountsTheMost c (fun _ => mark) high low road) : dilationByFalling road = 1 := by
  have := high_clock_equal_low_clock_times_dilation light (fun _ => same) (fun _ => adds) most
  exact OrderedFieldFacts.mul_left_cancel_of_ne_zero goes_on (this.symm.trans (Fraction.mul_one _).symm)

/-! ## 3. How things fall, and the new assumption -/

/-- **How much longer a tick takes, and the speed.** Plain words: a leg's speed squared, as a share of light's, times the square of
its dilation, is that square less one. So a dilation of 1 + s goes with a speed squared of 2·s·c², to first order, which for
s = g·drop/c² is the known 2·g·drop. Formally: q·(y/x)²·(x/n)² = (x/n)² − 1 for a leg (x, y) of n ticks. -/
theorem square_of_speed_of_leg {q c : Fraction} (light : q * (c * c) = 1) {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks) :
    q * (leg.y / leg.x * (leg.y / leg.x)) * (leg.x / ticks * (leg.x / ticks)) = leg.x / ticks * (leg.x / ticks) - 1 := by
  have size := whole.2.2
  rw [← size_is_walls q c light] at size
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.2 whole.1))
  have inverse_time := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt whole.2.1)
  simp only [OrderedFieldFacts.div_def]
  have size : leg.x * leg.x - q * (leg.y * leg.y) = (ticks : Fraction) * ticks := by rw [← size]; simp only [psize]; constructive_ring
  calc _ = q * (leg.y * leg.y) * ((leg.x * leg.x⁻¹) * (leg.x * leg.x⁻¹)) * ((ticks : Fraction)⁻¹ * (ticks : Fraction)⁻¹) := by constructive_ring
    _ = (leg.x * leg.x - (ticks : Fraction) * ticks) * ((ticks : Fraction)⁻¹ * (ticks : Fraction)⁻¹) := by rw [inverse_time, ← size]; constructive_ring
    _ = leg.x * leg.x * ((ticks : Fraction)⁻¹ * (ticks : Fraction)⁻¹) - (ticks * (ticks : Fraction)⁻¹) * (ticks * (ticks : Fraction)⁻¹) := by constructive_ring
    _ = _ := by rw [inverse]; constructive_ring

/-- **It falls as measured, to first order.** Plain words: a thing that came down is no slower than before, and its ticks are stretched by 1 + share, give or take twice the share squared. Here share is g·drop/c². For a thing let go from rest this is speed² = 2·g·drop, to first order (`square_of_speed_of_leg`). -/
def SpeedsUpByFalling {c : Fraction} (share : Fraction) (road : RoadWithDescent c) : Prop :=
  1 ≤ dilationByFalling road ∧ dilationByFalling road - 1 - share ≤ 2 * (share * share) ∧ -(2 * (share * share)) ≤ dilationByFalling road - 1 - share

/-- **Things fall at the rate g.** What is measured, put in: through every drop to level nought, and through every drop from level nought, some thing has been seen to run and to speed up as g says. `Taken` names the roads that things take. The pull is taken as even over all heights, as the test's clock target has it. -/
def ThingsFall (fallRate lightScale : Fraction) {c : Fraction} (Taken : Fraction → Fraction → RoadWithDescent c → Prop) : Prop :=
  ∀ drop, 0 < drop → (∃ road, Taken drop 0 road ∧ SpeedsUpByFalling (fallRate * drop * lightScale) road) ∧ (∃ road, Taken 0 (-drop) road ∧ SpeedsUpByFalling (fallRate * drop * lightScale) road)

/-- **The one new assumption, most ticks.** Of the roads open to it, a thing left to run takes the one on which it counts the most ticks. It names no height, no fall rate and no speed of light. The proposed crowd rule, under review, gives it for these roads (4.1.7.8.2). -/
def TakesTheRoadOfMostTicks {c : Fraction} (count : Fraction → V → Fraction) (Taken : Fraction → Fraction → RoadWithDescent c → Prop) : Prop :=
  ∀ high low road, Taken high low road → CountsTheMost c count high low road

/-- The reverse of a dilation, for the clocks below level nought. -/
theorem count_below_from_dilation {rate share : Fraction} (dilation_at_least_one : 1 ≤ rate) (most : rate - 1 - share ≤ 2 * (share * share)) (least : -(2 * (share * share)) ≤ rate - 1 - share) (positive : 0 < share)
    {slow : Fraction} (inverse : slow * rate = 1) (slow_above_nought : 0 < slow) :
    slow - 1 - -share ≤ 3 * (share * share) ∧ -(3 * (share * share)) ≤ slow - 1 - -share := by
  have slow_le : slow ≤ 1 := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left dilation_at_least_one (OrderedFieldFacts.le_of_lt slow_above_nought)
    rw [inverse, Fraction.mul_one] at this; exact this
  have square := OrderedFieldFacts.mul_self_nonneg share
  if near : share ≤ 1 then
    have rest : 0 ≤ 1 - share := OrderedFieldFacts.sub_nonneg_of_le near
    have rest_le : slow * (1 - share) ≤ 1 := by
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right slow_le rest
      constructive_linarith
    have part_nonneg := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt slow_above_nought) rest
    have line : slow - 1 - -share = slow * (share * share) - (slow * (1 - share)) * (rate - 1 - share) := by
      calc _ = slow - slow * rate + share * (slow * rate) := by rw [inverse]; constructive_ring
        _ = _ := by constructive_ring
    have top := OrderedFieldFacts.mul_le_mul_of_nonneg_right slow_le square
    have bottom := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt slow_above_nought) square
    have m1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left most part_nonneg
    have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left least part_nonneg
    have m3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right rest_le (show 0 ≤ 2 * (share * share) by constructive_linarith)
    rw [line]
    generalize slow * (1 - share) = part at *
    exact ⟨by constructive_linarith, by constructive_linarith⟩
  else
    have far : 1 < share := OrderedFieldFacts.lt_of_not_le near
    have big := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_of_lt far) (OrderedFieldFacts.le_of_lt positive)
    exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **The gain comes out.** Plain words: if a thing left to run takes the road of most ticks, and things fall at the rate g, then a clock at any height gains on the clock at level nought by g times the height over the square of light's speed, give or take three times the square of that. No measured number goes in, and the count's dependence on height is nowhere assumed. Formally: with q·c² = 1 and s = g·h·q, |count(h, tick) − 1 − s| ≤ 3·s² for every g above nought and every h. -/
theorem gain_of_clock_is_fall_rate_times_height {c : Fraction} {count : Fraction → V → Fraction} {fallRate q : Fraction} {Taken : Fraction → Fraction → RoadWithDescent c → Prop} (light : q * (c * c) = 1) (falls : 0 < fallRate)
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall fallRate q Taken) (most : TakesTheRoadOfMostTicks count Taken) (height : Fraction) :
    count height tick - 1 - fallRate * height * q ≤ 3 * (fallRate * height * q * (fallRate * height * q)) ∧
    -(3 * (fallRate * height * q * (fallRate * height * q))) ≤ count height tick - 1 - fallRate * height * q := by
  have scale := pos_of_mul_mul_self_eq_one light
  if up : 0 < height then
    have ⟨⟨road, taken, _, h1, h2⟩, _⟩ := fall height up
    have rate := high_clock_equal_low_clock_times_dilation light same adds (most _ _ _ taken)
    rw [one, Fraction.one_mul] at rate
    rw [rate]
    have := OrderedFieldFacts.mul_self_nonneg (fallRate * height * q)
    exact ⟨by constructive_linarith, by constructive_linarith⟩
  else if down : height < 0 then
    have drop : 0 < -height := by constructive_linarith
    have ⟨_, ⟨road, taken, h0, h1, h2⟩⟩ := fall (-height) drop
    have rate := high_clock_equal_low_clock_times_dilation light same adds (most _ _ _ taken)
    rw [one, show - -height = height by constructive_ring] at rate
    have pos : 0 < count height tick := by
      have dilation_pos : 0 < dilationByFalling road := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one h0
      have : count height tick = (dilationByFalling road)⁻¹ := OrderedFieldFacts.eq_of_mul_eq_one rate.symm (OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt dilation_pos))
      rw [this]; exact OrderedFieldFacts.inv_pos_of_pos dilation_pos
    have share_pos : 0 < fallRate * -height * q := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos falls drop) scale
    have ⟨a, b⟩ := count_below_from_dilation h0 h1 h2 share_pos rate.symm pos
    have flip : fallRate * -height * q = -(fallRate * height * q) := by constructive_ring
    rw [flip] at a b
    exact ⟨by constructive_linarith, by constructive_linarith⟩
  else
    have level : height = 0 := Fraction.le_antisymm (OrderedFieldFacts.not_lt.1 up) (OrderedFieldFacts.not_lt.1 down)
    rw [level, one]
    exact ⟨by constructive_linarith, by constructive_linarith⟩

/-! ## 4. The two targets -/

/-- **The clock target is met**, for every experiment whose light moves and whose things fall. -/
theorem clock_target_met (experiment : Experiment) (light_moves : 0 < experiment.speedOfLight) (falls : 0 < experiment.fallRate) {count : Fraction → V → Fraction}
    {Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall experiment.fallRate experiment.lightScale Taken) (most : TakesTheRoadOfMostTicks count Taken) :
    MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => count height tick) := by
  have gain := gain_of_clock_is_fall_rate_times_height experiment.light falls same adds one fall most
  have light := experiment.light
  generalize experiment.fallRate = fallRate at *
  generalize experiment.speedOfLight = c at *
  generalize experiment.lightScale = q at *
  have nonzero : fallRate ≠ 0 := OrderedFieldFacts.ne_of_gt falls
  have back (potential : Fraction) : fallRate * (potential / fallRate) = potential := (Fraction.mul_comm _ _).trans (OrderedFieldFacts.div_mul_cancel nonzero)
  refine ⟨light_moves, ⟨(0 : Fraction), Fraction.mul_zero fallRate⟩, fun small positive => ⟨(small / fallRate : Fraction), ?_, ?_, ?_⟩, (3000000 * q : Fraction), fun (high low far : Fraction) above below => ?_⟩
  · rw [back]; exact Or.inr positive
  · show -small ≤ fallRate * (small / fallRate)
    rw [back]; have positive : (0 : Fraction) < small := positive; constructive_linarith
  · show fallRate * (small / fallRate) ≤ small
    rw [back]; exact OrderedFieldFacts.le_refl
  · have above : fallRate * high - fallRate * low ≤ far := above
    have below : fallRate * low - fallRate * high ≤ far := below
    have ⟨h1, h2⟩ := gain high
    have ⟨l1, l2⟩ := gain low
    have square : 0 ≤ c * c := OrderedFieldFacts.mul_self_nonneg c
    have first (height : Fraction) : fallRate * height * q * (c * c) = fallRate * height := by rw [Fraction.mul_assoc, light, Fraction.mul_one]
    have second (height : Fraction) : fallRate * height * q * (fallRate * height * q) * (c * c) = q * (fallRate * height * (fallRate * height)) := by
      calc _ = q * (c * c) * (q * (fallRate * height * (fallRate * height))) := by constructive_ring
        _ = _ := by rw [light, Fraction.one_mul]
    have scaled {x y : Fraction} (le : x ≤ y) := OrderedFieldFacts.mul_le_mul_of_nonneg_right le square
    have h1 := scaled h1; have h2 := scaled h2; have l1 := scaled l1; have l2 := scaled l2
    have expand (rate height : Fraction) : (rate - 1 - fallRate * height * q) * (c * c) = rate * (c * c) - c * c - fallRate * height := by
      calc _ = rate * (c * c) - c * c - fallRate * height * q * (c * c) := by constructive_ring
        _ = _ := by rw [first]
    have expand_up (height : Fraction) : 3 * (fallRate * height * q * (fallRate * height * q)) * (c * c) = 3 * (q * (fallRate * height * (fallRate * height))) := by
      rw [← second]; constructive_ring
    have expand_down (height : Fraction) : -(3 * (fallRate * height * q * (fallRate * height * q))) * (c * c) = -(3 * (q * (fallRate * height * (fallRate * height)))) := by
      rw [← second]; constructive_ring
    rw [expand, expand_up] at h1 l1
    rw [expand, expand_down] at h2 l2
    show (1000000 : Fraction) * ((count high tick - count low tick) * (c * c) - (fallRate * high - fallRate * low)) ≤ 52 * far + 3000000 * q * (fallRate * high * (fallRate * high) + fallRate * low * (fallRate * low)) ∧
      (1000000 : Fraction) * ((fallRate * high - fallRate * low) - (count high tick - count low tick) * (c * c)) ≤ 52 * far + 3000000 * q * (fallRate * high * (fallRate * high) + fallRate * low * (fallRate * low))
    have far_nonneg : 0 ≤ far := by constructive_linarith
    exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- Rounding away from nought stays between whole numbers. -/
theorem rounding_stays_between_whole_numbers {x : Fraction} {low high : Nat} (least : (low : Fraction) ≤ x) (most : x ≤ (high : Fraction)) : (low : Int) ≤ wholeNumberAwayFromNought x ∧ wholeNumberAwayFromNought x ≤ (high : Int) := by
  have nonneg : 0 ≤ x := OrderedFieldFacts.le_trans OrderedFieldFacts.natCast_nonneg least
  unfold wholeNumberAwayFromNought
  rw [ite_eq_left nonneg]
  exact ⟨Int.ofNat_le.2 ((OrderedFieldFacts.natCast_le_natCast (α := Fraction)).1 (OrderedFieldFacts.le_trans least (OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove x))),
    Int.ofNat_le.2 (OrderedFieldFacts.WholeCeiling.wholeAbove_le x high most)⟩

/-- **The neutron target is met**, for the experiment's declared numbers. Only here do numbers come in. -/
theorem neutron_target_met {count : Fraction → V → Fraction} {Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall experiment.fallRate experiment.lightScale Taken) (most : TakesTheRoadOfMostTicks count Taken) :
    MeetsNeutronTarget (neutronNumber experiment count) := by
  have ⟨above, below⟩ := gain_of_clock_is_fall_rate_times_height experiment.light (by decide +kernel) same adds one fall most experiment.highRoad
  refine rounding_stays_between_whole_numbers (low := 22125) (high := 22398) ?_ ?_ <;>
    rw [gap_of_level_leg_equal_ticks_times_gain_of_clock experiment same adds, show experiment.lowRoad = 0 from rfl, one]
  all_goals
    have scale : (0 : Fraction) ≤ experiment.hundredthsOfRadianForOneTick * experiment.legTicks := by decide +kernel
    generalize share_def : experiment.fallRate * experiment.highRoad * experiment.lightScale = share at above below
    generalize count experiment.highRoad tick = rate at above below ⊢
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show share - 3 * (share * share) ≤ rate - 1 by constructive_linarith) scale
    refine OrderedFieldFacts.le_trans ?_ (OrderedFieldFacts.le_trans this (OrderedFieldFacts.le_of_eq (by constructive_ring)))
    rw [← share_def]; decide +kernel
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show rate - 1 ≤ share + 3 * (share * share) by constructive_linarith) scale
    refine OrderedFieldFacts.le_trans (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (by constructive_ring)) this) ?_
    rw [← share_def]; decide +kernel

/-- **Both targets, from one count and one new assumption.** It is `MeetsBothTargets` of the two-target test, unchanged, for every count that is a mark as page 4.1.7 asks and counts one at level nought, if things fall as measured and take the road of most ticks. -/
theorem both_targets_met_if_things_take_the_road_of_most_ticks {count : Fraction → V → Fraction} {Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall experiment.fallRate experiment.lightScale Taken) (most : TakesTheRoadOfMostTicks count Taken) : MeetsBothTargets experiment count :=
  ⟨same, adds, one, clock_target_met experiment (by decide +kernel) (by decide +kernel) same adds one fall most, neutron_target_met same adds one fall most⟩


/-- How much longer a tick takes a thing whose light readings are `turn` and 1/`turn`. -/
def dilationOfTurn (turn : Fraction) : Fraction := (turn * turn + 1) / (2 * turn)

/-- The same without dividing. -/
theorem dilationOfTurn_mul {turn : Fraction} (at_least_one : 1 ≤ turn) : 2 * turn * dilationOfTurn turn = turn * turn + 1 := by
  unfold dilationOfTurn; rw [Fraction.mul_comm]; exact OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt (by constructive_linarith))

/-- Goes up in small steps until the dilation reaches the share. A search, so that nothing has to be chosen. -/
def searchTurn (share grain : Fraction) : Nat → Fraction → Fraction
  | 0, turn => turn
  | more + 1, turn => if share ≤ dilationOfTurn turn - 1 then turn else searchTurn share grain more (turn + grain)

/-- One step of the search moves the dilation by at most half a step. -/
theorem dilation_grows_slowly {turn grain : Fraction} (at_least_one : 1 ≤ turn) (positive : 0 < grain) : dilationOfTurn (turn + grain) ≤ dilationOfTurn turn + grain / 2 := by
  have at_least_one' : 1 ≤ turn + grain := by constructive_linarith
  have a := dilationOfTurn_mul at_least_one
  have b := dilationOfTurn_mul at_least_one'
  have turn_pos : 0 < turn := by constructive_linarith
  have next_pos : 0 < turn + grain := by constructive_linarith
  have half : grain / 2 = grain * (1 / 2) := OrderedFieldFacts.div_eq_mul_one_div _ _
  have two : (2 : Fraction) * (1 / 2) = 1 := by decide +kernel
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := 2 * (turn * (turn + grain))) ?_ (by have := OrderedFieldFacts.mul_pos turn_pos next_pos; constructive_linarith)
  rw [half]
  have left : dilationOfTurn (turn + grain) * (2 * (turn * (turn + grain))) = turn * ((turn + grain) * (turn + grain) + 1) := by rw [← b]; constructive_ring
  have right : (dilationOfTurn turn + grain * (1 / 2)) * (2 * (turn * (turn + grain))) = (turn + grain) * (turn * turn + 1) + grain * (turn * (turn + grain)) := by
    rw [← a]
    calc _ = (turn + grain) * (2 * turn * dilationOfTurn turn) + (2 * (1 / 2)) * (grain * (turn * (turn + grain))) := by constructive_ring
      _ = _ := by rw [two, Fraction.one_mul]
  rw [left, right]
  constructive_linarith

/-- The search ends on a dilation between the share and one step more. -/
theorem search_finds_turn_for_share {share grain : Fraction} (positive : 0 < grain) : ∀ (more : Nat) {turn : Fraction}, 1 ≤ turn → dilationOfTurn turn - 1 ≤ share + grain → share ≤ dilationOfTurn (turn + more * grain) - 1 →
    1 ≤ searchTurn share grain more turn ∧ share ≤ dilationOfTurn (searchTurn share grain more turn) - 1 ∧ dilationOfTurn (searchTurn share grain more turn) - 1 ≤ share + grain
  | 0, turn, at_least_one, near, there => by
    rw [show turn + ((0 : Nat) : Fraction) * grain = turn from by rw [show ((0 : Nat) : Fraction) = 0 from rfl, Fraction.zero_mul, Fraction.add_zero]] at there
    exact ⟨at_least_one, there, near⟩
  | more + 1, turn, at_least_one, near, there => by
    unfold searchTurn
    if found : share ≤ dilationOfTurn turn - 1 then rw [ite_eq_left found]; exact ⟨at_least_one, found, near⟩
    else
      rw [ite_eq_right found]
      have before := Fraction.not_le.1 found
      have grows := dilation_grows_slowly at_least_one positive
      have half : grain / 2 ≤ grain := OrderedFieldFacts.div_le_of_le_mul (by decide +kernel) (by constructive_linarith)
      refine search_finds_turn_for_share positive more (by constructive_linarith) (by constructive_linarith) ?_
      rw [show turn + grain + (more : Fraction) * grain = turn + ((more + 1 : Nat) : Fraction) * grain by rw [Fraction.natCast_succ]; constructive_ring]
      exact there

/-- The turn found for a share, to within twice its square. -/
def turnForShare (share : Fraction) : Fraction := searchTurn share (2 * (share * share)) (Fraction.ceilNat ((2 * share + 1) / (2 * (share * share)))) 1

/-- It fits. -/
theorem turn_for_share_fits {share : Fraction} (positive : 0 < share) : 1 ≤ turnForShare share ∧ share ≤ dilationOfTurn (turnForShare share) - 1 ∧ dilationOfTurn (turnForShare share) - 1 ≤ share + 2 * (share * share) := by
  have grain_pos : 0 < 2 * (share * share) := by have := OrderedFieldFacts.mul_pos positive positive; constructive_linarith
  refine search_finds_turn_for_share grain_pos _ OrderedFieldFacts.le_refl ?_ ?_
  · rw [show dilationOfTurn 1 = 1 by decide +kernel]; constructive_linarith
  · have enough := OrderedFieldFacts.mul_le_of_le_div grain_pos (OrderedFieldFacts.le_refl (a := (2 * share + 1) / (2 * (share * share))))
    have up := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove ((2 * share + 1) / (2 * (share * share)))) (OrderedFieldFacts.le_of_lt grain_pos)
    have whole : (2 * share + 1) / (2 * (share * share)) * (2 * (share * share)) = 2 * share + 1 := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt grain_pos)
    rw [whole] at up
    have up : 2 * share + 1 ≤ (Fraction.ceilNat ((2 * share + 1) / (2 * (share * share))) : Fraction) * (2 * (share * share)) := up
    generalize (Fraction.ceilNat ((2 * share + 1) / (2 * (share * share))) : Fraction) * (2 * (share * share)) = far at up
    have at_least_one : 1 ≤ 1 + far := by constructive_linarith
    have formula := dilationOfTurn_mul at_least_one
    have pos : 0 < 1 + far := by constructive_linarith
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := 2 * (1 + far)) ?_ (by constructive_linarith)
    have product := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le up) (OrderedFieldFacts.le_of_lt pos)
    calc share * (2 * (1 + far)) ≤ (1 + far) * (1 + far) + 1 - 2 * (1 + far) := by constructive_linarith
      _ = 2 * (1 + far) * dilationOfTurn (1 + far) - 2 * (1 + far) := by rw [formula]
      _ = _ := by constructive_ring

/-- A wait of one tick is one whole tick. -/
theorem wholeTicks_tick {q c : Fraction} (light : q * (c * c) = 1) : WholeTicks c tick 1 := by
  refine ⟨Nat.one_pos, OrderedFieldFacts.zero_lt_one, ?_⟩
  rw [← size_is_walls q c light, tick, psize_eq_mul_self]; rfl

/-- A turn of size one is a leg of one tick. -/
theorem wholeTicks_turnOf {q c turn : Fraction} (light : q * (c * c) = 1) (at_least_one : 1 ≤ turn) : WholeTicks c (turnOf c turn) 1 := by
  have pos : 0 < turn := by constructive_linarith
  refine ⟨Nat.one_pos, ?_, ?_⟩
  · show 0 < (turn * turn + 1) / (2 * turn)
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_pos (by have := OrderedFieldFacts.mul_self_nonneg turn; constructive_linarith) (OrderedFieldFacts.inv_pos_of_pos (by constructive_linarith))
  · rw [← size_is_walls q c light, turnOf_size q c turn light (OrderedFieldFacts.ne_of_gt pos)]; rfl

/-- One tick at rest on the high level, then one tick along the low level. -/
def roadFromRest {q c turn : Fraction} (light : q * (c * c) = 1) (at_least_one : 1 ≤ turn) : RoadWithDescent c :=
  ⟨tick, 1, wholeTicks_tick light, turnOf c turn, 1, wholeTicks_turnOf light at_least_one⟩

/-- Its dilation by falling. -/
theorem dilationByFalling_roadFromRest {q c turn : Fraction} (light : q * (c * c) = 1) (at_least_one : 1 ≤ turn) : dilationByFalling (roadFromRest light at_least_one) = dilationOfTurn turn := by
  show dilationOfTurn turn / ((1 : Nat) : Fraction) / ((1 : Fraction) / ((1 : Nat) : Fraction)) = _
  have one : ((1 : Nat) : Fraction) = 1 := rfl
  have by_one (x : Fraction) : x / 1 = x := OrderedFieldFacts.div_eq_of_eq_mul (by decide +kernel) (Fraction.mul_one x).symm
  rw [one, by_one, by_one, by_one]

/-- It counts the most, if the high count is the low one times the dilation. -/
theorem road_from_rest_counts_the_most {q c turn rate : Fraction} (light : q * (c * c) = 1) (at_least_one : 1 ≤ turn) {count : Fraction → V → Fraction} {high low : Fraction}
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height))
    (low_rate : count low tick = rate) (rate_nonneg : 0 ≤ rate) (high_rate : count high tick = rate * dilationOfTurn turn) (dilation_at_least_one : 1 ≤ dilationOfTurn turn) :
    CountsTheMost c count high low (roadFromRest light at_least_one) := by
  intro times later above below positive ⟨high_time, room_above⟩ ⟨low_time, room_below⟩
  have t_pos : (0 : Fraction) < times := OrderedFieldFacts.natCast_pos.2 positive
  rw [count_of_wait (adds _), count_of_wait (adds _), clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive (roadFromRest light at_least_one).highWhole),
    clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive (roadFromRest light at_least_one).lowWhole), low_rate, high_rate]
  rw [product_of_readings_of_longer_leg, (roadFromRest light at_least_one).highWhole.2.2] at room_above
  rw [product_of_readings_of_longer_leg, (roadFromRest light at_least_one).lowWhole.2.2] at room_below
  have one : ((1 : Nat) : Fraction) = 1 := rfl
  have high_time : 0 < (times : Fraction) * 1 + later := high_time
  have low_time : 0 < (times : Fraction) * dilationOfTurn turn + -later := low_time
  have room_above : (above : Fraction) * above ≤ (times : Fraction) * times * (((1 : Nat) : Fraction) * ((1 : Nat) : Fraction)) + 2 * later * (times * 1) + later * later := room_above
  have room_below : (below : Fraction) * below ≤ (times : Fraction) * times * (((1 : Nat) : Fraction) * ((1 : Nat) : Fraction)) + 2 * -later * (times * dilationOfTurn turn) + -later * -later := room_below
  show _ ≤ ((times * 1 : Nat) : Fraction) * _ + ((times * 1 : Nat) : Fraction) * _
  rw [Nat.mul_one]
  rw [one] at room_above room_below
  have below_square := OrderedFieldFacts.mul_self_nonneg (below : Fraction)
  generalize dilationOfTurn turn = stretch at *
  generalize (times : Fraction) = t at *
  generalize (above : Fraction) = a at *
  generalize (below : Fraction) = b at *
  have wide : 0 ≤ stretch * stretch - 1 := by
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le dilation_at_least_one) (OrderedFieldFacts.sub_nonneg_of_le dilation_at_least_one)
    constructive_linarith
  have a_le : a ≤ t + later := Moves.Roots.le_of_sq_le (by constructive_linarith) (OrderedFieldFacts.le_trans room_above (OrderedFieldFacts.le_of_eq (by constructive_ring)))
  have b_room : 0 ≤ t - later * stretch := by
    refine OrderedFieldFacts.not_lt.1 fun short => ?_
    have later_pos : 0 < later := by
      refine OrderedFieldFacts.lt_of_not_le fun early => ?_
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right early (show 0 ≤ stretch by constructive_linarith)
      rw [Fraction.zero_mul] at this
      exact OrderedFieldFacts.lt_irrefl (0 : Fraction) (by constructive_linarith)
    have p1 := OrderedFieldFacts.mul_pos (show 0 < later * stretch - t by constructive_linarith) low_time
    have p2 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt later_pos) (OrderedFieldFacts.le_of_lt t_pos)) wide
    have p3 := OrderedFieldFacts.mul_nonneg (show 0 ≤ stretch by constructive_linarith) (OrderedFieldFacts.le_trans below_square room_below)
    exact OrderedFieldFacts.lt_irrefl (0 : Fraction) (by constructive_linarith)
  have b_le : b ≤ t - later * stretch := by
    refine Moves.Roots.le_of_sq_le b_room (OrderedFieldFacts.le_trans room_below ?_)
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg later) wide
    constructive_linarith
  have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right a_le (OrderedFieldFacts.mul_nonneg rate_nonneg (show 0 ≤ stretch by constructive_linarith))
  have h2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right b_le rate_nonneg
  constructive_linarith

/-- A count for each height that fits the falls. -/
def rateAtShare (share : Fraction) : Fraction :=
  if 0 < share then dilationOfTurn (turnForShare share) else if share < 0 then (dilationOfTurn (turnForShare (-share)))⁻¹ else 1

/-- The count built on it, a mark as page 4.1.7 asks. -/
def countThatFitsTheFalls (experiment : Experiment) (height : Fraction) : V → Fraction :=
  ruleOfOneMark experiment.lightScale 1 (· + ·) 0 (rateAtShare (experiment.fallRate * height * experiment.lightScale))

/-- The roads from rest through every drop, to level nought and from it. -/
def IsRoadFromRest (experiment : Experiment) (high low : Fraction) (road : RoadWithDescent experiment.speedOfLight) : Prop :=
  ∃ drop, 0 < drop ∧ ((high = drop ∧ low = 0) ∨ (high = 0 ∧ low = -drop)) ∧
    ∃ at_least_one : 1 ≤ turnForShare (experiment.fallRate * drop * experiment.lightScale), road = roadFromRest experiment.light at_least_one

/-- **The assumptions hold together.** Some count and some falls keep every hypothesis of `both_targets_met_if_things_take_the_road_of_most_ticks`. So that theorem isn't empty. This count is built to fit the falls and is no evidence for the assumption. -/
theorem assumptions_hold_together (experiment : Experiment) (falls : 0 < experiment.fallRate) :
    (∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (countThatFitsTheFalls experiment height)) ∧
    (∀ height, AddsAtRest (· + ·) 0 (countThatFitsTheFalls experiment height)) ∧ countThatFitsTheFalls experiment 0 tick = 1 ∧
    ThingsFall experiment.fallRate experiment.lightScale (IsRoadFromRest experiment) ∧ TakesTheRoadOfMostTicks (countThatFitsTheFalls experiment) (IsRoadFromRest experiment) := by
  have scale := pos_of_mul_mul_self_eq_one experiment.light
  have of_one (height : Fraction) : countThatFitsTheFalls experiment height tick = rateAtShare (experiment.fallRate * height * experiment.lightScale) :=
    (ruleOfOneMark_eq_marksInARow experiment.lightScale 1 (· + ·) 0 (rateAtShare (experiment.fallRate * height * experiment.lightScale)) 1).trans (OrderedFieldFacts.zero_add _)
  have at_rest (height : Fraction) (ticks : Nat) : countThatFitsTheFalls experiment height ⟨(ticks : Fraction), 0⟩ = marksInARow (· + ·) 0 (rateAtShare (experiment.fallRate * height * experiment.lightScale)) ticks := by
    unfold countThatFitsTheFalls; rw [ruleOfOneMark_eq_marksInARow, Nat.one_mul]
  have same (height : Fraction) : SameForEveryObserver experiment.lightScale experiment.speedOfLight (countThatFitsTheFalls experiment height) := sameForEveryObserver_ruleOfOneMark _ _ 1 _ _ _
  have adds (height : Fraction) : AddsAtRest (· + ·) 0 (countThatFitsTheFalls experiment height) := ⟨at_rest height 0, fun ticks => by rw [at_rest, at_rest, of_one]; rfl⟩
  have one : countThatFitsTheFalls experiment 0 tick = 1 := by
    rw [of_one, Fraction.mul_zero, Fraction.zero_mul]; unfold rateAtShare; rw [ite_eq_right (OrderedFieldFacts.lt_irrefl _), ite_eq_right (OrderedFieldFacts.lt_irrefl _)]
  have share_pos {drop : Fraction} (positive : 0 < drop) : 0 < experiment.fallRate * drop * experiment.lightScale := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos falls positive) scale
  refine ⟨same, adds, one, fun drop positive => ?_, fun high low road ⟨drop, positive, places, at_least_one, is_road⟩ => ?_⟩
  · have ⟨at_least_one, least, most⟩ := turn_for_share_fits (share_pos positive)
    have square := OrderedFieldFacts.mul_self_nonneg (experiment.fallRate * drop * experiment.lightScale)
    have right : SpeedsUpByFalling (experiment.fallRate * drop * experiment.lightScale) (roadFromRest experiment.light at_least_one) := by
      have := share_pos positive
      unfold SpeedsUpByFalling; rw [dilationByFalling_roadFromRest]
      exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
    exact ⟨⟨_, ⟨drop, positive, Or.inl ⟨rfl, rfl⟩, at_least_one, rfl⟩, right⟩, ⟨_, ⟨drop, positive, Or.inr ⟨rfl, rfl⟩, at_least_one, rfl⟩, right⟩⟩
  · have fits := turn_for_share_fits (share_pos positive)
    have share := share_pos positive
    have dilation_at_least_one : 1 ≤ dilationOfTurn (turnForShare (experiment.fallRate * drop * experiment.lightScale)) := by have := fits.2.1; constructive_linarith
    have dilation_pos := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one dilation_at_least_one
    subst is_road
    cases places with
    | inl down =>
      rw [down.1, down.2]
      refine road_from_rest_counts_the_most (rate := 1) experiment.light at_least_one same adds one (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) ?_ dilation_at_least_one
      rw [of_one, Fraction.one_mul]; unfold rateAtShare; rw [ite_eq_left share]
    | inr down =>
      rw [down.1, down.2]
      have flip : experiment.fallRate * -drop * experiment.lightScale = -(experiment.fallRate * drop * experiment.lightScale) := by constructive_ring
      have flip_back : -(experiment.fallRate * -drop * experiment.lightScale) = experiment.fallRate * drop * experiment.lightScale := by constructive_ring
      refine road_from_rest_counts_the_most (rate := (dilationOfTurn (turnForShare (experiment.fallRate * drop * experiment.lightScale)))⁻¹) experiment.light at_least_one same adds ?_ (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos dilation_pos)) ?_ dilation_at_least_one
      · rw [of_one]; unfold rateAtShare
        rw [ite_eq_right (fun up => OrderedFieldFacts.lt_irrefl (0 : Fraction) (by rw [flip] at up; constructive_linarith)), ite_eq_left (by rw [flip]; constructive_linarith), flip_back]
      · rw [one, OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt dilation_pos)]

end HeightInTheCount
