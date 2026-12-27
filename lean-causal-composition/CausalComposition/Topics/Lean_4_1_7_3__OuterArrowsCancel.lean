/-
  4.1.7.3 The outer arrows cancel, for paths with one turn
  =========================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_3__outer-arrows-cancel/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  The picture. A clock stays at home for a whole number of ticks. Another goes out, turns once and comes home, in two legs of whole ticks. Mark each place where it may turn, and the marks fill a diamond around the line of the one at home. Lay the arrows of all those paths end to end, those that lose the fewest ticks first, and they curl inwards.

  1. `turn_place_is_fixed_by_ticks`: the ticks of the two legs fix when the turn is, and how far to the side. The distance is a square root, which may not be a fraction, so its square is used.
  2. `one_more_way_to_turn_for_each_tick_more`: so the paths can be counted. To each side there is one way to have two ticks, two to have three, and so on, up to one tick fewer than the clock at home. Both results below rest on it.
  3. For relativity, `clock_comes_home_short_by_any_number_of_ticks`. For quantum theory, `arrows_of_paths_with_one_turn_cancel`: all those arrows together, taken twice by the difference that one tick makes, are the straight path's own arrow, turned and stretched, and one arrow more. `total_of_arrows_at_most_twice_ticks` bounds it.
  4. A tick must turn the arrow: `without_turning_all_arrows_add`. And one turn is needed: `with_many_turns_more_paths_bend_than_go_straight` and `sum_of_arrows_with_many_turns_does_not_cancel`.

  Known mathematics and physics: Heron's formula with one sign changed, the sum of k·wᵏ, and the stationary phase of paths near the classical one. That arrows of different paths add, and that each path counts once, are put in by hand.
-/
import CausalComposition.Topics.Lean_4_1_7_2__StraightPathHasMostTicks

namespace OuterArrowsCancel

open NumberJobs SpeedRuler CausalOrder Moves CircleOp CircleOp.E TicksAlongAPath BentPaths StraightPathHasMostTicks

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## Where the turn is -/

/-- **How far to the side the turn is, squared**, for a clock at home that counts `home` ticks and two legs of `first` and `second` ticks. Distances are in units that light goes in a tick. More than nought if there is such a turn off the line. *Known:* Heron's formula, with one sign changed. -/
def squareToTheSide (home first second : Nat) : Fraction :=
  ((home : Fraction) * home - (first + second) * (first + second)) * ((home : Fraction) * home - (first - second) * (first - second)) / (4 * ((home : Fraction) * home))

/-- **The ticks of the two legs fix the place of the turn.** Plain words: go out for some whole number of ticks, turn, and come home for some whole number of ticks, while the clock at home counts its own. Then the time of the turn is fixed, and so is its distance to the side. Only the side is free. So a path with one turn is known by two whole numbers and a side.

*Shape:* a triangle is known by its three sides. Here one side is the wait at home and two are the legs. -/
theorem turn_place_is_fixed_by_ticks {q c : Fraction} (light : q * (c * c) = 1) {home : Nat} {out back : Leg} (home_pos : 0 < home) (whole : WholeLegs c [out, back]) (meet : endOfPath ⟨0, 0⟩ [out, back] = ⟨home, 0⟩) :
    2 * home * out.step.x = home * home + out.ticks * out.ticks - back.ticks * back.ticks ∧ q * (out.step.y * out.step.y) = squareToTheSide home out.ticks back.ticks := by
  have size (step : V) : plus c step * minus c step = step.x * step.x - q * (step.y * step.y) := by
    have inverse : q = 1 / (c * c) := by constructive_arith
    have nonzero : c ≠ 0 := by intro nought; subst nought; constructive_arith
    simp only [plus, minus]; subst inverse; constructive_arith
  have first := (whole out (List.mem_cons_self ..)).2.2
  have second := (whole back (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2
  have time := congrArg Pl.x meet; have place := congrArg Pl.y meet
  simp only [endOfPath, move] at time place
  have back_x : back.step.x = home - out.step.x := by constructive_linarith
  have back_y : back.step.y = -out.step.y := by constructive_linarith
  rw [size] at first second
  rw [back_x, back_y] at second
  have counted : (0 : Fraction) < home := OrderedFieldFacts.natCast_pos.2 home_pos
  have at_time : 2 * home * out.step.x = home * home + out.ticks * out.ticks - back.ticks * back.ticks := by constructive_linarith
  have nonzero : (home : Fraction) ≠ 0 := OrderedFieldFacts.ne_of_gt counted
  refine ⟨at_time, ?_⟩
  have beside : q * (out.step.y * out.step.y) = out.step.x * out.step.x - out.ticks * out.ticks := by constructive_linarith
  have turn_x : out.step.x = (home * home + out.ticks * out.ticks - back.ticks * back.ticks) / (2 * home) := by rw [← at_time]; constructive_arith
  rw [beside, turn_x]; unfold squareToTheSide; constructive_arith

/-- There is a turn off the line just when the two legs have fewer ticks together than the clock at home. -/
theorem squareToTheSide_pos_iff {home first second : Nat} (home_pos : 0 < home) (first_le : first ≤ home) (second_le : second ≤ home) (first_pos : 0 < first) (second_pos : 0 < second) :
    0 < squareToTheSide home first second ↔ first + second < home := by
  have counted : (0 : Fraction) < home := OrderedFieldFacts.natCast_pos.2 home_pos
  have one := OrderedFieldFacts.natCast_pos (α := Fraction).2 first_pos
  have two := OrderedFieldFacts.natCast_pos (α := Fraction).2 second_pos
  have one_le := OrderedFieldFacts.natCast_le_natCast (α := Fraction).2 first_le
  have two_le := OrderedFieldFacts.natCast_le_natCast (α := Fraction).2 second_le
  have under : 0 < (4 * ((home : Fraction) * home))⁻¹ := OrderedFieldFacts.inv_pos_of_pos (OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.mul_pos counted counted))
  have apart : 0 < (home : Fraction) * home - (first - second) * (first - second) := by
    have := OrderedFieldFacts.mul_pos (show (0 : Fraction) < home - (first - second) by constructive_linarith) (show (0 : Fraction) < home + (first - second) by constructive_linarith)
    constructive_linarith
  have together : (home : Fraction) * home - (first + second) * (first + second) = (home - (first + second)) * (home + (first + second)) := by constructive_ring
  have sum_pos : (0 : Fraction) < home + (first + second) := by constructive_linarith
  rw [← OrderedFieldFacts.natCast_lt_natCast (α := Fraction), OrderedFieldFacts.natCast_add]
  show 0 < _ * _ * (4 * ((home : Fraction) * home))⁻¹ ↔ _
  rw [together]
  constructor
  · intro more
    refine OrderedFieldFacts.lt_of_not_le fun over => absurd more (OrderedFieldFacts.not_lt.2 ?_)
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (show (0 : Fraction) ≤ first + second - home by constructive_linarith) (OrderedFieldFacts.le_of_lt sum_pos)) (OrderedFieldFacts.le_of_lt apart)) (OrderedFieldFacts.le_of_lt under)
    constructive_linarith
  · intro fewer
    exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (by constructive_linarith) sum_pos) apart) under

/-! ## Counting the ways -/

variable {α : Type} [Lean.Grind.CommRing α]

/-- A sum over the places i, j with i + j below a bound, of something that goes only by i + j: there are k + 1 places with i + j = k. -/
theorem rsum_rsum_ite_eq_rsum_mul (g : Nat → α) (size : Nat) : ∀ rows : Nat, rows ≤ size →
    rsum (fun i => rsum (fun j => if i + j < rows then g (i + j) else 0) size) size = rsum (fun k => ((k + 1 : Nat) : α) * g k) rows := by
  intro rows
  induction rows with
  | zero =>
    intro _
    rw [rsum_congr size fun i _ => (rsum_congr size fun j _ => ite_eq_right (Nat.not_lt_zero _)).trans (rsum_zero size), rsum_zero]; rfl
  | succ rows known =>
    intro fits
    have row (i : Nat) : rsum (fun j => if i + j < rows + 1 then g (i + j) else 0) size = rsum (fun j => if i + j < rows then g (i + j) else 0) size + if i < rows + 1 then g rows else 0 := by
      have edge : rsum (fun j => if i + j = rows then g rows else 0) size = if i < rows + 1 then g rows else 0 := by
        by_cases inside : i < rows + 1
        · rw [ite_eq_left inside, rsum_congr size (g := fun j => if rows - i = j then g rows else 0) fun j _ => by
            by_cases at_edge : i + j = rows
            · rw [ite_eq_left at_edge, ite_eq_left (by constructive_linarith_cases)]
            · rw [ite_eq_right at_edge, ite_eq_right (by constructive_linarith_cases)], rsum_single, ite_eq_left (by constructive_linarith_cases)]
        · rw [ite_eq_right inside, rsum_congr size (g := fun _ => 0) fun j _ => ite_eq_right (by constructive_linarith_cases), rsum_zero]
      rw [← edge, ← rsum_add]
      refine rsum_congr size fun j _ => ?_
      by_cases before : i + j < rows
      · rw [ite_eq_left before, ite_eq_left (by constructive_linarith_cases), ite_eq_right (by constructive_linarith_cases)]; constructive_ring
      · by_cases at_edge : i + j = rows
        · rw [ite_eq_right before, ite_eq_left (by constructive_linarith_cases), ite_eq_left at_edge, at_edge]; constructive_ring
        · rw [ite_eq_right before, ite_eq_right (by constructive_linarith_cases), ite_eq_right at_edge]; constructive_ring
    rw [rsum_congr size fun i _ => row i, rsum_add, known (by constructive_linarith_cases), rsum_stable _ (rows + 1) (fun i past => ite_eq_right (by constructive_linarith_cases)) size fits,
      rsum_congr (rows + 1) fun i below => ite_eq_left below, rsum_of_constant]; rfl

/-- **One power, two of the next, three of the next, and so on, leave only the two ends.** Plain words: take off what each step shares with the next, twice over, and the whole middle is gone. What is left is the first power and the edge.

*Shape:* counts that rise evenly have no bend but at their two ends, and a turning sum sees only where the counts bend. *Known:* the sum of k·wᵏ, by summing by parts twice. -/
theorem powers_with_rising_counts_leave_two_ends (w : α) (rows : Nat) :
    (1 - w) * (1 - w) * rsum (fun k => ((k + 1 : Nat) : α) * w ^ (k + 2)) rows = w * w - ((rows + 1 : Nat) - rows * w) * w ^ (rows + 2) := by
  induction rows with
  | zero => show _ * 0 = _ - (((1 : Nat) : α) - ((0 : Nat) : α) * w) * w ^ 2; rw [Lean.Grind.Semiring.natCast_one, Lean.Grind.Semiring.natCast_zero, Lean.Grind.Semiring.pow_two]; constructive_ring
  | succ rows known =>
    show _ * (rsum _ rows + ((rows + 1 : Nat) : α) * w ^ (rows + 2)) = _
    rw [Lean.Grind.Semiring.left_distrib, known, Lean.Grind.Semiring.pow_succ w (rows + 2), Lean.Grind.Semiring.natCast_succ (rows + 1), Lean.Grind.Semiring.natCast_succ rows]; constructive_ring

/-- **Over every way out and back with one turn, to one side.** Add up what `f` gives for the ticks of each: over all whole ticks out and back, up to those of the clock at home, wherever there is a turn off the line. The other side has as many. -/
def overTurns (home : Nat) (f : Nat → α) : α :=
  rsum (fun out => rsum (fun back => if 0 < squareToTheSide home (out + 1) (back + 1) then f (out + 1 + (back + 1)) else 0) home) home

/-- **How many ways there are for each number of ticks.** Plain words: with one turn, to one side, there is one way to have two ticks, there are two ways to have three, three to have four, and so on up to one tick fewer than the clock at home. So the more ticks a path loses, the fewer ways there are to lose them.

*Shape:* the places to turn fill a triangle, and each row of it is one shorter than the row before. -/
theorem one_more_way_to_turn_for_each_tick_more (home : Nat) (f : Nat → α) : overTurns home f = rsum (fun k => ((k + 1 : Nat) : α) * f (k + 2)) (home - 2) := by
  rw [← rsum_rsum_ite_eq_rsum_mul (fun k => f (k + 2)) home (home - 2) (Nat.sub_le ..)]
  refine rsum_congr home fun out out_in => rsum_congr home fun back back_in => ?_
  have bends := squareToTheSide_pos_iff (home := home) (first := out + 1) (second := back + 1) (Nat.lt_of_le_of_lt (Nat.zero_le _) out_in) out_in back_in (Nat.succ_pos _) (Nat.succ_pos _)
  show _ = if out + back < home - 2 then f (out + back + 2) else 0
  by_cases inside : out + back < home - 2
  · rw [ite_eq_left inside, ite_eq_left (bends.2 (by constructive_linarith_cases)), show out + 1 + (back + 1) = out + back + 2 by constructive_linarith_cases]
  · rw [ite_eq_right inside, ite_eq_right fun more => inside (by have := bends.1 more; constructive_linarith_cases)]

/-! ## One result for each side -/

/-- **A clock can come home short by any whole number of ticks, in as many ways as are left.** For relativity. Plain words: a clock goes out, turns once and comes home. What it shows goes by the ticks of its two legs alone. It can be short of the clock at home by one tick, by two, and so on until it has only two ticks left. To each side the ways to be short by a number are the ticks at home, less that number, less one. So the smaller the loss, the more ways there are to have it. The ways are counted by the ticks of the two legs. Where the turn isn't at a fraction, no two legs in fractions have just those ticks. -/
theorem clock_comes_home_short_by_any_number_of_ticks {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) (start : Event) (home : Nat) :
    (∀ out back : Leg, WholeLegs c [out, back] → countAlong mark turn start [out, back] = ((out.ticks + back.ticks : Nat) : Fraction) * mark tick) ∧
    ∀ lost, 0 < lost → lost + 2 ≤ home → overTurns home (fun ticks => if ticks + lost = home then (1 : Fraction) else 0) = (home - lost - 1 : Nat) := by
  refine ⟨fun out back whole => ?_, fun lost some_lost enough => ?_⟩
  · rw [clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start whole]; rfl
  · rw [one_more_way_to_turn_for_each_tick_more, rsum_congr (home - 2) (g := fun k => if home - lost - 2 = k then ((home - lost - 1 : Nat) : Fraction) else 0) fun k below => ?_, rsum_single, ite_eq_left (by constructive_linarith_cases)]
    by_cases hit : home - lost - 2 = k
    · rw [ite_eq_left (by constructive_linarith_cases), ite_eq_left hit, show k + 1 = home - lost - 1 by constructive_linarith_cases]; exact Fraction.mul_one _
    · rw [ite_eq_right (by constructive_linarith_cases), ite_eq_right hit]; exact Fraction.mul_zero _

/-- **The arrows of the paths with one turn cancel, but for the two ends.** For quantum theory. Plain words: let an arrow go only by its clock's count. Add the arrows of all the paths out and back with one turn, one for each, which is quantum theory's own rule and is put in here. Each path's arrow is that of a wait of as many ticks. Then the total, taken twice by the difference that one tick makes, is the straight path's own arrow, stretched and turned, and one arrow more, that of a wait of two ticks. However many ticks the straight path has, that one arrow is all that the other end leaves.

*Shape:* laid end to end, those that lose the fewest ticks first, the arrows go round and round in rings that shrink to a point. *Formally:* (1 − w)²·S + ((N − 1) − (N − 2)·w)·wᴺ = w², for one tick's arrow w and the straight path's ticks N. It says nothing when w = 1. -/
theorem arrows_of_paths_with_one_turn_cancel {arrow : List Leg → UnitCircle Fraction} {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} (by_count : GoesOnlyByCount c (countAlong mark turn start) arrow) (waits : AddsWhileWaiting (· * ·) 1 arrow) (more : Nat) :
    (∀ out back : Leg, WholeLegs c [out, back] → (arrow [out, back]).1 = (arrow (waitFor (out.ticks + back.ticks))).1) ∧
    (1 - (arrow (waitFor 1)).1) * (1 - (arrow (waitFor 1)).1) * overTurns (more + 2) (fun ticks => (arrow (waitFor ticks)).1) + (((more + 1 : Nat) : ComplexNumber Fraction) - (more : ComplexNumber Fraction) * (arrow (waitFor 1)).1) * (arrow (waitFor (more + 2))).1 = (arrow (waitFor 2)).1 := by
  have turned {path : List Leg} (whole : WholeLegs c path) : (arrow path).1 = (arrow (waitFor 1)).1 ^ ticksOfLegs path := by
    rw [mark_that_goes_by_the_count_is_one_mark_for_each_tick light same adds never_less undone by_count waits whole, marksInARow_mul_eq_pow]
  have waited (ticks : Nat) : (arrow (waitFor ticks)).1 = (arrow (waitFor 1)).1 ^ ticks := (turned (wholeLegs_waitFor c ticks)).trans (by rw [ticksOfLegs_waitFor])
  refine ⟨fun out back whole => (turned whole).trans (waited _).symm, ?_⟩
  have powers : (fun ticks => (arrow (waitFor ticks)).1) = fun ticks => (arrow (waitFor 1)).1 ^ ticks := funext waited
  rw [powers, one_more_way_to_turn_for_each_tick_more, waited (more + 2), waited 2]
  show _ * rsum _ more + _ = _
  rw [powers_with_rising_counts_leave_two_ends]; constructive_ring

/-- **So the total is short, though the arrows are many.** Plain words: with N ticks at home there are about N times N over two arrows. Their total, taken twice by the difference that one tick makes, is at most 2·(N − 1) arrows long. If they all agreed it would grow as the square of N. -/
theorem total_of_arrows_at_most_twice_ticks {one_tick : UnitCircle Fraction} (more : Nat) :
    ComplexNumber.squaredNorm ((1 - one_tick.1) * (1 - one_tick.1) * overTurns (more + 2) (fun ticks => one_tick.1 ^ ticks)) ≤ (2 * ((more + 1 : Nat) : Fraction)) * (2 * ((more + 1 : Nat) : Fraction)) := by
  have stretched (times n : Nat) : ComplexNumber.squaredNorm ((times : ComplexNumber Fraction) * one_tick.1 ^ n) = (times : Fraction) * times := by
    show ComplexNumber.squaredNorm (ComplexNumber.mul _ _) = _
    rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, WhatSetsAClocksRate.squaredNorm_pow_of_one one_tick.2, Fraction.mul_one]
    have real : (times : ComplexNumber Fraction) = ⟨times, 0⟩ := by
      induction times with
      | zero => rfl
      | succ times known => rw [Lean.Grind.Semiring.natCast_succ, known, TimePathsFollowClocks.mk_natCast_succ]
    rw [real]; show (times : Fraction) * times + 0 * 0 = _; constructive_ring
  have nonneg (times : Nat) : (0 : Fraction) ≤ times := OrderedFieldFacts.natCast_nonneg
  rw [one_more_way_to_turn_for_each_tick_more]
  show ComplexNumber.squaredNorm (_ * rsum (fun k => ((k + 1 : Nat) : ComplexNumber Fraction) * one_tick.1 ^ (k + 2)) more) ≤ _
  rw [powers_with_rising_counts_leave_two_ends, show ∀ x y m w p : ComplexNumber Fraction, x - (y - m * w) * p = x + (m * (p * w) + -1 * (y * p)) from fun x y m w p => by constructive_ring, ← Lean.Grind.Semiring.pow_succ, ← Lean.Grind.Semiring.pow_two]
  have inner := TimePathsFollowClocks.squaredNorm_add_le (nonneg more) (nonneg (more + 1)) (OrderedFieldFacts.le_of_eq (stretched more (more + 2 + 1)))
    (y := -1 * (((more + 1 : Nat) : ComplexNumber Fraction) * one_tick.1 ^ (more + 2))) (OrderedFieldFacts.le_of_eq (by
      show ComplexNumber.squaredNorm (ComplexNumber.mul _ _) = _
      rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, stretched, show ComplexNumber.squaredNorm (-1 : ComplexNumber Fraction) = 1 by decide +kernel, Fraction.one_mul]))
  have whole := TimePathsFollowClocks.squaredNorm_add_le (x := one_tick.1 ^ 2) (a := 1) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (OrderedFieldFacts.add_nonneg (nonneg more) (nonneg (more + 1))) (OrderedFieldFacts.le_of_eq (((WhatSetsAClocksRate.squaredNorm_pow_of_one one_tick.2 2)).trans (Fraction.one_mul 1).symm)) inner
  refine OrderedFieldFacts.le_trans whole (OrderedFieldFacts.le_of_eq ?_)
  rw [Fraction.natCast_succ]; constructive_ring

/-! ## What it needs -/

/-- **If a tick doesn't turn the arrow, nothing cancels.** Plain words: when one tick turns the arrow by nothing, or by whole turns, all the arrows agree, and the total is their number. -/
theorem without_turning_all_arrows_add (more : Nat) : 2 * overTurns (more + 2) (fun _ => (1 : Fraction)) = (more : Fraction) * (more + 1) := by
  rw [one_more_way_to_turn_for_each_tick_more]
  show 2 * rsum _ more = _
  induction more with
  | zero => rfl
  | succ more known =>
    show 2 * (rsum _ more + ((more + 1 : Nat) : Fraction) * 1) = _
    rw [Lean.Grind.Semiring.left_distrib, known, Fraction.natCast_succ]; constructive_ring

/-- **Three ways to go for one tick**: stay, or go to either side at three fifths of the speed of light. -/
def threeWays : List Leg := [⟨⟨1, 0⟩, 1⟩, ⟨⟨5 / 4, 3 / 4⟩, 1⟩, ⟨⟨5 / 4, -3 / 4⟩, 1⟩]

/-- Every path of so many legs, each one of the three ways. -/
def pathsOfThreeWays : Nat → List (List Leg)
  | 0 => [[]]
  | legs + 1 => (pathsOfThreeWays legs).flatMap fun path => threeWays.map (· :: path)

/-- Those of them that come home when the clock at home has counted `home` ticks. -/
def pathsHome (home : Nat) : List (List Leg) :=
  ((List.range (home + 1)).flatMap pathsOfThreeWays).filter fun path => decide ((endOfPath ⟨0, 0⟩ path).x = home ∧ (endOfPath ⟨0, 0⟩ path).y = 0)

/-- **With many turns the bent paths outnumber the straight one.** Plain words: let a clock turn as often as it likes, and give it three ways to go. While the clock at home counts five ticks, six paths come home one tick short, and only one with all five. So here the count grows with the loss, where with one turn it falls. -/
theorem with_many_turns_more_paths_bend_than_go_straight : (pathsHome 5).map ticksOfLegs = [4, 4, 4, 4, 4, 4, 5] ∧ ∀ path ∈ pathsHome 5, WholeLegs 1 path := by
  refine ⟨by decide +kernel, ?_⟩
  unfold WholeLegs; decide +kernel

/-- **And then their arrows don't cancel**, whatever one tick turns the arrow by. Plain words: add the arrows of those seven paths, one for each. The total is at least five arrows long, where the straight path alone has one. So "one turn" can't be left out, unless a turn is given some weight of its own. -/
theorem sum_of_arrows_with_many_turns_does_not_cancel (one_tick : UnitCircle Fraction) :
    5 * 5 ≤ ComplexNumber.squaredNorm (((pathsHome 5).map fun path => one_tick.1 ^ ticksOfLegs path).sum) := by
  have total : ((pathsHome 5).map fun path => one_tick.1 ^ ticksOfLegs path).sum = ComplexNumber.mul (one_tick.1 ^ 4) (6 + one_tick.1) := by
    show (List.map ((fun ticks => one_tick.1 ^ ticks) ∘ ticksOfLegs) (pathsHome 5)).sum = one_tick.1 ^ 4 * (6 + one_tick.1)
    rw [← List.map_map, with_many_turns_more_paths_bend_than_go_straight.1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Lean.Grind.Semiring.pow_succ _ 4]; constructive_ring
  rw [total, ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, WhatSetsAClocksRate.squaredNorm_pow_of_one one_tick.2, Fraction.one_mul]
  obtain ⟨⟨along, across⟩, unit⟩ := one_tick
  replace unit : along * along + across * across = 1 := unit
  show (5 * 5 : Fraction) ≤ (6 + along) * (6 + along) + (0 + across) * (0 + across)
  have below := OrderedFieldFacts.mul_self_nonneg (1 + along)
  have side := OrderedFieldFacts.mul_self_nonneg across
  constructive_linarith

end OuterArrowsCancel
