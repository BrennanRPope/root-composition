/-
  4.1.7.8.2 Most ticks, from arrows
  =================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_8__two-target-test/4_1_7_8_2__most-ticks-from-arrows/README.md,
  checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A thing at rest on a ledge is a crowd of small arrows, one at every place, all turning together like the hands of clocks set
  alike. A post at the edge sees them turn. They come down a ramp, by many roads, and add up at a second post at its foot. The
  ramp is the same at every moment, so both posts see the same number of turns in the same time. But a clock on the ground
  counts fewer ticks, so a crowd that rests there is too slow for the post. Only one that runs brings it enough turns.

  The crowd rule, proposed and **under review** (docs/AXIOMS.md), has two halves, both hypotheses. Arrow: a thing has an arrow at
  each place and moment, read against the zero there. Alike: take a thing left alone on a level, and two places at one moment for
  whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there. Here Alike is
  said without links, as all arrows alike for whoever goes along, `AllAlikeForWhoRunsAlong`: the same rule, read from zeros that
  fit (page 4.1.7.11). That the arrow turns with the ticks, Tick, is another hypothesis, `TurnsWithTheTicks`, under review too,
  which the test already allows.

  What rests on what:
    ground floor    Arrow, one at each place and moment: the crowd itself, `crowd : V → K`
    on it           Alike, `AllAlikeForWhoRunsAlong` (no count, no turn)
                    Tick, `TurnsAnArrow` and `TurnsWithTheTicks` (doesn't ask that arrows be alike)
                    These two stand side by side. Neither takes the other as a hypothesis.
    on both         `arrows_run_only_balanced_roads`, which also has the arrows add down the ramp

  1. `crowd_turns_at_a_post`: how fast such a crowd turns at a post.
     `alike_for_who_runs_of_alike_at_rest`: for a thing at rest the rule says that all arrows are alike, seen by who moves.
  2. `turning_is_kept_down_the_ramp`: adding over the roads down the ramp keeps the turning, whatever the roads.
     `arrows_run_only_balanced_roads`: so the count at each level, times how long a tick takes there, is the same.
  3. `counts_the_most_if_and_only_if_balanced`: that balance and most ticks, the assumption of 4.1.7.8.1, are one and the same
     for these roads. `runs_faster_where_clocks_run_slower`: and it is why a thing speeds up on its way down.
  4. `both_targets_met_on_balance_alone`, `both_targets_met_if_things_run_as_crowds_of_arrows`: the two targets. That a
     neutron's arrow counts ticks as a clock does is put in by hand and disputed (4.1.7.8).
  5. Not hollow: `arrows_run_every_balanced_road`, `assumptions_hold_together`.

  The counts at the two levels are any two numbers in parts 1 to 3. Nothing there says that high clocks run faster, and nothing
  there says that things fall. Known physics: a wave keeps its frequency where nothing changes in time (de Broglie 1924).
-/
import CausalComposition.Topics.Lean_4_1_7_8_1__HeightInTheCount
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative

namespace MostTicksFromArrows

open NumberJobs SpeedRuler CausalOrder Moves TicksAlongAPath TwoTargetTest HeightInTheCount Moves.InvariantDerivative

/-! ## 1. A thing that runs steadily, as a crowd of arrows -/

section Arrows

variable {K : Type} [Lean.Grind.CommRing K]

/-- **A tick turns the arrow.** A share of a tick turns it by that share: turning by two shares is turning by one and then by the other. And some share does turn it. Allowed in the test's table ("how far one tick turns the arrow"). The usual arrows are complex numbers of size one; any numbers that add and multiply will do here. -/
structure TurnsAnArrow (turn : Fraction → K) : Prop where
  together : ∀ a b, turn (a + b) = turn a * turn b
  somewhere : ∃ share, turn share ≠ 1

/-- **All alike for whoever runs along: the crowd rule's Alike, proposed and under review, read from zeros that fit.** Page 4.1.7.11 says it along links, for any zeros. Plain words: there is an arrow at every place and moment. Whoever goes along with the thing finds, at each moment of theirs, the same arrow at every place. It names one level, and no second one, no road, no fall and no gain. It says nothing of how the arrow turns. For a thing at rest (the leg `tick`) it says that all arrows point the same way at each moment. Formally: crowd(event + side) = crowd(event) for a step (x, y) with leg.x·x = q·leg.y·y, which is one that takes the runner no time. -/
def AllAlikeForWhoRunsAlong (q : Fraction) (leg : V) (crowd : V → K) : Prop :=
  ∀ event side : V, leg.x * side.x = q * (leg.y * side.y) → crowd ⟨event.x + side.x, event.y + side.y⟩ = crowd event

/-- **The arrow turns with the ticks: Tick, proposed and under review, read from zeros that fit.** Plain words: along the leg the arrow turns by what the leg counts, and by a share of it for a share of the leg. It isn't part of the crowd rule. The test's table allows it ("how far one tick turns the arrow"). Formally: crowd(event + share·leg) = turn(share·mark(leg))·crowd(event). -/
def TurnsWithTheTicks (turn : Fraction → K) (mark : V → Fraction) (leg : V) (crowd : V → K) : Prop :=
  ∀ (event : V) (share : Fraction), crowd ⟨event.x + share * leg.x, event.y + share * leg.y⟩ = turn (share * mark leg) * crowd event

/-- The square of a leg's ticks, in its time and its place. -/
theorem square_of_ticks_equal_time_square_less_place_square {q c : Fraction} (light : q * (c * c) = 1) {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks) :
    leg.x * leg.x - q * (leg.y * leg.y) = (ticks : Fraction) * ticks := by
  have size := whole.2.2
  rw [← size_is_walls q c light] at size
  rw [← size]; simp only [psize]; constructive_ring

omit [Lean.Grind.CommRing K] in
/-- The same arrows, told by someone who moves: what they read at an event is the arrow that a thing at rest has at that event, read in the rest frame. -/
theorem eq_of_pmul_eq {q : Fraction} {frame : V} (size : psize 0 q frame = 1) {atRest crowd : V → K} (seen : ∀ event, crowd (pmul 0 q event frame) = atRest event) (event : V) :
    crowd event = atRest ⟨event.x * frame.x - q * (event.y * frame.y), event.y * frame.x - event.x * frame.y⟩ := by
  have size : frame.x * frame.x - q * (frame.y * frame.y) = 1 := by rw [← size]; simp only [psize]; constructive_ring
  rw [← seen]
  refine congrArg crowd (Pl.ext ?_ ?_)
  · simp only [pmul]
    calc event.x = event.x * (frame.x * frame.x - q * (frame.y * frame.y)) := by rw [size, Fraction.mul_one]
      _ = _ := by constructive_ring
  · simp only [pmul]
    calc event.y = event.y * (frame.x * frame.x - q * (frame.y * frame.y)) := by rw [size, Fraction.mul_one]
      _ = _ := by constructive_ring

omit [Lean.Grind.CommRing K] in
/-- **The same crowd, seen by someone who moves.** Plain words: tell the arrows of a thing at rest, all alike, to someone who passes by. The same arrows are now those of a thing that runs, and they are alike for whoever runs along. So the crowd rule (proposed, under review) for things that run follows from the one for things at rest, if every observer reads the same arrows off the whole crowd. Page 4.1.7 assumes that for the mark of a step only, so this would be a new use of it. The results below don't lean on this. -/
theorem alike_for_who_runs_of_alike_at_rest {q : Fraction} {leg frame : V} {ticks : Nat} (some_ticks : 0 < ticks) (size : psize 0 q frame = 1) (carried : pmul 0 q ⟨(ticks : Fraction), 0⟩ frame = leg)
    {atRest crowd : V → K} (alike : AllAlikeForWhoRunsAlong q tick atRest) (seen : ∀ event, crowd (pmul 0 q event frame) = atRest event) : AllAlikeForWhoRunsAlong q leg crowd := by
  have positive : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 some_ticks
  have leg_x : leg.x = ticks * frame.x := by rw [← carried]; simp only [pmul]; constructive_ring
  have leg_y : leg.y = ticks * frame.y := by rw [← carried]; simp only [pmul]; constructive_ring
  intro event side level
  have level : frame.x * side.x = q * (frame.y * side.y) := by
    refine OrderedFieldFacts.mul_left_cancel_of_ne_zero (OrderedFieldFacts.ne_of_gt positive) ?_
    calc _ = leg.x * side.x := by rw [leg_x]; constructive_ring
      _ = _ := by rw [level, leg_y]; constructive_ring
  rw [eq_of_pmul_eq size seen, eq_of_pmul_eq size seen event]
  refine Eq.trans (congrArg atRest (Pl.ext ?_ ?_)) (alike ⟨event.x * frame.x - q * (event.y * frame.y), event.y * frame.x - event.x * frame.y⟩ ⟨0, side.y * frame.x - side.x * frame.y⟩ ?_)
  · show (event.x + side.x) * frame.x - q * ((event.y + side.y) * frame.y) = event.x * frame.x - q * (event.y * frame.y) + 0
    constructive_linarith
  · show (event.y + side.y) * frame.x - (event.x + side.x) * frame.y = event.y * frame.x - event.x * frame.y + (side.y * frame.x - side.x * frame.y)
    constructive_ring
  · show (1 : Fraction) * 0 = q * (0 * (side.y * frame.x - side.x * frame.y))
    constructive_ring

/-- **And its turning, seen by someone who moves.** If the arrows of a thing at rest turn with its ticks, then so do those of the running thing, along its leg. The crowd rule isn't used. -/
theorem turns_with_ticks_for_who_runs_of_turning_at_rest {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} {mark : V → Fraction} (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    {leg frame : V} {ticks : Nat} (whole : WholeTicks c leg ticks) (size : psize 0 q frame = 1) (carried : pmul 0 q ⟨(ticks : Fraction), 0⟩ frame = leg)
    {atRest crowd : V → K} (turned : TurnsWithTheTicks turn mark tick atRest) (seen : ∀ event, crowd (pmul 0 q event frame) = atRest event) : TurnsWithTheTicks turn mark leg crowd := by
  have line := clock_of_straight_run_equal_ticks_times_one_tick light same adds whole
  have leg_x : leg.x = ticks * frame.x := by rw [← carried]; simp only [pmul]; constructive_ring
  have leg_y : leg.y = ticks * frame.y := by rw [← carried]; simp only [pmul]; constructive_ring
  intro event share
  rw [eq_of_pmul_eq size seen, eq_of_pmul_eq size seen event, line, ← Fraction.mul_assoc share, ← turned]
  have size : frame.x * frame.x - q * (frame.y * frame.y) = 1 := by rw [← size]; simp only [psize]; constructive_ring
  refine congrArg atRest (Pl.ext ?_ ?_)
  · show (event.x + share * leg.x) * frame.x - q * ((event.y + share * leg.y) * frame.y) = event.x * frame.x - q * (event.y * frame.y) + share * ticks * 1
    rw [leg_x, leg_y]
    calc _ = event.x * frame.x - q * (event.y * frame.y) + share * ticks * (frame.x * frame.x - q * (frame.y * frame.y)) := by constructive_ring
      _ = _ := by rw [size]
  · show (event.y + share * leg.y) * frame.x - (event.x + share * leg.x) * frame.y = event.y * frame.x - event.x * frame.y + share * ticks * 0
    rw [leg_x, leg_y]; constructive_ring

/-- **How fast a running crowd turns at a post.** Plain words: stand still and let the crowd run by. In a time t the arrow in front of you turns by t times the count of one tick, times how long a tick takes the thing. A thing that runs has slower ticks, and yet brings the post *more* turns, because its crowd is slanted and passes. Formally: crowd(moment + t, post) = turn(t · count(tick) · x/n) · crowd(moment, post), for a leg of n ticks that takes the time x. It rests on the proposed crowd rule, under review (`alike`). *Known:* the frequency of a moving thing's wave goes with its energy. -/
theorem crowd_turns_at_a_post {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) {crowd : V → K} (alike : AllAlikeForWhoRunsAlong q leg crowd) (turned : TurnsWithTheTicks turn mark leg crowd) (moment wait post : Fraction) :
    crowd ⟨moment + wait, post⟩ = turn (wait * (mark tick * (leg.x / ticks))) * crowd ⟨moment, post⟩ := by
  have positive : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 whole.1
  have square := square_of_ticks_equal_time_square_less_place_square light whole
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt positive)
  have line := clock_of_straight_run_equal_ticks_times_one_tick light same adds whole
  rw [OrderedFieldFacts.div_def]
  generalize (ticks : Fraction) = n at *
  generalize n⁻¹ = i at *
  have move := turned ⟨moment, post⟩ (wait * leg.x * (i * i))
  have side := alike ⟨moment + wait * leg.x * (i * i) * leg.x, post + wait * leg.x * (i * i) * leg.y⟩ ⟨wait - wait * leg.x * (i * i) * leg.x, -(wait * leg.x * (i * i) * leg.y)⟩ ?_
  · rw [line] at move
    rw [show moment + wait = moment + wait * leg.x * (i * i) * leg.x + (wait - wait * leg.x * (i * i) * leg.x) by constructive_ring]
    refine Eq.trans (Eq.trans ?_ side) (move.trans (congrArg (turn · * _) ?_))
    · exact congrArg (fun y => crowd ⟨_, y⟩) (show post = post + wait * leg.x * (i * i) * leg.y + -(wait * leg.x * (i * i) * leg.y) by constructive_ring)
    · calc _ = wait * leg.x * (n * i) * i * mark tick := by constructive_ring
        _ = _ := by rw [inverse]; constructive_ring
  · show leg.x * (wait - wait * leg.x * (i * i) * leg.x) = q * (leg.y * -(wait * leg.x * (i * i) * leg.y))
    have : leg.x * (wait - wait * leg.x * (i * i) * leg.x) - q * (leg.y * -(wait * leg.x * (i * i) * leg.y)) = wait * leg.x * (1 - (n * i) * (n * i)) := by
      calc _ = wait * leg.x * (1 - (leg.x * leg.x - q * (leg.y * leg.y)) * (i * i)) := by constructive_ring
        _ = _ := by rw [square]; constructive_ring
    rw [inverse] at this
    constructive_linarith

/-! ## 2. Down the ramp the arrows add -/

/-- **The arrows added over all the roads down the ramp.** Each road is given by how long it takes and by what it multiplies an arrow with. Which roads there are, how many, and how much each counts is left open. That the list is the same at every moment is how the count is made: it hears no moment. -/
def addedDownTheRamp (above : Fraction → K) (moment : Fraction) : List (Fraction × K) → K
  | [] => 0
  | road :: others => road.2 * above (moment - road.1) + addedDownTheRamp above moment others

/-- **The turning is kept down the ramp.** Plain words: if the arrows at the edge turn steadily, then the sum over all roads at the foot turns just as steadily. Every road brings the turn of a moment ago, and all of them brought the one before. No road is picked, no turn has to be large, and nothing is left out. *Known:* a wave keeps its frequency across anything that doesn't change in time. -/
theorem turning_is_kept_down_the_ramp {above : Fraction → K} {wait : Fraction} {turned : K} (steady : ∀ moment, above (moment + wait) = turned * above moment) (moment : Fraction) :
    ∀ ramp : List (Fraction × K), addedDownTheRamp above (moment + wait) ramp = turned * addedDownTheRamp above moment ramp
  | [] => by show (0 : K) = turned * 0; constructive_ring
  | road :: others => by
    show _ * above (moment + wait - road.1) + _ = turned * (_ * above (moment - road.1) + _)
    rw [turning_is_kept_down_the_ramp steady moment others, show moment + wait - road.1 = moment - road.1 + wait by constructive_ring, steady]
    constructive_ring

/-- **Arrows run the road.** A crowd along the high leg and one along the low leg. Each keeps the proposed crowd rule, under review (`alikeAbove`, `alikeBelow`), and each turns with the ticks (`turnsAbove`, `turnsBelow`). At the foot of the ramp the low crowd is the high one's arrows at the edge, added over the roads down. And something arrives: the low arrow isn't nought. That is said as: it can be cancelled from a product. -/
structure ArrowsRunTheRoad (q : Fraction) {c : Fraction} (turn : Fraction → K) (count : Fraction → V → Fraction) (high low : Fraction) (road : RoadWithDescent c) (crowdAbove crowdBelow : V → K) (edge foot : Fraction) (ramp : List (Fraction × K)) : Prop where
  alikeAbove : AllAlikeForWhoRunsAlong q road.highLeg crowdAbove
  alikeBelow : AllAlikeForWhoRunsAlong q road.lowLeg crowdBelow
  turnsAbove : TurnsWithTheTicks turn (count high) road.highLeg crowdAbove
  turnsBelow : TurnsWithTheTicks turn (count low) road.lowLeg crowdBelow
  addedDown : ∀ moment, crowdBelow ⟨moment, foot⟩ = addedDownTheRamp (fun begun => crowdAbove ⟨begun, edge⟩) moment ramp
  arrives : ∃ moment, ∀ a b : K, a * crowdBelow ⟨moment, foot⟩ = b * crowdBelow ⟨moment, foot⟩ → a = b

/-- **Balanced.** What a clock counts at a level, times how long a tick takes the thing there, is the same on both levels. Known: the energy of a thing left to run is kept. -/
def Balanced {c : Fraction} (count : Fraction → V → Fraction) (high low : Fraction) (road : RoadWithDescent c) : Prop :=
  count high tick * (road.highLeg.x / road.highTicks) = count low tick * (road.lowLeg.x / road.lowTicks)

/-- Two steady turnings that always agree are the same. -/
theorem turnings_that_always_agree_are_the_same {turn : Fraction → K} (turns : TurnsAnArrow turn) (at_rest : turn 0 = 1) {a b : Fraction} (agree : ∀ wait, turn (wait * a) = turn (wait * b)) : a = b := by
  have ⟨share, moved⟩ := turns.somewhere
  if equal : a - b = 0 then constructive_linarith else
  refine absurd ?_ moved
  have inverse := OrderedFieldFacts.inv_mul_cancel (a - b) equal
  generalize (a - b)⁻¹ = i at inverse
  have key := agree (share * i)
  calc turn share = turn (share * i * a + -(share * i * b)) := congrArg turn (by
        calc share = share * (i * (a - b)) := by rw [inverse, Fraction.mul_one]
          _ = _ := by constructive_ring)
    _ = turn (share * i * b) * turn (-(share * i * b)) := by rw [turns.together, key]
    _ = 1 := by rw [← turns.together, OrderedFieldFacts.add_neg_cancel, at_rest]

/-- **Arrows run only balanced roads.** Plain words: if a thing is a crowd of arrows, all alike for whoever goes along, and its arrows add over the roads down the ramp, then the count times the time of a tick is the same at the top and at the bottom. *Shape:* two posts see the same number of turns. Formally: count(high, tick)·x₁/n₁ = count(low, tick)·x₂/n₂. The counts may be any two numbers, and which roads the ramp has makes no difference. It holds exactly and not only when a tick turns the arrow far. It rests on the proposed crowd rule, under review. -/
theorem arrows_run_only_balanced_roads {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} (turns : TurnsAnArrow turn) {count : Fraction → V → Fraction} {high low : Fraction} {road : RoadWithDescent c}
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) {crowdAbove crowdBelow : V → K} {edge foot : Fraction} {ramp : List (Fraction × K)}
    (run : ArrowsRunTheRoad q turn count high low road crowdAbove crowdBelow edge foot ramp) : Balanced count high low road := by
  have ⟨moment, arrives⟩ := run.arrives
  have up := crowd_turns_at_a_post light road.highWhole (same high) (adds high) run.alikeAbove run.turnsAbove
  have down := crowd_turns_at_a_post light road.lowWhole (same low) (adds low) run.alikeBelow run.turnsBelow
  have agree (wait : Fraction) : turn (wait * (count high tick * (road.highLeg.x / road.highTicks))) = turn (wait * (count low tick * (road.lowLeg.x / road.lowTicks))) := by
    refine arrives _ _ ?_
    rw [← down, run.addedDown, run.addedDown]
    exact (turning_is_kept_down_the_ramp (fun begun => up begun wait edge) moment ramp).symm
  refine turnings_that_always_agree_are_the_same turns (arrives _ _ ?_) agree
  have still := down moment 0 foot
  rw [Fraction.zero_mul, Fraction.add_zero] at still
  rw [← still]; constructive_ring

/-! ## 3. Balanced is the most -/
end Arrows

/-- A leg that is slid has room for no more ticks than its own, and the time gained times how long a tick takes. -/
theorem slid_leg_has_room_for_own_ticks_and_later_times_dilation {q c : Fraction} (light : q * (c * c) = 1) {leg : V} {ticks slid times : Nat} (whole : WholeTicks c leg ticks) {later : Fraction}
    (room : HasRoomFor c (longerLeg times later leg) slid) : (slid : Fraction) ≤ times * ticks + later * (leg.x / ticks) := by
  have positive : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 whole.1
  have own := square_of_ticks_equal_time_square_less_place_square light whole
  have scale := pos_of_mul_mul_self_eq_one light
  have ⟨forward, most⟩ := room
  rw [← size_is_walls q c light] at most
  have most : (slid : Fraction) * slid ≤ (times * leg.x + later) * (times * leg.x + later) - q * ((times * leg.y) * (times * leg.y)) := OrderedFieldFacts.le_trans most (OrderedFieldFacts.le_of_eq (by simp only [psize, longerLeg]; constructive_ring))
  have forward : 0 < (times : Fraction) * leg.x + later := forward
  have goes := whole.2.1
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt positive)
  have slid_square := OrderedFieldFacts.mul_self_nonneg (slid : Fraction)
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := (ticks : Fraction)) ?_ positive
  have right : (times * ticks + later * (leg.x / ticks)) * (ticks : Fraction) = leg.x * (times * leg.x + later) - q * (leg.y * (times * leg.y)) := by
    rw [OrderedFieldFacts.div_def]
    calc _ = times * ((ticks : Fraction) * ticks) + later * leg.x * (ticks * (ticks : Fraction)⁻¹) := by constructive_ring
      _ = _ := by rw [inverse, ← own]; constructive_ring
  rw [right]
  generalize (ticks : Fraction) = n at *
  generalize (slid : Fraction) = a at *
  generalize leg.x = x at *
  generalize leg.y = y at *
  generalize (times : Fraction) * x + later = x' at *
  generalize (times : Fraction) * y = y' at *
  have cross := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt scale) (OrderedFieldFacts.mul_self_nonneg (x * y' - y * x'))
  have product_pos := OrderedFieldFacts.mul_pos goes forward
  have both : (q * (y * y')) * (q * (y * y')) ≤ (x * x') * (x * x') := by
    have a1 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg x) (show 0 ≤ x' * x' - q * (y' * y') by constructive_linarith)
    have a2 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt scale) (OrderedFieldFacts.mul_self_nonneg y')) (show 0 ≤ x * x - q * (y * y) by have := OrderedFieldFacts.mul_self_nonneg n; constructive_linarith)
    constructive_linarith
  have inner_nonneg : 0 ≤ x * x' - q * (y * y') := by
    have := Moves.Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt product_pos) both
    constructive_linarith
  refine Moves.Roots.le_of_sq_le inner_nonneg ?_
  have b1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right most (OrderedFieldFacts.mul_self_nonneg n)
  rw [← own] at b1
  calc a * n * (a * n) = a * a * (n * n) := by constructive_ring
    _ = a * a * (x * x - q * (y * y)) := by rw [own]
    _ ≤ _ := b1
    _ ≤ _ := by constructive_linarith

/-- **Balanced is the most.** Plain words: on a balanced road, beginning the descent sooner or later never counts more. What is won on one level is lost on the other, and bends lose besides. -/
theorem counts_the_most_if_balanced {q c : Fraction} (light : q * (c * c) = 1) {count : Fraction → V → Fraction} {high low : Fraction} {road : RoadWithDescent c}
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (high_goes_on : 0 ≤ count high tick) (low_goes_on : 0 ≤ count low tick)
    (balanced : Balanced count high low road) : CountsTheMost c count high low road := by
  intro times later above below positive room_above room_below
  rw [count_of_wait (adds _), count_of_wait (adds _), clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive road.highWhole),
    clock_of_straight_run_equal_ticks_times_one_tick light (same _) (adds _) (wholeTicks_longerLeg positive road.lowWhole), OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_mul]
  have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (slid_leg_has_room_for_own_ticks_and_later_times_dilation light road.highWhole room_above) high_goes_on
  have h2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (slid_leg_has_room_for_own_ticks_and_later_times_dilation light road.lowWhole room_below) low_goes_on
  have even : later * (count high tick * (road.highLeg.x / road.highTicks)) = later * (count low tick * (road.lowLeg.x / road.lowTicks)) := congrArg _ balanced
  constructive_linarith

/-- **Most and balanced are one and the same** for these roads, where only the moment of descent is varied and no clock runs backwards. So most ticks, as 4.1.7.8.1 uses it, says neither more nor less than the balance. -/
theorem counts_the_most_if_and_only_if_balanced {q c : Fraction} (light : q * (c * c) = 1) {count : Fraction → V → Fraction} {high low : Fraction} {road : RoadWithDescent c}
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (high_goes_on : 0 ≤ count high tick) (low_goes_on : 0 ≤ count low tick) :
    CountsTheMost c count high low road ↔ Balanced count high low road :=
  ⟨most_ticks_balance light same adds, counts_the_most_if_balanced light same adds high_goes_on low_goes_on⟩

/-- **A thing runs faster where clocks run slower.** Plain words: read the other way round, the balance is why a thing speeds up on its way down. Its ticks are fewer there, so it must run to keep its arrows turning as fast at a post. If the low clock counts less, a tick takes the thing longer on the low leg, which is to say that it moves faster. -/
theorem runs_faster_where_clocks_run_slower {c : Fraction} {count : Fraction → V → Fraction} {high low : Fraction} {road : RoadWithDescent c}
    (goes_on : 0 < count low tick) (low_counts_less : count low tick < count high tick) (balanced : Balanced count high low road) : road.highLeg.x / road.highTicks < road.lowLeg.x / road.lowTicks := by
  have up : 0 < road.highLeg.x / road.highTicks := tick_takes_some_time road.highWhole
  have more := OrderedFieldFacts.mul_lt_mul_of_pos_right low_counts_less up
  rw [show _ * _ = _ from balanced] at more
  refine OrderedFieldFacts.lt_of_not_le fun back => ?_
  have less := OrderedFieldFacts.mul_le_mul_of_nonneg_left back (OrderedFieldFacts.le_of_lt goes_on)
  exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le more less)

/-! ## 4. The two targets, from arrows -/

/-- **A weaker assumption than most ticks.** A thing left to run takes a balanced road. -/
def TakesABalancedRoad {c : Fraction} (count : Fraction → V → Fraction) (Taken : Fraction → Fraction → RoadWithDescent c → Prop) : Prop :=
  ∀ high low road, Taken high low road → Balanced count high low road

/-- **Both targets, on balance alone.** The height result goes through with *balanced* in place of *the most*. -/
theorem both_targets_met_on_balance_alone {count : Fraction → V → Fraction} {Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall experiment.fallRate experiment.lightScale Taken) (balanced : TakesABalancedRoad count Taken) : MeetsBothTargets experiment count := by
  refine both_targets_met_if_things_take_the_road_of_most_ticks (Taken := fun high low road => Taken high low road ∧ (high = 0 ∨ low = 0)) same adds one
    (fun drop positive => have ⟨⟨r1, t1, s1⟩, ⟨r2, t2, s2⟩⟩ := fall drop positive; ⟨⟨r1, ⟨t1, Or.inr rfl⟩, s1⟩, ⟨r2, ⟨t2, Or.inl rfl⟩, s2⟩⟩) ?_
  intro high low road ⟨taken, level⟩
  have even := balanced high low road taken
  have p1 : 0 < road.highLeg.x / road.highTicks := tick_takes_some_time road.highWhole
  have p2 : 0 < road.lowLeg.x / road.lowTicks := tick_takes_some_time road.lowWhole
  have nonneg_of {a s : Fraction} (s_pos : 0 < s) (h : 0 ≤ a * s) : 0 ≤ a := OrderedFieldFacts.le_of_mul_le_mul_right (by rw [Fraction.zero_mul]; exact h) s_pos
  have nought : 0 ≤ count 0 tick := by rw [one]; exact OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  refine counts_the_most_if_balanced experiment.light same adds ?_ ?_ even
  · cases level with
    | inl h => rw [h]; exact nought
    | inr l => subst l; exact nonneg_of p1 (by rw [show _ * _ = _ from even]; exact OrderedFieldFacts.mul_nonneg nought (OrderedFieldFacts.le_of_lt p2))
  · cases level with
    | inr l => rw [l]; exact nought
    | inl h => subst h; exact nonneg_of p2 (by rw [← show _ * _ = _ from even]; exact OrderedFieldFacts.mul_nonneg nought (OrderedFieldFacts.le_of_lt p1))

/-- Each road that things take is run by some crowd of arrows, for some edge, foot and ramp. This is where the proposed crowd rule, under review, comes into the test. -/
def RunsAsACrowdOfArrows (q : Fraction) {c : Fraction} {K : Type} [Lean.Grind.CommRing K] (turn : Fraction → K) (count : Fraction → V → Fraction) (Taken : Fraction → Fraction → RoadWithDescent c → Prop) : Prop :=
  ∀ high low road, Taken high low road → ∃ crowdAbove crowdBelow edge foot ramp, ArrowsRunTheRoad q turn count high low road crowdAbove crowdBelow edge foot ramp

/-- **Both targets, from arrows.** `MeetsBothTargets` of the two-target test, unchanged, if things fall as measured and run as crowds of arrows, all alike for whoever goes along, that add down the ramp. That things take the road of most ticks isn't assumed. It rests on the proposed crowd rule, under review. -/
theorem both_targets_met_if_things_run_as_crowds_of_arrows {K : Type} [Lean.Grind.CommRing K] {turn : Fraction → K} (turns : TurnsAnArrow turn) {count : Fraction → V → Fraction} {Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (one : count 0 tick = 1)
    (fall : ThingsFall experiment.fallRate experiment.lightScale Taken) (arrows : RunsAsACrowdOfArrows experiment.lightScale turn count Taken) : MeetsBothTargets experiment count :=
  both_targets_met_on_balance_alone same adds one fall fun high low road taken =>
    have ⟨_, _, _, _, _, run⟩ := arrows high low road taken
    arrows_run_only_balanced_roads experiment.light turns same adds run

/-! ## 5. Not hollow -/

section Arrows
variable {K : Type} [Lean.Grind.CommRing K]

/-- The crowd that goes with a leg: at an event, the turn of the ticks that whoever runs along would have counted by then. -/
def crowdInStep (q : Fraction) (turn : Fraction → K) (rate : Fraction) (leg : V) (ticks : Nat) (event : V) : K :=
  turn (rate * ((leg.x * event.x - q * (leg.y * event.y)) / ticks))

omit [Lean.Grind.CommRing K] in
/-- It keeps the crowd rule: all alike for whoever runs along. -/
theorem allAlikeForWhoRunsAlong_crowdInStep (q : Fraction) (turn : Fraction → K) (rate : Fraction) (leg : V) (ticks : Nat) : AllAlikeForWhoRunsAlong q leg (crowdInStep q turn rate leg ticks) := by
  refine fun event side level => congrArg turn ?_
  show _ * ((leg.x * (event.x + side.x) - q * (leg.y * (event.y + side.y))) / _) = _
  rw [show leg.x * (event.x + side.x) - q * (leg.y * (event.y + side.y)) = leg.x * event.x - q * (leg.y * event.y) + (leg.x * side.x - q * (leg.y * side.y)) by constructive_ring, level]
  exact congrArg (fun z => rate * (z / ticks)) (by constructive_ring)

/-- And it turns with the ticks. -/
theorem turnsWithTheTicks_crowdInStep {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} (turns : TurnsAnArrow turn) {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) : TurnsWithTheTicks turn mark leg (crowdInStep q turn (mark tick) leg ticks) := by
  have square := square_of_ticks_equal_time_square_less_place_square light whole
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.2 whole.1))
  intro event share
  unfold crowdInStep
  rw [← turns.together, clock_of_straight_run_equal_ticks_times_one_tick light same adds whole]
  refine congrArg turn ?_
  simp only [OrderedFieldFacts.div_def]
  calc _ = share * mark tick * ((leg.x * leg.x - q * (leg.y * leg.y)) * (ticks : Fraction)⁻¹) + mark tick * ((leg.x * event.x - q * (leg.y * event.y)) * (ticks : Fraction)⁻¹) := by constructive_ring
    _ = share * mark tick * ((ticks : Fraction) * (ticks * (ticks : Fraction)⁻¹)) + mark tick * ((leg.x * event.x - q * (leg.y * event.y)) * (ticks : Fraction)⁻¹) := by rw [square]; constructive_ring
    _ = _ := by rw [inverse]; constructive_ring

/-- **And every balanced road has such a crowd,** for any arrows that a tick turns, the usual ones too. So the arrows leave out only the roads that aren't balanced, and `ArrowsRunTheRoad` can always be met on the others. One road down the ramp is enough for it. -/
theorem arrows_run_every_balanced_road {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} (turns : TurnsAnArrow turn) (at_rest : turn 0 = 1) {count : Fraction → V → Fraction} {high low : Fraction} {road : RoadWithDescent c}
    (same : ∀ height, SameForEveryObserver q c (count height)) (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) (balanced : Balanced count high low road) (goes_down : Fraction) :
    ArrowsRunTheRoad q turn count high low road (crowdInStep q turn (count high tick) road.highLeg road.highTicks) (crowdInStep q turn (count low tick) road.lowLeg road.lowTicks) 0 0
      [(goes_down, turn (goes_down * (count high tick * (road.highLeg.x / road.highTicks))))] := by
  refine ⟨allAlikeForWhoRunsAlong_crowdInStep _ _ _ _ _, allAlikeForWhoRunsAlong_crowdInStep _ _ _ _ _, turnsWithTheTicks_crowdInStep light turns road.highWhole (same _) (adds _), turnsWithTheTicks_crowdInStep light turns road.lowWhole (same _) (adds _), fun moment => ?_, 0, fun a b => ?_⟩
  · show turn _ = turn _ * turn _ + 0
    rw [← turns.together]
    have balanced : _ = _ := balanced
    refine Eq.trans (congrArg turn ?_) (show turn _ = turn _ + 0 by constructive_ring)
    simp only [OrderedFieldFacts.div_def] at balanced ⊢
    calc _ = moment * (count low tick * (road.lowLeg.x * (road.lowTicks : Fraction)⁻¹)) := by constructive_ring
      _ = _ := by rw [← balanced]; constructive_ring
  · have : crowdInStep q turn (count low tick) road.lowLeg road.lowTicks ⟨0, 0⟩ = 1 := by
      unfold crowdInStep
      rw [← at_rest]; exact congrArg turn (by simp only [OrderedFieldFacts.div_def]; constructive_ring)
    rw [this]; intro h
    calc a = a * 1 := by constructive_ring
      _ = b * 1 := h
      _ = b := by constructive_ring
end Arrows

/-! ### One kind of arrow that turns by every share of a tick, in fractions alone -/

/-- A share of a tick turns the arrow to 1 + share·ε, with ε·ε = 0 (a dual number). It turns by every share of a tick in fractions alone, which arrows on a circle can't do without
numbers beyond fractions. It never comes round, so it isn't quantum theory's arrow. It only shows that the assumptions can be met. -/
def smallTurn (share : Fraction) : DualNumber Fraction := ⟨1, share⟩

/-- It turns an arrow. -/
theorem turnsAnArrow_smallTurn : TurnsAnArrow smallTurn :=
  ⟨fun first second => DualNumber.ext' (by show (1 : Fraction) = 1 * 1; constructive_ring) (by show first + second = 1 * second + first * 1; constructive_ring),
    1, fun same => absurd (congrArg DualNumber.tangent same) (by decide +kernel)⟩

/-- **The assumptions hold together.** Some count, some falls and some arrows keep every hypothesis of `both_targets_met_if_things_run_as_crowds_of_arrows`. They are built to fit and are no evidence. -/
theorem assumptions_hold_together (falls : 0 < experiment.fallRate) :
    ∃ (count : Fraction → V → Fraction) (Taken : Fraction → Fraction → RoadWithDescent experiment.speedOfLight → Prop),
      (∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) ∧ (∀ height, AddsAtRest (· + ·) 0 (count height)) ∧ count 0 tick = 1 ∧
      ThingsFall experiment.fallRate experiment.lightScale Taken ∧ TurnsAnArrow smallTurn ∧ RunsAsACrowdOfArrows experiment.lightScale smallTurn count Taken := by
  have ⟨same, adds, one, fall, most⟩ := HeightInTheCount.assumptions_hold_together experiment falls
  exact ⟨_, _, same, adds, one, fall, turnsAnArrow_smallTurn, fun high low road taken =>
    ⟨_, _, _, _, _, arrows_run_every_balanced_road experiment.light turnsAnArrow_smallTurn rfl same adds (most_ticks_balance experiment.light same adds (most high low road taken)) 0⟩⟩

end MostTicksFromArrows
