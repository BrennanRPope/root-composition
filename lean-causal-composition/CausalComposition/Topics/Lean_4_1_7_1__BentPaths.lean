/-
  4.1.7.1 The ticks along a bent path
  ====================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_1__bent-paths/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  The picture. Two dots on paper, with time running across from one to the other. A straight line joins them, and a wavy one. The wavy line takes more ink and counts fewer ticks. Travel along a curve costs time like any travel. Only the instant of changing direction is free.

  1. `turn_adds_nothing`: from two halves, a turn puts nothing on a clock. Together they say exactly that, since a free turn meets both. Each alone says less.
     `NoTurnTakesTicksAway`: a turn never takes ticks off.
     `UndoneTurnLeavesNothing`: a turn, undone on the spot, leaves nothing.
     Turns may be by any amount and either way. No grid is used, and no matching of left and right.
  2. `clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick`: so a path of straight legs counts the ticks of its legs, added up.
  3. `mark_that_goes_by_the_count_is_one_mark_for_each_tick`: any mark that goes only by the clock's count is one fixed mark, once for each tick. For the arrow of quantum theory that is an assumption more, `GoesOnlyByCount`.
  4. Each is needed: `cost_at_each_corner_is_left_after_undoing`, `cost_by_sharpness_is_left_after_undoing`, `area_at_corner_takes_ticks_away`, and for the arrow `arrow_turned_by_area_does_not_go_by_the_count`.
  5. For relativity, `clock_that_went_and_came_back_counts_less`. For quantum theory, `only_difference_in_ticks_shows_for_bent_paths`.

  Known physics: the clock hypothesis, the clocks that part and meet again, and the phase of a path as a multiple of its proper time.
-/
import CausalComposition.Topics.Lean_4_1_7__TicksAlongAPath

namespace BentPaths

open NumberJobs SpeedRuler CausalOrder Moves CircleOp TicksAlongAPath

/-! ## Paths -/

/-- **A leg**: a straight step, and how many own ticks it takes. A path is a list of legs, with a turn between each and the next. -/
structure Leg where
  /-- where the leg ends, read from where it starts -/
  step : V
  /-- its own ticks -/
  ticks : Nat

/-- Every leg of the path is as many whole ticks long as it says. Which way it goes is left open, and so is how sharply the path turns. -/
def WholeLegs (c : Fraction) (path : List Leg) : Prop := ∀ leg ∈ path, WholeTicks c leg.step leg.ticks

/-- The ticks of all the legs of a path, added up. -/
def ticksOfLegs (path : List Leg) : Nat := (path.map Leg.ticks).sum

/-- Where a path ends that starts at `here`. -/
def endOfPath : Event → List Leg → Event
  | here, [] => here
  | here, leg :: rest => endOfPath (move here leg.step) rest

/-- Staying in one place for so many ticks, one tick at a time. -/
def waitFor (ticks : Nat) : List Leg := List.replicate ticks ⟨tick, 1⟩

/-- **The clock's count along a path.** Plain words: go along the path. Each straight leg puts its mark on. Each turn puts on whatever a turn costs, and that may depend on where it happens and on the legs before and after it. -/
def countAlong (mark : V → Fraction) (turn : Event → V → V → Fraction) : Event → List Leg → Fraction
  | _, [] => 0
  | _, [last] => mark last.step
  | here, leg :: next :: rest =>
    mark leg.step + turn (move here leg.step) leg.step next.step + countAlong mark turn (move here leg.step) (next :: rest)

/-! ## What goes in -/

/-- **No turn takes ticks away.** Plain words: a clock doesn't go back because its path turned. Asked for turns between any two directions slower than light. -/
def NoTurnTakesTicksAway (c : Fraction) (turn : Event → V → V → Fraction) : Prop :=
  ∀ here before after, IsFrame c before → IsFrame c after → 0 ≤ turn here before after

/-- **A turn undone on the spot leaves nothing.** Plain words: turn, and with no time gone by turn straight back. Nobody could tell that anything happened, and the clock shows what it showed. This is the idea that carries the weight. -/
def UndoneTurnLeavesNothing (c : Fraction) (turn : Event → V → V → Fraction) : Prop :=
  ∀ here before after, IsFrame c before → IsFrame c after → turn here before after + turn here after before = 0

/-- **A mark goes only by the count.** Plain words: on two paths of whole ticks whose clocks count the same, the mark is the same, whatever the paths look like. Asked of quantum theory's arrow, it says that the arrow is turned by the clock and by nothing else. That fails in a field, and with more than one direction of space also for spin. -/
def GoesOnlyByCount {M : Type} (c : Fraction) (count : List Leg → Fraction) (mark : List Leg → M) : Prop :=
  ∀ first second, WholeLegs c first → WholeLegs c second → count first = count second → mark first = mark second

/-- **A mark adds while waiting.** Plain words: no path carries nothing yet, and one tick more of waiting puts the mark of one tick on. -/
def AddsWhileWaiting {M : Type} (join : M → M → M) (nothing : M) (mark : List Leg → M) : Prop :=
  mark [] = nothing ∧ ∀ ticks : Nat, mark (waitFor (ticks + 1)) = join (mark (waitFor ticks)) (mark (waitFor 1))

/-! ## The step -/

/-- Both light readings of a wait are the time waited. -/
theorem plus_eq_and_minus_eq (c time : Fraction) : plus c ⟨time, 0⟩ = time ∧ minus c ⟨time, 0⟩ = time := by
  have nought : (0 : Fraction) / c = 0 := Fraction.zero_mul _
  simp only [plus, minus]; rw [nought]
  exact ⟨by constructive_ring, by constructive_ring⟩

/-- A leg of whole ticks goes slower than light and forward in time. -/
theorem isFrame_of_wholeTicks {q c : Fraction} (light : q * (c * c) = 1) {step : V} {ticks : Nat} (whole : WholeTicks c step ticks) : IsFrame c step := by
  have counted : (0 : Fraction) < ticks := OrderedFieldFacts.natCast_pos.2 whole.1
  have ⟨frame, is_frame, _, back⟩ := exists_isFrame_of_plus_mul_minus_eq_mul_self light counted whole.2.1 whole.2.2
  rw [← back]
  exact ⟨by rw [plus_mul q c light]; exact OrderedFieldFacts.mul_pos (by rw [(plus_eq_and_minus_eq c _).1]; exact counted) is_frame.forward,
    by rw [minus_mul q c light]; exact OrderedFieldFacts.mul_pos (by rw [(plus_eq_and_minus_eq c _).2]; exact counted) is_frame.backward⟩

/-- **A turn adds nothing.** Plain words: a turn takes no ticks away, and neither does the turn back. Together they leave nothing. So neither put anything on. It holds for a turn by any amount, either way, anywhere.

*Shape:* two lengths laid end to end that come to no length at all are both no length. *Known:* the clock hypothesis of relativity. The two halves together say no less than it: a free turn meets both. The gain is that each can be judged, and broken, by itself. -/
theorem turn_adds_nothing {c : Fraction} {turn : Event → V → V → Fraction} (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) (here : Event) {before after : V} (goes_before : IsFrame c before) (goes_after : IsFrame c after) : turn here before after = 0 := by
  have there := never_less here before after goes_before goes_after
  have back := never_less here after before goes_after goes_before
  have both := undone here before after goes_before goes_after
  exact Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) there

/-- **A bent path counts the ticks of its legs.** Plain words: take any path made of straight legs, each of whole own ticks, with turns by any amount between them. Its clock counts the ticks of the legs, added up, and nothing for the turns. Every leg costs time. Only the instants between them are free.

*Shape:* each leg is as long as the wait that ends on the same grey curve (4.1.7). Lay those waits end to end.

*Formally:* the count is (n₁ + … + nₖ) times the mark of one tick. *Known:* proper time along a broken path. -/
theorem clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) : ∀ (start : Event) {path : List Leg}, WholeLegs c path → countAlong mark turn start path = (ticksOfLegs path : Fraction) * mark tick
  | _, [], _ => (Fraction.zero_mul _).symm
  | _, [last], whole => by
    rw [countAlong, clock_of_straight_run_equal_ticks_times_one_tick light same adds (whole last (List.mem_singleton.2 rfl))]; rfl
  | start, leg :: next :: rest, whole => by
    have first := whole leg (List.mem_cons_self ..)
    have others : WholeLegs c (next :: rest) := fun other among => whole other (List.mem_cons_of_mem _ among)
    rw [countAlong, turn_adds_nothing never_less undone _ (isFrame_of_wholeTicks light first) (isFrame_of_wholeTicks light (others next (List.mem_cons_self ..))),
      clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone _ others, clock_of_straight_run_equal_ticks_times_one_tick light same adds first,
      show ticksOfLegs (leg :: next :: rest) = leg.ticks + ticksOfLegs (next :: rest) from rfl, OrderedFieldFacts.natCast_add]
    constructive_ring

/-- Waiting is done in whole ticks. -/
theorem wholeLegs_waitFor (c : Fraction) (ticks : Nat) : WholeLegs c (waitFor ticks) := fun leg among => by
  rw [(List.mem_replicate.1 among).2]
  exact ⟨Nat.one_pos, OrderedFieldFacts.zero_lt_one, by rw [tick, (plus_eq_and_minus_eq c 1).1, (plus_eq_and_minus_eq c 1).2]; decide +kernel⟩

/-- A wait of so many ticks has so many ticks. -/
theorem ticksOfLegs_waitFor : ∀ ticks : Nat, ticksOfLegs (waitFor ticks) = ticks
  | 0 => rfl
  | ticks + 1 => by
    show 1 + ticksOfLegs (waitFor ticks) = ticks + 1
    rw [ticksOfLegs_waitFor ticks, Nat.add_comm]

/-- **A mark that goes only by the count is one fixed mark, once for each tick, on any bent path.** Plain words: let a mark go by the clock's count and by nothing else, and let it add while waiting. Then on every path, however it bends, it is the mark of one tick, put on once for each tick of its legs. How marks are put together is left open, as in 4.1.7: numbers for a clock, turns for quantum theory's arrow.

*Shape:* a bent path of n ticks carries what a wait of n ticks carries. -/
theorem mark_that_goes_by_the_count_is_one_mark_for_each_tick {M : Type} {join : M → M → M} {nothing : M} {carried : List Leg → M} {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} (by_count : GoesOnlyByCount c (countAlong mark turn start) carried) (waits : AddsWhileWaiting join nothing carried)
    {path : List Leg} (whole : WholeLegs c path) : carried path = marksInARow join nothing (carried (waitFor 1)) (ticksOfLegs path) := by
  have waited (ticks : Nat) : carried (waitFor ticks) = marksInARow join nothing (carried (waitFor 1)) ticks := by
    induction ticks with
    | zero => exact waits.1
    | succ ticks before => rw [waits.2, before]; rfl
  rw [← waited]
  exact by_count _ _ whole (wholeLegs_waitFor c _) (by
    rw [clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start whole,
      clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start (wholeLegs_waitFor c _), ticksOfLegs_waitFor])

/-! ## Each assumption is needed -/

/-- The signed area between two steps, twice the triangle that they span. Nought when they go the same way. -/
def signedArea (before after : V) : Fraction := before.x * after.y - before.y * after.x

/-- **Rival: each corner costs one tick.** -/
def costAtEachCorner (_here : Event) (before after : V) : Fraction := if signedArea before after = 0 then 0 else 1

/-- **Rival: a turn costs more, the sharper it is.** The square of the spanned area over the two squared lengths: nought for straight on, and without bound near the speed of light. -/
def costBySharpness (_here : Event) (before after : V) : Fraction :=
  signedArea before after * signedArea before after / (psize 0 1 before * psize 0 1 after)

/-- **Rival: a turn adds the area that the corner cuts off,** to one side as a gain and to the other as a loss. -/
def areaAtCorner (_here : Event) (before after : V) : Fraction := signedArea before after / 2

/-- **One tick a corner takes nothing away, but isn't undone.** Plain words: turn and turn straight back, and two ticks are left over. So "a turn undone leaves nothing" can't be left out. -/
theorem cost_at_each_corner_is_left_after_undoing : NoTurnTakesTicksAway 1 costAtEachCorner ∧ ¬ UndoneTurnLeavesNothing 1 costAtEachCorner := by
  refine ⟨fun _ before after _ _ => ?_, fun undone => ?_⟩
  · unfold costAtEachCorner; split
    · exact OrderedFieldFacts.le_refl
    · exact OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  · exact absurd (undone ⟨0, 0⟩ ⟨5, 3⟩ ⟨5, -3⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)

/-- **A cost by sharpness takes nothing away, and all observers agree on it, but it isn't undone.** Plain words: that every observer reads the same cost isn't enough to make a turn free. -/
theorem cost_by_sharpness_is_left_after_undoing : NoTurnTakesTicksAway 1 costBySharpness ∧
    (∀ here before after frame, psize 0 1 frame = 1 → costBySharpness here (pmul 0 1 before frame) (pmul 0 1 after frame) = costBySharpness here before after) ∧ ¬ UndoneTurnLeavesNothing 1 costBySharpness := by
  have positive {step : V} (goes : IsFrame 1 step) : 0 < psize 0 1 step := by
    rw [size_is_walls 1 1 (by decide +kernel)]; exact OrderedFieldFacts.mul_pos goes.forward goes.backward
  refine ⟨fun _ before after goes_before goes_after => ?_, fun _ before after frame size => ?_, fun undone => ?_⟩
  · unfold costBySharpness
    exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg _) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos (OrderedFieldFacts.mul_pos (positive goes_before) (positive goes_after))))
  · have area : signedArea (pmul 0 1 before frame) (pmul 0 1 after frame) = signedArea before after * psize 0 1 frame := by
      simp only [signedArea, pmul, psize]; constructive_ring
    unfold costBySharpness; rw [area, psize_mul, psize_mul, size, Fraction.mul_one, Fraction.mul_one, Fraction.mul_one]
  · exact absurd (undone ⟨0, 0⟩ ⟨5, 3⟩ ⟨5, -3⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)

/-- **The area at a corner is undone, but one way round it takes ticks away.** Plain words: what a left turn gives, a right turn takes. So "no turn takes ticks away" can't be left out. -/
theorem area_at_corner_takes_ticks_away : UndoneTurnLeavesNothing 1 areaAtCorner ∧ ¬ NoTurnTakesTicksAway 1 areaAtCorner := by
  refine ⟨fun _ before after _ _ => ?_, fun never_less => ?_⟩
  · unfold areaAtCorner signedArea; constructive_field
  · exact absurd (never_less ⟨0, 0⟩ ⟨5, 3⟩ ⟨5, -3⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)

/-- Twice the signed area between a path from `here` and the straight line from the zero of clock and ruler to its end. -/
def areaUnderPath : Event → List Leg → Fraction
  | _, [] => 0
  | here, leg :: rest => signedArea here leg.step + areaUnderPath (move here leg.step) rest

/-- **Rival for the arrow: it is turned by the area between the path and the straight line.** A quarter turn one way or the other, by the side the area is on, and none if there is no area. A charge in an electric field has an arrow turned by such an area. -/
def turnByArea (path : List Leg) : UnitCircle Fraction :=
  if areaUnderPath ⟨0, 0⟩ path = 0 then 1 else if 0 < areaUnderPath ⟨0, 0⟩ path then UnitCircle.quarterTurn else UnitCircle.quarterTurn⁻¹

/-- **An arrow turned by area adds while waiting, and carries nothing on a straight run, but doesn't go by the count.** Plain words: go out to the left and back, or out to the right and back. The two clocks count the same eight ticks, and the arrows point opposite ways. So "the arrow goes only by the count" can't be left out. In an electric field it is false. -/
theorem arrow_turned_by_area_does_not_go_by_the_count : AddsWhileWaiting (· * ·) 1 turnByArea ∧ (∀ leg, turnByArea [leg] = 1) ∧
    ¬ GoesOnlyByCount 1 (fun path => (ticksOfLegs path : Fraction)) turnByArea := by
  have no_area (time : Fraction) (ticks : Nat) : areaUnderPath ⟨time, 0⟩ (waitFor ticks) = 0 := by
    induction ticks generalizing time with
    | zero => rfl
    | succ ticks before =>
      show signedArea ⟨time, 0⟩ tick + areaUnderPath (move ⟨time, 0⟩ tick) (waitFor ticks) = 0
      rw [show move ⟨time, 0⟩ tick = (⟨time + 1, 0⟩ : V) from Pl.ext rfl (Fraction.add_zero 0), before]
      simp only [signedArea, tick]; constructive_ring
  have unturned {path : List Leg} (area : areaUnderPath ⟨0, 0⟩ path = 0) : turnByArea path = 1 := by unfold turnByArea; rw [area]; rfl
  refine ⟨⟨unturned rfl, fun ticks => ?_⟩, fun leg => unturned ?_, fun by_count => ?_⟩
  · rw [unturned (no_area 0 _), unturned (no_area 0 _), unturned (no_area 0 _)]; exact (UnitCircle.one_mul 1).symm
  · simp only [areaUnderPath, signedArea]; constructive_ring
  · have whole (way : V) (back : V) (out : WholeTicks 1 way 4) (home : WholeTicks 1 back 4) : WholeLegs 1 [⟨way, 4⟩, ⟨back, 4⟩] := fun leg among => by
      rcases List.mem_cons.1 among with rfl | among
      · exact out
      · rw [List.mem_singleton.1 among]; exact home
    have equal := by_count [⟨⟨5, 3⟩, 4⟩, ⟨⟨5, -3⟩, 4⟩] [⟨⟨5, -3⟩, 4⟩, ⟨⟨5, 3⟩, 4⟩] (whole _ _ (by decide +kernel) (by decide +kernel)) (whole _ _ (by decide +kernel) (by decide +kernel)) rfl
    exact absurd (congrArg (fun turn => turn.1.im) equal) (by decide +kernel)

/-! ## One result for each side -/

/-- No path takes fewer units of an observer's time than it has own ticks, and one that moves takes more. -/
theorem bent_path_takes_at_least_its_ticks_and_more_if_it_moves {q c : Fraction} (light : q * (c * c) = 1) : ∀ (here : Event) {path : List Leg}, WholeLegs c path →
    here.x + ticksOfLegs path ≤ (endOfPath here path).x ∧ ((∃ leg ∈ path, leg.step.y ≠ 0) → here.x + ticksOfLegs path < (endOfPath here path).x)
  | here, [], _ => ⟨by show here.x + (0 : Fraction) ≤ here.x; rw [Fraction.add_zero]; exact OrderedFieldFacts.le_refl, fun ⟨_, among, _⟩ => absurd among List.not_mem_nil⟩
  | here, leg :: rest, whole => by
    have ⟨reached, less⟩ := bent_path_takes_at_least_its_ticks_and_more_if_it_moves light (move here leg.step) (path := rest) fun other among => whole other (List.mem_cons_of_mem _ among)
    have ⟨here_reached, here_less⟩ := straight_run_takes_at_least_its_ticks_and_more_if_it_moves light (whole leg (List.mem_cons_self ..))
    rw [show ticksOfLegs (leg :: rest) = leg.ticks + ticksOfLegs rest from rfl, OrderedFieldFacts.natCast_add]
    simp only [endOfPath]
    simp only [move] at reached less ⊢
    refine ⟨by constructive_linarith, fun ⟨other, among, moved⟩ => ?_⟩
    rcases List.mem_cons.1 among with rfl | among
    · have := here_less moved; constructive_linarith
    · have := less ⟨other, among, moved⟩; constructive_linarith

/-- **A clock that went and came back counts less.** For relativity. Plain words: two clocks part and meet again. One stayed, and one went along any bent path that moved at all. The one that went shows less, though it drew the longer line. All of the difference comes from its legs, and none from its turns. It holds for every clock that meets the assumptions and goes forward, when the one that stayed did so for a whole number of ticks.

*Shape:* more ink, fewer ticks. -/
theorem clock_that_went_and_came_back_counts_less {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (goes_on : 0 < mark tick)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} {path : List Leg} {stayed : Nat} (whole : WholeLegs c path)
    (meet : endOfPath start path = endOfPath start (waitFor stayed)) (moved : ∃ leg ∈ path, leg.step.y ≠ 0) : countAlong mark turn start path < countAlong mark turn start (waitFor stayed) := by
  have home : ∀ (ticks : Nat) (here : Event), (endOfPath here (waitFor ticks)).x = here.x + ticks := fun ticks => by
    induction ticks with
    | zero => exact fun here => (Fraction.add_zero here.x).symm
    | succ ticks before => exact fun here => (before (move here tick)).trans (by simp only [move, tick]; rw [Fraction.natCast_succ]; constructive_ring)
  have fewer := (bent_path_takes_at_least_its_ticks_and_more_if_it_moves light start whole).2 moved
  rw [meet, home] at fewer
  rw [clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start whole,
    clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start (wholeLegs_waitFor c _), ticksOfLegs_waitFor]
  exact OrderedFieldFacts.mul_lt_mul_of_pos_right (by constructive_linarith) goes_on

/-- **When the arrows of two bent paths add, only the difference in ticks shows.** For quantum theory. Plain words: two paths part, bend as they like and meet, and their arrows add, which is quantum theory's own rule, put in here. If the arrow goes only by the clock's count, the square of the sum goes by how many ticks more one of them made. How either path bends doesn't show, nor how sharply. -/
theorem only_difference_in_ticks_shows_for_bent_paths {arrow : List Leg → UnitCircle Fraction} {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} (by_count : GoesOnlyByCount c (countAlong mark turn start) arrow) (waits : AddsWhileWaiting (· * ·) 1 arrow)
    {first second : List Leg} {more : Nat} (whole_first : WholeLegs c first) (whole_second : WholeLegs c second) (ticks_more : ticksOfLegs second = ticksOfLegs first + more) :
    ComplexNumber.squaredNorm ((arrow first).1 + (arrow second).1) = ComplexNumber.squaredNorm (1 + (arrow (waitFor 1)).1 ^ more) := by
  have turned {path : List Leg} (whole : WholeLegs c path) : (arrow path).1 = (arrow (waitFor 1)).1 ^ ticksOfLegs path := by
    rw [mark_that_goes_by_the_count_is_one_mark_for_each_tick light same adds never_less undone by_count waits whole, marksInARow_mul_eq_pow]
  have shared : (arrow first).1 + (arrow second).1 = ComplexNumber.mul (arrow first).1 (1 + (arrow (waitFor 1)).1 ^ more) := by
    rw [turned whole_second, ticks_more, OrderedFieldFacts.pow_add, ← turned whole_first]
    show _ = (arrow first).1 * (1 + (arrow (waitFor 1)).1 ^ more)
    constructive_ring
  rw [shared, ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, (arrow first).2, Fraction.one_mul]

end BentPaths
