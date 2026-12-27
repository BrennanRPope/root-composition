/-
  4.1.7.2 The straight path has the most ticks
  =============================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_2__straight-path-has-most-ticks/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  The picture. Draw a path by its two light readings, one across and one up. Each leg is then the diagonal of a rectangle whose area is its ticks squared, and the rectangles stand corner to corner in the big one, whose area is the straight path's ticks squared. What the bends lose is what the squares don't reach.

  1. `square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs`: the square of the straight path is the square of the bent path's ticks, and for each two legs a loss. It is exact, for any number of legs.
  2. `loss_of_two_legs_goes_by_square_of_area`: the loss of two legs goes by the square of the area they span. So it is never negative (`lossOfTwoLegs_nonneg_and_pos`), and nought only if they go the same way.
  3. `no_path_has_more_ticks_than_the_straight_one` and `path_has_the_ticks_of_the_straight_one_only_if_it_is_straight`: on squares, so the straight path needn't be a whole number of ticks.
  4. For relativity, `clock_on_straight_path_counts_the_most`. For quantum theory, `arrow_of_path_near_the_straight_one_is_near`.

  Known mathematics and physics: the reversed triangle inequality of flat spacetime, and that proper time is greatest on the straight path. It adds no assumption to 4.1.7.1.
-/
import CausalComposition.Topics.Lean_4_1_7_1__BentPaths
import CausalComposition.Topics.Lean_3_3_3_4_33__TimePathsFollowClocks

namespace StraightPathHasMostTicks

open NumberJobs SpeedRuler CausalOrder Moves CircleOp TicksAlongAPath BentPaths

/-! ## The loss of two legs -/

/-- **What two legs lose by not going the same way.** Read each leg by its two light readings. The two corner rectangles between them, one's forward reading times the other's backward one, less twice the product of their ticks. -/
def lossOfTwoLegs (c : Fraction) (first second : Leg) : Fraction :=
  plus c first.step * minus c second.step + plus c second.step * minus c first.step - 2 * (first.ticks * second.ticks)

/-- The losses of each two legs of a path, added up. -/
def lossOfPath (c : Fraction) : List Leg → Fraction
  | [] => 0
  | leg :: rest => (rest.map (lossOfTwoLegs c leg)).sum + lossOfPath c rest

/-- **The path goes straight**: each two of its legs go the same way, so that they span no area. -/
def GoesStraight (path : List Leg) : Prop := path.Pairwise fun first second => signedArea first.step second.step = 0

instance (path : List Leg) : Decidable (GoesStraight path) := inferInstanceAs (Decidable (path.Pairwise _))

/-- What the square of the speed of light is multiplied by to give one is more than nought. -/
theorem pos_of_mul_mul_self_eq_one {q c : Fraction} (light : q * (c * c) = 1) : 0 < q := by
  have square : 0 < c * c := OrderedFieldFacts.mul_self_pos.mpr fun nought => by rw [nought] at light; exact absurd light (by rw [Fraction.zero_mul, Fraction.mul_zero]; decide +kernel)
  exact OrderedFieldFacts.lt_of_not_le fun down => absurd (OrderedFieldFacts.zero_lt_one : (0 : Fraction) < 1) (OrderedFieldFacts.not_lt.2 (light ▸ Fraction.zero_mul (c * c) ▸ (scaled_le_iff square).2 down))

/-- **The loss of two legs goes by the square of the area that they span.** Plain words: the loss, times the loss and four times the product of the ticks, is four times the square of the area (in units where light goes one place in a tick). So a small bend loses very little: half the bend, a quarter of the loss.

*Shape:* the area is the corner between the two legs, and the loss is as good as its square. *Known:* the square of the hyperbolic cosine is one more than the square of the sine. -/
theorem loss_of_two_legs_goes_by_square_of_area {q c : Fraction} (light : q * (c * c) = 1) {first second : Leg} (whole_first : WholeTicks c first.step first.ticks) (whole_second : WholeTicks c second.step second.ticks) :
    lossOfTwoLegs c first second * (lossOfTwoLegs c first second + 4 * (first.ticks * second.ticks)) = 4 * q * (signedArea first.step second.step * signedArea first.step second.step) := by
  have readings (step other : V) : (plus c step * minus c other + plus c other * minus c step) * (plus c step * minus c other + plus c other * minus c step) - 4 * ((plus c step * minus c step) * (plus c other * minus c other)) = 4 * q * (signedArea step other * signedArea step other) := by
    have inverse : q = 1 / (c * c) := by constructive_arith
    have nonzero : c ≠ 0 := by intro nought; subst nought; constructive_arith
    simp only [plus, minus, signedArea]; subst inverse; constructive_arith
  rw [← readings, whole_first.2.2, whole_second.2.2]
  simp only [lossOfTwoLegs]; constructive_ring

/-- **Two legs never gain.** Plain words: the loss of two legs is never negative, and it is more than nought if they go different ways.

*Shape:* the two corner rectangles between the legs are together at least as big as twice the square between them. -/
theorem lossOfTwoLegs_nonneg_and_pos {q c : Fraction} (light : q * (c * c) = 1) {first second : Leg} (whole_first : WholeTicks c first.step first.ticks) (whole_second : WholeTicks c second.step second.ticks) :
    0 ≤ lossOfTwoLegs c first second ∧ (signedArea first.step second.step ≠ 0 → 0 < lossOfTwoLegs c first second) := by
  have goes_first := isFrame_of_wholeTicks light whole_first
  have goes_second := isFrame_of_wholeTicks light whole_second
  have ticks_pos : (0 : Fraction) < first.ticks * second.ticks := OrderedFieldFacts.mul_pos (OrderedFieldFacts.natCast_pos.2 whole_first.1) (OrderedFieldFacts.natCast_pos.2 whole_second.1)
  have with_ticks_pos : 0 < lossOfTwoLegs c first second + 4 * (first.ticks * second.ticks) := by
    have one := OrderedFieldFacts.mul_pos goes_first.forward goes_second.backward
    have two := OrderedFieldFacts.mul_pos goes_second.forward goes_first.backward
    unfold lossOfTwoLegs; constructive_linarith
  have scale := pos_of_mul_mul_self_eq_one light
  have product := loss_of_two_legs_goes_by_square_of_area light whole_first whole_second
  constructor
  · refine OrderedFieldFacts.not_lt.1 fun less => ?_
    have square := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt scale) (OrderedFieldFacts.mul_self_nonneg (signedArea first.step second.step))
    have below := OrderedFieldFacts.mul_lt_mul_of_pos_right less with_ticks_pos
    rw [product, Fraction.zero_mul] at below
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_le_of_lt square (by constructive_linarith))
  · intro apart
    refine OrderedFieldFacts.lt_of_not_le fun low => ?_
    have square := OrderedFieldFacts.mul_pos scale (OrderedFieldFacts.mul_self_pos.mpr apart)
    have below := OrderedFieldFacts.mul_le_mul_of_nonneg_right low (OrderedFieldFacts.le_of_lt with_ticks_pos)
    rw [product, Fraction.zero_mul] at below
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le square (by constructive_linarith))

/-- **The loss is at most the square of the area over the product of the ticks.** Plain words: near the straight path a bend costs next to nothing, since the loss goes by the square of the bend. -/
theorem ticks_multiply_loss_at_most_square_of_area {q c : Fraction} (light : q * (c * c) = 1) {first second : Leg} (whole_first : WholeTicks c first.step first.ticks) (whole_second : WholeTicks c second.step second.ticks) :
    first.ticks * second.ticks * lossOfTwoLegs c first second ≤ q * (signedArea first.step second.step * signedArea first.step second.step) := by
  have product := loss_of_two_legs_goes_by_square_of_area light whole_first whole_second
  have square := OrderedFieldFacts.mul_self_nonneg (lossOfTwoLegs c first second)
  rw [Fraction.left_distrib] at product
  constructive_linarith

/-! ## Any number of legs -/

/-- Where a path ends goes along with where it starts. -/
theorem endOfPath_eq_move (here : Event) (path : List Leg) : endOfPath here path = move here (endOfPath ⟨0, 0⟩ path) := by
  induction path generalizing here with
  | nil => exact Pl.ext (Fraction.add_zero here.x).symm (Fraction.add_zero here.y).symm
  | cons leg rest known =>
    show endOfPath (move here leg.step) rest = move here (endOfPath (move ⟨0, 0⟩ leg.step) rest)
    rw [known, known (move ⟨0, 0⟩ leg.step)]
    exact Pl.ext (by simp only [move]; constructive_ring) (by simp only [move]; constructive_ring)

/-- The light readings add along a path. -/
theorem plus_endOfPath_cons_and_minus_endOfPath_cons (c : Fraction) (leg : Leg) (rest : List Leg) :
    plus c (endOfPath ⟨0, 0⟩ (leg :: rest)) = plus c leg.step + plus c (endOfPath ⟨0, 0⟩ rest) ∧ minus c (endOfPath ⟨0, 0⟩ (leg :: rest)) = minus c leg.step + minus c (endOfPath ⟨0, 0⟩ rest) := by
  rw [show endOfPath ⟨0, 0⟩ (leg :: rest) = endOfPath (move ⟨0, 0⟩ leg.step) rest from rfl, endOfPath_eq_move]
  have over (place : Fraction) : place / c = place * c⁻¹ := rfl
  simp only [plus, minus, move, over]
  exact ⟨by constructive_ring, by constructive_ring⟩

/-- What a leg loses against each leg of a path, added up, is what it loses against the path's end and ticks. -/
theorem sum_lossOfTwoLegs (c : Fraction) (leg : Leg) (path : List Leg) :
    (path.map (lossOfTwoLegs c leg)).sum = plus c leg.step * minus c (endOfPath ⟨0, 0⟩ path) + plus c (endOfPath ⟨0, 0⟩ path) * minus c leg.step - 2 * (leg.ticks * ticksOfLegs path) := by
  induction path with
  | nil =>
    show (0 : Fraction) = plus c leg.step * minus c ⟨0, 0⟩ + plus c ⟨0, 0⟩ * minus c leg.step - 2 * (leg.ticks * (0 : Fraction))
    rw [(plus_eq_and_minus_eq c 0).1, (plus_eq_and_minus_eq c 0).2]; constructive_ring
  | cons next rest known =>
    rw [List.map_cons, List.sum_cons, known, (plus_endOfPath_cons_and_minus_endOfPath_cons c next rest).1, (plus_endOfPath_cons_and_minus_endOfPath_cons c next rest).2, show ticksOfLegs (next :: rest) = next.ticks + ticksOfLegs rest from rfl, OrderedFieldFacts.natCast_add]
    simp only [lossOfTwoLegs]; constructive_ring

/-- **The square of the straight path is the square of the bent path's ticks, and for each two legs a loss.** Plain words: take any path of straight legs, each of whole ticks. Read where it ends by the two light readings and multiply them. That is the square of the ticks along the straight path to the same end. It comes out as the square of the bent path's ticks, and on top of it what each two of the legs lose by not going the same way. Nothing else.

*Shape:* rectangles corner to corner in a big one. The readings add along the path, so the sides add up. The big area is the small ones and the corners between each two.

*Formally:* (Σuᵢ)·(Σvᵢ) = (Σnᵢ)² + Σ_{i<j} (uᵢvⱼ + uⱼvᵢ − 2nᵢnⱼ), when uᵢvᵢ = nᵢ². -/
theorem square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs {c : Fraction} : ∀ {path : List Leg}, WholeLegs c path →
    plus c (endOfPath ⟨0, 0⟩ path) * minus c (endOfPath ⟨0, 0⟩ path) = (ticksOfLegs path : Fraction) * ticksOfLegs path + lossOfPath c path
  | [], _ => by
    show plus c ⟨0, 0⟩ * minus c ⟨0, 0⟩ = (0 : Fraction) * 0 + 0
    rw [(plus_eq_and_minus_eq c 0).1, (plus_eq_and_minus_eq c 0).2]; constructive_ring
  | leg :: rest, whole => by
    have others : WholeLegs c rest := fun other among => whole other (List.mem_cons_of_mem _ among)
    have before := square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs others
    have between := sum_lossOfTwoLegs c leg rest
    rw [(plus_endOfPath_cons_and_minus_endOfPath_cons c leg rest).1, (plus_endOfPath_cons_and_minus_endOfPath_cons c leg rest).2, show ticksOfLegs (leg :: rest) = leg.ticks + ticksOfLegs rest from rfl, OrderedFieldFacts.natCast_add]
    simp only [lossOfPath]
    have own := (whole leg (List.mem_cons_self ..)).2.2
    constructive_linarith

/-- A path of whole ticks has a loss that is not negative, and nought just when it goes straight. -/
theorem lossOfPath_nonneg_and_eq_zero_iff_goesStraight {q c : Fraction} (light : q * (c * c) = 1) : ∀ {path : List Leg}, WholeLegs c path → 0 ≤ lossOfPath c path ∧ (lossOfPath c path = 0 ↔ GoesStraight path)
  | [], _ => ⟨OrderedFieldFacts.le_refl, fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | leg :: rest, whole => by
    have ⟨others_nonneg, others_straight⟩ := lossOfPath_nonneg_and_eq_zero_iff_goesStraight light (path := rest) fun other among => whole other (List.mem_cons_of_mem _ among)
    have each (other : Leg) (among : other ∈ rest) := lossOfTwoLegs_nonneg_and_pos light (whole leg (List.mem_cons_self ..)) (whole other (List.mem_cons_of_mem _ among))
    have none (other : Leg) (among : other ∈ rest) (level : signedArea leg.step other.step = 0) : lossOfTwoLegs c leg other = 0 := by
      have product := ticks_multiply_loss_at_most_square_of_area light (whole leg (List.mem_cons_self ..)) (whole other (List.mem_cons_of_mem _ among))
      rw [level] at product
      have counted : (0 : Fraction) < leg.ticks * other.ticks := OrderedFieldFacts.mul_pos (OrderedFieldFacts.natCast_pos.2 (whole leg (List.mem_cons_self ..)).1) (OrderedFieldFacts.natCast_pos.2 (whole other (List.mem_cons_of_mem _ among)).1)
      refine Std.IsPartialOrder.le_antisymm _ _ (OrderedFieldFacts.not_lt.1 fun more => ?_) (each other among).1
      exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le (OrderedFieldFacts.mul_pos counted more) (by constructive_linarith))
    have first_nonneg : ∀ {legs : List Leg}, (∀ other ∈ legs, other ∈ rest) → 0 ≤ (legs.map (lossOfTwoLegs c leg)).sum ∧ ((legs.map (lossOfTwoLegs c leg)).sum = 0 ↔ ∀ other ∈ legs, signedArea leg.step other.step = 0) := fun {legs} => by
      induction legs with
      | nil => exact fun _ => ⟨OrderedFieldFacts.le_refl, fun _ _ among => absurd among List.not_mem_nil, fun _ => rfl⟩
      | cons next more known =>
        intro inside
        have ⟨more_nonneg, more_straight⟩ := known fun other among => inside other (List.mem_cons_of_mem _ among)
        have next_in := inside next (List.mem_cons_self ..)
        have next_nonneg := (each next next_in).1
        rw [List.map_cons, List.sum_cons]
        refine ⟨by constructive_linarith, fun nought => ?_, fun level => ?_⟩
        · have next_nought : lossOfTwoLegs c leg next = 0 := by constructive_linarith
          have more_nought : (more.map (lossOfTwoLegs c leg)).sum = 0 := by constructive_linarith
          intro other among
          rcases List.mem_cons.1 among with rfl | among
          · exact if level : signedArea leg.step other.step = 0 then level else absurd next_nought (OrderedFieldFacts.ne_of_gt ((each other next_in).2 level))
          · exact more_straight.1 more_nought other among
        · rw [none next next_in (level next (List.mem_cons_self ..)), more_straight.2 fun other among => level other (List.mem_cons_of_mem _ among)]; exact Fraction.add_zero 0
    have ⟨sum_nonneg, sum_straight⟩ := first_nonneg (legs := rest) fun _ among => among
    simp only [lossOfPath]
    refine ⟨by constructive_linarith, fun nought => ?_, fun straight => ?_⟩
    · exact List.Pairwise.cons (sum_straight.1 (by constructive_linarith)) (others_straight.1 (by constructive_linarith))
    · have ⟨level, rest_straight⟩ := List.pairwise_cons.1 straight
      rw [sum_straight.2 level, others_straight.2 rest_straight]; exact Fraction.add_zero 0

/-- **No path has more ticks than the straight one.** Plain words: take a path of straight legs, each of whole ticks. The square of its ticks is at most the square of the straight path to the same end. It is said of squares, so the straight path needn't be a whole number of ticks.

*Shape:* the little squares, put corner to corner, stay inside the big rectangle. *Known:* the reversed triangle inequality of flat spacetime. -/
theorem no_path_has_more_ticks_than_the_straight_one {q c : Fraction} (light : q * (c * c) = 1) {path : List Leg} (whole : WholeLegs c path) :
    (ticksOfLegs path : Fraction) * ticksOfLegs path ≤ plus c (endOfPath ⟨0, 0⟩ path) * minus c (endOfPath ⟨0, 0⟩ path) := by
  have loss := (lossOfPath_nonneg_and_eq_zero_iff_goesStraight light whole).1
  rw [square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs whole]; constructive_linarith

/-- **A path has the ticks of the straight one only if it is straight.** Any bend at all, anywhere, loses some. -/
theorem path_has_the_ticks_of_the_straight_one_only_if_it_is_straight {q c : Fraction} (light : q * (c * c) = 1) {path : List Leg} (whole : WholeLegs c path) :
    (ticksOfLegs path : Fraction) * ticksOfLegs path = plus c (endOfPath ⟨0, 0⟩ path) * minus c (endOfPath ⟨0, 0⟩ path) ↔ GoesStraight path := by
  rw [square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs whole, ← (lossOfPath_nonneg_and_eq_zero_iff_goesStraight light whole).2]
  exact ⟨fun equal => by constructive_linarith, fun nought => by rw [nought, Fraction.add_zero]⟩

/-! ## One result for each side -/

/-- **The lost ticks.** Plain words: let the straight path take whole ticks too. Then the ticks that a bent path is short of it, times the ticks of both together, are its loss. So with a loss that goes by the square of the bend, the lost ticks do too. -/
theorem lost_ticks_multiply_ticks_of_both_equal_loss {c : Fraction} {path : List Leg} {direct : Leg} (whole : WholeLegs c path) (whole_direct : WholeTicks c direct.step direct.ticks) (same_end : endOfPath ⟨0, 0⟩ path = direct.step) :
    ((direct.ticks : Fraction) - ticksOfLegs path) * (direct.ticks + ticksOfLegs path) = lossOfPath c path := by
  have square := square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs whole
  rw [same_end, whole_direct.2.2] at square
  constructive_linarith

/-- The ticks of a path are at most those of the straight path to the same end, and fewer if it bends. -/
theorem ticksOfLegs_le_and_lt {q c : Fraction} (light : q * (c * c) = 1) {path : List Leg} {direct : Leg} (whole : WholeLegs c path) (whole_direct : WholeTicks c direct.step direct.ticks) (same_end : endOfPath ⟨0, 0⟩ path = direct.step) :
    ticksOfLegs path ≤ direct.ticks ∧ (¬ GoesStraight path → ticksOfLegs path < direct.ticks) := by
  have at_most : ticksOfLegs path ≤ direct.ticks := (OrderedFieldFacts.natCast_le_natCast (α := Fraction)).1 (Moves.Roots.le_of_sq_le OrderedFieldFacts.natCast_nonneg (by
    rw [← whole_direct.2.2, ← same_end]; exact no_path_has_more_ticks_than_the_straight_one light whole))
  refine ⟨at_most, fun bends => Nat.lt_of_le_of_ne at_most fun equal => bends ((path_has_the_ticks_of_the_straight_one_only_if_it_is_straight light whole).1 ?_)⟩
  rw [same_end, whole_direct.2.2, equal]

/-- **A clock on the straight path counts the most.** For relativity. Plain words: between two events, compare a clock that goes straight with one that goes along any path with bends. The straight one counts at least as much, and more if the other bends at all. So a clock left alone, which goes straight, is on the path where the ticks are most. It holds for every clock that goes forward and meets the assumptions of 4.1.7.1, when the straight path takes whole ticks.

*Shape:* the straight path fills the big rectangle, and the bent one leaves corners over. -/
theorem clock_on_straight_path_counts_the_most {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (goes_on : 0 < mark tick)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} {path : List Leg} {direct : Leg} (whole : WholeLegs c path) (whole_direct : WholeTicks c direct.step direct.ticks) (meet : endOfPath start path = endOfPath start [direct]) :
    countAlong mark turn start path ≤ countAlong mark turn start [direct] ∧ (¬ GoesStraight path → countAlong mark turn start path < countAlong mark turn start [direct]) := by
  have same_end : endOfPath ⟨0, 0⟩ path = direct.step := by
    rw [endOfPath_eq_move start path] at meet
    have time := congrArg Pl.x meet; have place := congrArg Pl.y meet
    simp only [endOfPath, move] at time place
    exact Pl.ext (by constructive_linarith) (by constructive_linarith)
  have ⟨at_most, fewer⟩ := ticksOfLegs_le_and_lt light whole whole_direct same_end
  have whole_one : WholeLegs c [direct] := fun leg among => by rw [List.mem_singleton.1 among]; exact whole_direct
  rw [clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start whole, clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick light same adds never_less undone start whole_one]
  exact ⟨OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast.2 at_most) (OrderedFieldFacts.le_of_lt goes_on), fun bends => OrderedFieldFacts.mul_lt_mul_of_pos_right (OrderedFieldFacts.natCast_lt_natCast.2 (fewer bends)) goes_on⟩

/-- **Near the straight path, arrows agree.** For quantum theory. Plain words: let an arrow go only by its clock's count, and let one tick move it by at most `size`. Compare the straight path with a bent one to the same end. Twice the ticks of the bent one, times how far apart the two arrows point, is at most the bent path's loss times that size. The loss goes by the square of the bend. Both paths are whole ticks long, so a bent one is at least one tick short. So its arrow nearly agrees with the straight one's when one tick turns an arrow a little and few ticks are lost, and such arrows add up.

*Shape:* the count is flat at its highest point. *Known:* the stationary phase of paths near the classical one. -/
theorem arrow_of_path_near_the_straight_one_is_near {arrow : List Leg → UnitCircle Fraction} {mark : V → Fraction} {turn : Event → V → V → Fraction} {q c size : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    (never_less : NoTurnTakesTicksAway c turn) (undone : UndoneTurnLeavesNothing c turn) {start : Event} (by_count : GoesOnlyByCount c (countAlong mark turn start) arrow) (waits : AddsWhileWaiting (· * ·) 1 arrow)
    (size_nonneg : 0 ≤ size) (one_tick_small : ComplexNumber.squaredNorm ((arrow (waitFor 1)).1 - 1) ≤ size * size)
    {path : List Leg} {direct : Leg} (whole : WholeLegs c path) (whole_direct : WholeTicks c direct.step direct.ticks) (same_end : endOfPath ⟨0, 0⟩ path = direct.step) :
    (2 * (ticksOfLegs path : Fraction)) * (2 * ticksOfLegs path) * ComplexNumber.squaredNorm ((arrow [direct]).1 - (arrow path).1) ≤ (lossOfPath c path * size) * (lossOfPath c path * size) := by
  let marks := TimePathsFollowClocks.marksOfTurn (arrow (waitFor 1)).1 (arrow (waitFor 1)).2 size size_nonneg one_tick_small
  have turned {road : List Leg} (whole_road : WholeLegs c road) : (arrow road).1 = marks.turn (ticksOfLegs road) := by
    rw [mark_that_goes_by_the_count_is_one_mark_for_each_tick light same adds never_less undone by_count waits whole_road, marksInARow_mul_eq_pow]
    show _ = (arrow (waitFor 1)).1 ^ ((ticksOfLegs road : Nat) : Int).toNat * ComplexNumber.conjugate (arrow (waitFor 1)).1 ^ (-((ticksOfLegs road : Nat) : Int)).toNat
    rw [Int.toNat_natCast, Int.toNat_neg_natCast, Lean.Grind.Semiring.pow_zero]; constructive_ring
  have whole_one : WholeLegs c [direct] := fun leg among => by rw [List.mem_singleton.1 among]; exact whole_direct
  have at_most : (ticksOfLegs path : Fraction) ≤ direct.ticks := OrderedFieldFacts.natCast_le_natCast.2 (ticksOfLegs_le_and_lt light whole whole_direct same_end).1
  have difference : (((ticksOfLegs [direct] : Int) - (ticksOfLegs path : Int) : Int) : Fraction) = (ticksOfLegs [direct] : Fraction) - ticksOfLegs path := by
    have joined := OrderedFieldFacts.intCast_add (α := Fraction) ((ticksOfLegs [direct] : Int) - ticksOfLegs path) (ticksOfLegs path)
    rw [show (ticksOfLegs [direct] : Int) - ticksOfLegs path + ticksOfLegs path = ticksOfLegs [direct] by constructive_ring, OrderedFieldFacts.intCast_natCast, OrderedFieldFacts.intCast_natCast] at joined
    constructive_linarith
  have apart := marks.squaredNorm_turn_sub_turn_le (ticksOfLegs [direct]) (ticksOfLegs path)
  rw [← turned whole_one, ← turned whole, difference, show ticksOfLegs [direct] = direct.ticks from rfl] at apart
  have loss := lost_ticks_multiply_ticks_of_both_equal_loss whole whole_direct same_end
  have counted : (0 : Fraction) ≤ ticksOfLegs path := OrderedFieldFacts.natCast_nonneg
  have lost : (0 : Fraction) ≤ direct.ticks - ticksOfLegs path := by constructive_linarith
  have short : 2 * (ticksOfLegs path : Fraction) * (direct.ticks - ticksOfLegs path) ≤ lossOfPath c path := by
    have more := OrderedFieldFacts.mul_nonneg lost lost
    rw [← loss]; constructive_linarith
  have twice : (0 : Fraction) ≤ 2 * ticksOfLegs path * (direct.ticks - ticksOfLegs path) * size := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) lost) size_nonneg
  have sized := OrderedFieldFacts.mul_le_mul_of_nonneg_right short size_nonneg
  have scaled := OrderedFieldFacts.mul_le_mul_of_nonneg_left apart (OrderedFieldFacts.mul_self_nonneg (2 * (ticksOfLegs path : Fraction)))
  have squares := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left sized twice) (OrderedFieldFacts.mul_le_mul_of_nonneg_right sized (OrderedFieldFacts.le_trans twice sized))
  refine OrderedFieldFacts.le_trans scaled (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq ?_) squares)
  show _ * ((((direct.ticks : Fraction) - ticksOfLegs path) * size) * ((direct.ticks - ticksOfLegs path) * size)) = _
  constructive_ring

end StraightPathHasMostTicks
