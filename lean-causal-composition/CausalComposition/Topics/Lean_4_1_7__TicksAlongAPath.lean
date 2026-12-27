/-
  4.1.7 The ticks along a path: a straight run
  =============================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  The picture. Two people with step counters part. A path counts too, and a *tick* is one step of its own count. A path may also carry a mark: a number, as a clock does, or a turn, as the arrow of quantum theory does.

  1. `straight_run_carries_one_equal_mark_for_each_tick`: along a straight run of n own ticks the mark is one fixed mark, n times over. One statement for numbers and for turns. `clock_of_straight_run_equal_ticks_times_one_tick` and `arrow_of_straight_run_equal_power_of_one_tick` read it for each.
  2. What goes in, each named and each in the statement:
     `WholeTicks`: legs come in whole ticks, read off the two light readings of the step.
     `SameForEveryObserver`: every observer reads the same mark.
     `AddsAtRest`: at rest, one tick more adds the mark of one tick, and nought ticks carry nothing.
  3. Each is needed. `time_of_observer_adds_and_is_not_same_for_every_observer`, `size_of_step_is_same_for_every_observer_and_does_not_add`, and for turns `whole_ticks_leave_half_tick_of_turn_open`. A clock that adds over every fraction of a tick, and not over whole ticks only, is settled on every fraction: `clock_settles_every_fraction_of_tick`.
  4. Nothing says how big the mark of one tick is: `every_mark_is_carried_by_some_rule`.
  5. For relativity, for a clock that goes forward, `clock_that_moved_counts_less_than_clock_at_rest`. For quantum theory, `only_difference_in_ticks_shows_when_two_arrows_add`.

  Known physics: proper time, and the phase of a path as mass times proper time (de Broglie 1924). Bent paths aren't here yet, and neither is anything that says which process ticks.
-/
import CausalComposition.Topics.Lean_4_1_6__CausalOrder
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots

namespace TicksAlongAPath

open NumberJobs SpeedRuler CausalOrder Moves CircleOp

/-- **Whole ticks.** Plain words: read where a step ends by the two sides of the light cone. If the two readings multiply to n times n, and the step goes forward in time, the step is n own ticks long. An observer who rides along would say that n of their own time units went by. Formally: x > 0 and (x + y/c)·(x − y/c) = n², with n > 0. That legs come in whole ticks is an assumption, made wherever this is asked for. -/
def WholeTicks (c : Fraction) (step : V) (ticks : Nat) : Prop :=
  0 < ticks ∧ 0 < step.x ∧ plus c step * minus c step = (ticks : Fraction) * ticks

instance (c : Fraction) (step : V) (ticks : Nat) : Decidable (WholeTicks c step ticks) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Every observer reads the same mark.** Plain words: tell the step to someone who moves past at a steady speed, slower than light and in the same units. They read the same mark off it. It is asked for observers whose speed is a fraction, which is all that the proof needs. This asks more than own motion (axiom 2c), which says that no observer is singled out and not that a mark looks alike to all. -/
def SameForEveryObserver {M : Type} (q c : Fraction) (mark : V → M) : Prop :=
  ∀ step frame, IsFrame c frame → psize 0 q frame = 1 → mark (pmul 0 q step frame) = mark step

/-- **The mark adds at rest.** Plain words: a path that stays where it is carries nothing at the start, and each tick more puts one tick's mark on. `join` says how marks are put together: a sum for a clock, one turn after another for an arrow. Nothing is asked of a path that moves. -/
def AddsAtRest {M : Type} (join : M → M → M) (nothing : M) (mark : V → M) : Prop :=
  mark ⟨0, 0⟩ = nothing ∧ ∀ ticks : Nat, mark ⟨((ticks + 1 : Nat) : Fraction), 0⟩ = join (mark ⟨(ticks : Fraction), 0⟩) (mark tick)

/-- The same mark put on again and again, starting from nothing. Elsewhere: the n-fold power (or multiple) of a mark; core Lean's `Nat.repeat` with the joining as its function. -/
def marksInARow {M : Type} (join : M → M → M) (nothing one : M) : Nat → M
  | 0 => nothing
  | ticks + 1 => join (marksInARow join nothing one ticks) one

/-- A path that stays where it is carries its one mark once for each tick. -/
theorem eq_marksInARow_of_addsAtRest {M : Type} {join : M → M → M} {nothing : M} {mark : V → M} (adds : AddsAtRest join nothing mark) : ∀ ticks : Nat, mark ⟨(ticks : Fraction), 0⟩ = marksInARow join nothing (mark tick) ticks
  | 0 => adds.1
  | ticks + 1 => by rw [adds.2, eq_marksInARow_of_addsAtRest adds ticks]; rfl

/-- The product of the two light readings of a wait of time r is r·r. -/
theorem psize_eq_mul_self (q r : Fraction) : psize 0 q ⟨r, 0⟩ = r * r := by simp only [psize]; constructive_ring

/-- **A step slower than light is a wait, seen by someone else.** Plain words: if a step goes forward in time and its two light readings multiply to r·r, there is an observer for whom it is staying in one place for a time r. -/
theorem exists_isFrame_of_plus_mul_minus_eq_mul_self {q c r : Fraction} (light : q * (c * c) = 1) (positive : 0 < r) {step : V} (forward : 0 < step.x) (readings : plus c step * minus c step = r * r) : ∃ frame, IsFrame c frame ∧ psize 0 q frame = 1 ∧ pmul 0 q ⟨r, 0⟩ frame = step := by
  have nonzero : r ≠ 0 := OrderedFieldFacts.ne_of_gt positive
  let frame : V := ⟨step.x / r, step.y / r⟩
  have back : pmul 0 q ⟨r, 0⟩ frame = step := by
    rw [clock_line]
    exact Pl.ext ((Fraction.mul_comm _ _).trans (OrderedFieldFacts.div_mul_cancel nonzero)) ((Fraction.mul_comm _ _).trans (OrderedFieldFacts.div_mul_cancel nonzero))
  have size : psize 0 q frame = 1 := by
    have product := psize_mul 0 q (⟨r, 0⟩ : V) frame
    rw [back, size_is_walls q c light, readings] at product
    rw [psize_eq_mul_self] at product
    exact (OrderedFieldFacts.mul_left_cancel_of_ne_zero (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos positive positive)) ((Fraction.mul_one _).trans product)).symm
  have ahead : 0 < frame.x := by show 0 < step.x * r⁻¹; exact OrderedFieldFacts.mul_pos forward (OrderedFieldFacts.inv_pos_of_pos positive)
  exact ⟨frame, (isFrame_iff_slower_than_light q c light frame).2 ⟨ahead, (below_light_iff q c light frame (OrderedFieldFacts.ne_of_gt ahead)).2 (size ▸ OrderedFieldFacts.zero_lt_one)⟩, size, back⟩

/-- **A straight run of n own ticks carries one fixed mark, n times over.** Plain words: let a mark look the same to every observer, and let it add tick by tick for a path that stays where it is. Then along any straight run, however fast, the mark is the mark of one tick, put on once for each own tick. How the marks are put together is left open, so this is one statement for a clock, whose marks are numbers that add, and for the arrow of quantum theory, whose marks are turns done one after another.

*Shape:* the ends of all straight runs of n ticks lie on one curve, where the two light readings multiply to n·n. One mark belongs to the whole curve, and the point straight above the start says which.

*Formally:* if x > 0 and (x + y/c)·(x − y/c) = n² with n > 0, then mark(x, y) is `one` joined to `nothing` n times, with one = mark(1, 0). *Known:* proper time, and the phase along a path as a multiple of it. -/
theorem straight_run_carries_one_equal_mark_for_each_tick {M : Type} {join : M → M → M} {nothing : M} {mark : V → M} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest join nothing mark)
    {step : V} {ticks : Nat} (whole : WholeTicks c step ticks) : mark step = marksInARow join nothing (mark tick) ticks := by
  have ⟨frame, is_frame, size, back⟩ := exists_isFrame_of_plus_mul_minus_eq_mul_self light (OrderedFieldFacts.natCast_pos.2 whole.1) whole.2.1 whole.2.2
  rw [← back, same _ frame is_frame size, eq_marksInARow_of_addsAtRest adds]

/-! ## Read for a clock, and for an arrow -/

/-- One number put on n times is n times that number. -/
theorem marksInARow_add_eq_mul (one : Fraction) : ∀ ticks : Nat, marksInARow (· + ·) 0 one ticks = (ticks : Fraction) * one
  | 0 => (Fraction.zero_mul _).symm
  | ticks + 1 => by rw [Fraction.natCast_succ, Fraction.right_distrib, Fraction.one_mul, ← marksInARow_add_eq_mul one ticks]; rfl

/-- One turn done n times is its n-th power. -/
theorem marksInARow_mul_eq_pow (one : UnitCircle Fraction) : ∀ ticks : Nat, (marksInARow (· * ·) 1 one ticks).1 = one.1 ^ ticks
  | 0 => rfl
  | ticks + 1 => by show (marksInARow (· * ·) 1 one ticks).1 * one.1 = _; rw [marksInARow_mul_eq_pow one ticks]; rfl

/-- **The clock.** Marks that are numbers and add: along a straight run of n own ticks a clock goes on by n times what it goes on in one tick. -/
theorem clock_of_straight_run_equal_ticks_times_one_tick {mark : V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark)
    {step : V} {ticks : Nat} (whole : WholeTicks c step ticks) : mark step = (ticks : Fraction) * mark tick := by
  rw [straight_run_carries_one_equal_mark_for_each_tick light same adds whole, marksInARow_add_eq_mul]

/-- **The arrow.** Marks that are turns, done one after another: along a straight run of n own ticks the arrow has made the turn of one tick n times. The turns here have parts that are fractions. -/
theorem arrow_of_straight_run_equal_power_of_one_tick {mark : V → UnitCircle Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· * ·) 1 mark)
    {step : V} {ticks : Nat} (whole : WholeTicks c step ticks) : (mark step).1 = (mark tick).1 ^ ticks := by
  rw [straight_run_carries_one_equal_mark_for_each_tick light same adds whole, marksInARow_mul_eq_pow]

/-! ## What the assumptions do -/

/-- The whole number at most `bound` whose square is the given fraction, or 0 if there is none. Found by trying them from the top down. -/
def wholeRootUpTo (square : Fraction) : Nat → Nat
  | 0 => 0
  | bound + 1 => if ((bound + 1 : Nat) : Fraction) * (bound + 1 : Nat) = square then bound + 1 else wholeRootUpTo square bound

/-- The search finds n for n·n, if it starts high enough. -/
theorem wholeRootUpTo_mul_self (root : Nat) : ∀ bound : Nat, root ≤ bound → wholeRootUpTo ((root : Fraction) * root) bound = root
  | 0, small => (Nat.le_zero.1 small).symm
  | bound + 1, small => by
    unfold wholeRootUpTo
    split
    · next squares =>
      rw [← OrderedFieldFacts.natCast_mul, ← OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_inj] at squares
      exact (Nat.lt_or_ge root (bound + 1)).elim (fun below => absurd squares (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left root (Nat.le_of_lt below)) (Nat.mul_lt_mul_of_pos_right below (Nat.succ_pos bound))))) (Nat.le_antisymm · small)
    · next other => exact wholeRootUpTo_mul_self root bound (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne small fun equal => other (by rw [equal])))

/-- The whole number whose square a fraction is, or 0 if there is none. -/
def wholeRoot (square : Fraction) : Nat := wholeRootUpTo square (Fraction.ceilNat square)

/-- The whole root of n·n is n. -/
theorem wholeRoot_mul_self (root : Nat) : wholeRoot ((root : Fraction) * root) = root :=
  wholeRootUpTo_mul_self root _ (Nat.le_trans (Nat.le_mul_self root) ((OrderedFieldFacts.natCast_le_natCast (α := Fraction)).1 (by rw [OrderedFieldFacts.natCast_mul]; exact OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _)))

/-- The rule that puts one given mark on for each tick, `parts` ticks to the unit of time. -/
def ruleOfOneMark {M : Type} (q : Fraction) (parts : Nat) (join : M → M → M) (nothing one : M) (step : V) : M :=
  marksInARow join nothing one (wholeRoot (((parts : Fraction) * parts) * psize 0 q step))

/-- Every observer reads the same mark off that rule. -/
theorem sameForEveryObserver_ruleOfOneMark {M : Type} (q c : Fraction) (parts : Nat) (join : M → M → M) (nothing one : M) : SameForEveryObserver q c (ruleOfOneMark q parts join nothing one) := fun step frame _ size => by
  unfold ruleOfOneMark; rw [interval_kept 0 q frame step size]

/-- What that rule puts on a path that stays where it is. -/
theorem ruleOfOneMark_eq_marksInARow {M : Type} (q : Fraction) (parts : Nat) (join : M → M → M) (nothing one : M) (ticks : Nat) : ruleOfOneMark q parts join nothing one ⟨(ticks : Fraction), 0⟩ = marksInARow join nothing one (parts * ticks) := by
  have size : ((parts : Fraction) * parts) * psize 0 q ⟨(ticks : Fraction), 0⟩ = ((parts * ticks : Nat) : Fraction) * ((parts * ticks : Nat) : Fraction) := by
    rw [OrderedFieldFacts.natCast_mul, psize_eq_mul_self]; constructive_ring
  unfold ruleOfOneMark; rw [size, wholeRoot_mul_self]

/-- **Any mark will do for one tick.** Plain words: choose the mark of one tick as you like. Some rule carries it, looks the same to every observer and adds at rest. So the assumptions hold together, and they don't say how fast a clock goes or how far an arrow turns in a tick. That is put in. -/
theorem every_mark_is_carried_by_some_rule {M : Type} (q c : Fraction) {join : M → M → M} {nothing one : M} (joined_to_nothing : join nothing one = one) : ∃ mark : V → M, SameForEveryObserver q c mark ∧ AddsAtRest join nothing mark ∧ mark tick = one := by
  have at_rest (ticks : Nat) : ruleOfOneMark q 1 join nothing one ⟨(ticks : Fraction), 0⟩ = marksInARow join nothing one ticks := by rw [ruleOfOneMark_eq_marksInARow, Nat.one_mul]
  have of_one : ruleOfOneMark q 1 join nothing one tick = one := (at_rest 1).trans joined_to_nothing
  exact ⟨_, sameForEveryObserver_ruleOfOneMark q c 1 join nothing one, ⟨at_rest 0, fun ticks => by rw [at_rest, at_rest, of_one]; rfl⟩, of_one⟩

/-- **An observer's own time adds, and isn't a mark that all agree on.** Plain words: how long a step takes me adds up at rest. But someone at three fifths of light speed says that my one tick took them five quarters. And at that speed five of my time units are four ticks, and still count five. So "every observer reads the same" can't be left out. -/
theorem time_of_observer_adds_and_is_not_same_for_every_observer : AddsAtRest (· + ·) 0 (fun step : V => step.x) ∧ ¬ SameForEveryObserver 1 1 (fun step : V => step.x) ∧
    WholeTicks 1 ⟨5, 3⟩ 4 ∧ (5 : Fraction) ≠ marksInARow (· + ·) 0 1 4 := by
  refine ⟨⟨rfl, Fraction.natCast_succ⟩, fun same => ?_, by decide +kernel, by decide +kernel⟩
  have read := same tick ⟨5 / 4, 3 / 4⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  exact absurd read (by decide +kernel)

/-- **The square of the ticks looks the same to all, and doesn't add.** Plain words: the product of the two light readings is the same for every observer. After two ticks it is four and not two. So "it adds at rest" can't be left out. -/
theorem size_of_step_is_same_for_every_observer_and_does_not_add (q c : Fraction) : SameForEveryObserver q c (psize 0 q) ∧ ¬ AddsAtRest (· + ·) 0 (psize 0 q) := by
  refine ⟨fun step frame _ size => interval_kept 0 q frame step size, fun adds => ?_⟩
  have two := adds.2 1
  simp only [tick, psize_eq_mul_self] at two
  exact absurd two (by decide +kernel)

/-- **For turns, whole ticks don't settle half a tick.** Plain words: say that one tick turns the arrow half way round. Then half a tick could be a quarter turn to the left or to the right, and two rules that do one and the other agree on every run of whole ticks. So adding over whole ticks leaves half a tick open. That holds for a clock too. For numbers, adding over every fraction closes it (`clock_settles_every_fraction_of_tick`). -/
theorem whole_ticks_leave_half_tick_of_turn_open {q c : Fraction} (light : q * (c * c) = 1) : ∃ left right : V → UnitCircle Fraction, (SameForEveryObserver q c left ∧ AddsAtRest (· * ·) 1 left) ∧ (SameForEveryObserver q c right ∧ AddsAtRest (· * ·) 1 right) ∧
    (∀ step ticks, WholeTicks c step ticks → left step = right step) ∧ left ⟨1 / 2, 0⟩ ≠ right ⟨1 / 2, 0⟩ := by
  have rule (quarter : UnitCircle Fraction) : SameForEveryObserver q c (ruleOfOneMark q 2 (· * ·) 1 quarter) ∧ AddsAtRest (· * ·) 1 (ruleOfOneMark q 2 (· * ·) 1 quarter) ∧ ruleOfOneMark q 2 (· * ·) 1 quarter tick = quarter * quarter := by
    have at_rest := ruleOfOneMark_eq_marksInARow q 2 (· * ·) 1 quarter
    have of_one : ruleOfOneMark q 2 (· * ·) 1 quarter tick = quarter * quarter := (at_rest 1).trans (congrArg (· * quarter) (UnitCircle.one_mul quarter))
    exact ⟨sameForEveryObserver_ruleOfOneMark q c 2 _ _ _, ⟨at_rest 0, fun ticks => by rw [at_rest, at_rest, of_one]; exact UnitCircle.mul_assoc _ _ _⟩, of_one⟩
  have ⟨same, adds, one⟩ := rule UnitCircle.quarterTurn
  have ⟨same', adds', one'⟩ := rule UnitCircle.quarterTurn⁻¹
  refine ⟨_, _, ⟨same, adds⟩, ⟨same', adds'⟩, fun step ticks whole => ?_, fun equal => ?_⟩
  · rw [straight_run_carries_one_equal_mark_for_each_tick light same adds whole, straight_run_carries_one_equal_mark_for_each_tick light same' adds' whole, one, one']
    exact congrArg (marksInARow _ _ · ticks) (UnitCircle.ext (by decide +kernel))
  · have half (quarter : UnitCircle Fraction) : ruleOfOneMark q 2 (· * ·) 1 quarter ⟨1 / 2, 0⟩ = quarter := by
      have size : (((2 : Nat) : Fraction) * (2 : Nat)) * psize 0 q ⟨1 / 2, 0⟩ = ((1 : Nat) : Fraction) * (1 : Nat) := by
        rw [psize_eq_mul_self]; decide +kernel
      unfold ruleOfOneMark; rw [size, wholeRoot_mul_self]; exact UnitCircle.one_mul quarter
    rw [half, half] at equal
    exact absurd (congrArg (fun turn => turn.1.im) equal) (by decide +kernel)

/-- **For a clock, any fraction of a tick is settled.** Plain words: if a mark is a number and adds over any stretches of time at rest, and not over whole ticks only, then a straight run of r ticks carries r times the mark of one tick, for every fraction r. -/
theorem clock_settles_every_fraction_of_tick {mark : V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : ∀ a b : Fraction, mark ⟨a + b, 0⟩ = mark ⟨a, 0⟩ + mark ⟨b, 0⟩)
    {step : V} {r : Fraction} (positive : 0 < r) (forward : 0 < step.x) (readings : plus c step * minus c step = r * r) : mark step = r * mark tick := by
  have ⟨frame, is_frame, size, back⟩ := exists_isFrame_of_plus_mul_minus_eq_mul_self light positive forward readings
  rw [← back, same _ frame is_frame size]
  exact additive_fraction_map_is_scaling (fun time => mark ⟨time, 0⟩) adds r

/-! ## One result for each side -/

/-- What the square of the speed of light is multiplied by to give one is more than nought. -/
theorem pos_of_mul_mul_self_eq_one {q c : Fraction} (light : q * (c * c) = 1) : 0 < q := by
  have square : 0 < c * c := OrderedFieldFacts.mul_self_pos.mpr fun nought => by rw [nought] at light; exact absurd light (by rw [Fraction.zero_mul, Fraction.mul_zero]; decide +kernel)
  exact OrderedFieldFacts.lt_of_not_le fun down => absurd (OrderedFieldFacts.zero_lt_one : (0 : Fraction) < 1) (OrderedFieldFacts.not_lt.2 (light ▸ Fraction.zero_mul (c * c) ▸ (scaled_le_iff square).2 down))

/-- A run takes at least as much of an observer's time as it has own ticks, and more if it moves. -/
theorem straight_run_takes_at_least_its_ticks_and_more_if_it_moves {q c : Fraction} (light : q * (c * c) = 1) {step : V} {ticks : Nat} (whole : WholeTicks c step ticks) : (ticks : Fraction) ≤ step.x ∧ (step.y ≠ 0 → (ticks : Fraction) < step.x) := by
  have sizes : (ticks : Fraction) * ticks + q * (step.y * step.y) = step.x * step.x := by
    rw [← whole.2.2, ← size_is_walls q c light]; simp only [psize]; constructive_ring
  have scale := pos_of_mul_mul_self_eq_one light
  have least := OrderedFieldFacts.le_of_lt whole.2.1
  refine ⟨Moves.Roots.le_of_sq_le least ?_, fun moved => OrderedFieldFacts.lt_of_not_le fun above => ?_⟩
  · have across := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt scale) (OrderedFieldFacts.mul_self_nonneg step.y)
    constructive_linarith
  · have across := OrderedFieldFacts.mul_pos scale (OrderedFieldFacts.mul_self_pos.mpr moved)
    have squares : step.x * step.x ≤ (ticks : Fraction) * ticks := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left above least) (OrderedFieldFacts.mul_le_mul_of_nonneg_right above (OrderedFieldFacts.le_trans least above))
    exact absurd squares fun below => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le (by constructive_linarith : (ticks : Fraction) * ticks < step.x * step.x) below)

/-- **A clock that moved counts less.** For relativity. Plain words: a clock leaves at a steady speed. When it has made its n-th tick, my own clock, which stayed, stands at N. Then its count is the smaller one, if it moved at all. It holds for every clock that meets the assumptions and goes forward (`goes_on`: the mark of one tick is more than nought), however fast that is, when N is a whole number. This is the straight half of the two step counters. That they also differ when they meet again needs a bent path.

*Shape:* n·n is N·N less a square, so the curve of all n-tick runs lies above its lowest point. -/
theorem clock_that_moved_counts_less_than_clock_at_rest {mark : V → Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (goes_on : 0 < mark tick)
    {step : V} {ticks time : Nat} (whole : WholeTicks c step ticks) (time_taken : step.x = time) (moved : step.y ≠ 0) : mark step < mark ⟨(time : Fraction), 0⟩ := by
  rw [clock_of_straight_run_equal_ticks_times_one_tick light same adds whole, eq_marksInARow_of_addsAtRest adds, marksInARow_add_eq_mul]
  exact OrderedFieldFacts.mul_lt_mul_of_pos_right (time_taken ▸ (straight_run_takes_at_least_its_ticks_and_more_if_it_moves light whole).2 moved) goes_on

/-- **When two arrows add, only the difference in ticks shows.** For quantum theory. Plain words: two paths start in step, each goes straight, and they meet. One has made m ticks and the other d more. That arrows from two paths add is quantum theory's own rule, put in here. The square of the sum is then the square of 1 plus d turns of one tick. How fast either went, and how many ticks they share, doesn't show. So where the squares are the odds, bright and dark go by the difference of the two counts. -/
theorem only_difference_in_ticks_shows_when_two_arrows_add {mark : V → UnitCircle Fraction} {q c : Fraction} (light : q * (c * c) = 1) (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· * ·) 1 mark)
    {first second : V} {ticks more : Nat} (whole_first : WholeTicks c first ticks) (whole_second : WholeTicks c second (ticks + more)) :
    ComplexNumber.squaredNorm ((mark first).1 + (mark second).1) = ComplexNumber.squaredNorm (1 + (mark tick).1 ^ more) := by
  have shared : (mark first).1 + (mark second).1 = ComplexNumber.mul (mark first).1 (1 + (mark tick).1 ^ more) := by
    rw [arrow_of_straight_run_equal_power_of_one_tick light same adds whole_second, OrderedFieldFacts.pow_add, ← arrow_of_straight_run_equal_power_of_one_tick light same adds whole_first]
    show _ = (mark first).1 * (1 + (mark tick).1 ^ more)
    constructive_ring
  rw [shared, ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, (mark first).2, Fraction.one_mul]

end TicksAlongAPath
