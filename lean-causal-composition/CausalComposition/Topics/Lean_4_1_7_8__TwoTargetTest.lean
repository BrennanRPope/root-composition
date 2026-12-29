/-
  4.1.7.8 The two-target test: one count of ticks, read by a clock and by a neutron
  =================================================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_8__two-target-test/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two roads, one a little higher than the other. A clock rests on each. A neutron takes both roads at once and meets
  itself again. One count of ticks, which hears the height, is read twice: by the two clocks on a wait, and by the neutron on
  its two level legs. It has to give two measured numbers, `MeetsClockTarget` and `MeetsNeutronTarget`. They are targets G5 and
  G13 of Reality Check, said here in the project's own fractions; that they say the same is proved on the answer sheet,
  RootCompositionRealityCheck.lean, which is compiled next to Reality Check.

  1. The link. `gap_of_level_leg_equal_ticks_times_gain_of_clock`: the neutron's gap is the leg's ticks times the clock's
     gain. So no second rule can serve the neutron: `neutron_number_is_fixed_by_clock_rates`.
  2. The count of page 4.1.7 doesn't hear the height, and it fails both targets:
     `count_that_does_not_hear_height_fails_both_targets_of_experiment`.
  3. The test can be met. `calibration_meets_both_targets_with_answer_put_in` types the answer in. It isn't a pass.
  4. Five rigged counts are turned away, such as `count_one_percent_short_is_turned_away_by_clock`.

  Known physics throughout: the redshift of clocks, and the gravity phase of a neutron (Colella, Overhauser and Werner 1975).
  Put in by hand: that a neutron's arrow counts ticks as a clock does, along the undisturbed roads. That is disputed; the page says
  how. What Lean can't see is whether a count's dependence on height was derived or typed in. The page has lines for that.
-/
import CausalComposition.Topics.Lean_4_1_7__TicksAlongAPath

namespace TwoTargetTest

open NumberJobs SpeedRuler Moves TicksAlongAPath

/-! ## The one piece and the model read off it -/

/-- **What is put in besides the count.** Plain words: one speed of light; how fast things fall, found by dropping
them; the heights of the two roads; the neutron's level leg, the same step on both roads (the undisturbed roads), a
whole number of its own ticks long; and how far one tick turns the neutron's arrow, in hundredths of a radian (this is
where the mass comes in). Height is a label beside the one line of space of page 4.1.7. Formally: `light` is
q·c² = 1 as on page 4.1.7, and `whole` is that page's `WholeTicks` for the leg. -/
structure Experiment where
  speedOfLight : Fraction
  lightScale : Fraction
  light : lightScale * (speedOfLight * speedOfLight) = 1
  fallRate : Fraction
  lowRoad : Fraction
  highRoad : Fraction
  levelLeg : V
  legTicks : Nat
  whole : WholeTicks speedOfLight levelLeg legTicks
  hundredthsOfRadianForOneTick : Fraction

/-- **The neutron's gap in ticks.** Plain words: the count on the level leg taken along the high road, less the same
count on the same leg along the low road. -/
def gapOfLevelLeg (experiment : Experiment) (count : Fraction → V → Fraction) : Fraction :=
  count experiment.highRoad experiment.levelLeg - count experiment.lowRoad experiment.levelLeg

/-- A fraction as a whole number, rounded away from nought. The neutron target asks for a whole
number of hundredths of a radian. -/
def wholeNumberAwayFromNought (x : Fraction) : Int :=
  if 0 ≤ x then (Fraction.ceilNat x : Int) else -(Fraction.ceilNat (-x) : Int)

/-- **The neutron's number.** Plain words: the gap in ticks between the two level legs, times the turn of one tick, as a
whole number of hundredths of a radian. Formally: ⌈turn · (count(high, leg) − count(low, leg))⌉, rounded away from nought. -/
def neutronNumber (experiment : Experiment) (count : Fraction → V → Fraction) : Int :=
  wholeNumberAwayFromNought (experiment.hundredthsOfRadianForOneTick * gapOfLevelLeg experiment count)

/-- **The clock target.** Plain words: a clock higher up runs faster by the difference in potential over the square of
light's speed, to 52 parts in a million of that difference (measured with two Galileo satellites, Delva and others 2018),
and an allowance of second order. It is Reality Check's target G5 for places that are heights, where the potential is the fall
rate times the height. The answer sheet `RootCompositionRealityCheck.lean` proves that it says the same.
Formally: c > 0, some height has potential nought and some have one as weak as you like, and there is K with
10⁶·|(rate h − rate h')·c² − (g·h − g·h')| ≤ 52·d + K·((g·h)² + (g·h')²) for all heights and every d ≥ |g·h − g·h'|. -/
def MeetsClockTarget (speedOfLight fallRate : Fraction) (rate : Fraction → Fraction) : Prop :=
  0 < speedOfLight ∧ (∃ height, fallRate * height = 0) ∧
  (∀ small, 0 < small → ∃ height, (fallRate * height < 0 ∨ 0 < fallRate * height) ∧ -small ≤ fallRate * height ∧ fallRate * height ≤ small) ∧
  ∃ allowance, ∀ high low most, fallRate * high - fallRate * low ≤ most → fallRate * low - fallRate * high ≤ most →
    1000000 * ((rate high - rate low) * (speedOfLight * speedOfLight) - (fallRate * high - fallRate * low)) ≤ 52 * most + allowance * (fallRate * high * (fallRate * high) + fallRate * low * (fallRate * low)) ∧
    1000000 * ((fallRate * high - fallRate * low) - (rate high - rate low) * (speedOfLight * speedOfLight)) ≤ 52 * most + allowance * (fallRate * high * (fallRate * high) + fallRate * low * (fallRate * low))

/-- **The neutron target.** Plain words: the phase lies between 221.25 and 223.98 radians, the span of two analyses of
the same runs (Littrell, Allman and Werner 1997), given in hundredths of a radian. It is Reality Check's target G13, and the
answer sheet proves that it says the same. -/
def MeetsNeutronTarget (number : Int) : Prop := 22125 ≤ number ∧ number ≤ 22398

instance (number : Int) : Decidable (MeetsNeutronTarget number) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The test.** Plain words: at each height the count is a mark as page 4.1.7 asks (every observer reads the same, and
it adds at rest); it counts one for one tick at height nought, so that a gain is a share of a tick; the clock rates read off
it meet the clock target; and the neutron's number read off it meets the neutron target. The clock rate at a height is
the count on a wait of one tick there, so both targets read one and the same function.
Formally: `SameForEveryObserver` and `AddsAtRest` at every height, count 0 tick = 1, `MeetsClockTarget` for h ↦ count h tick and
`MeetsNeutronTarget` for `neutronNumber`. A pass also has to clear the reviewer's lines on the page, which Lean can't check. -/
def MeetsBothTargets (experiment : Experiment) (count : Fraction → V → Fraction) : Prop :=
  (∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height)) ∧
  (∀ height, AddsAtRest (· + ·) 0 (count height)) ∧
  count 0 tick = 1 ∧
  MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => count height tick) ∧
  MeetsNeutronTarget (neutronNumber experiment count)

/-! ## The link -/

/-- **The neutron's gap is the leg's ticks times the clock's gain.** Plain words: let the count at each height be a
mark as page 4.1.7 asks. Then the gap between the two level legs is the number of ticks of the leg, times what a clock
on the high road gains on one on the low road in one tick. So the neutron reads nothing that the two clocks don't.
Formally: count(high, leg) − count(low, leg) = n·(count(high, tick) − count(low, tick)), by
`clock_of_straight_run_equal_ticks_times_one_tick` at each height. -/
theorem gap_of_level_leg_equal_ticks_times_gain_of_clock (experiment : Experiment) {count : Fraction → V → Fraction}
    (same : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (count height))
    (adds : ∀ height, AddsAtRest (· + ·) 0 (count height)) :
    gapOfLevelLeg experiment count = (experiment.legTicks : Fraction) * (count experiment.highRoad tick - count experiment.lowRoad tick) := by
  unfold gapOfLevelLeg
  rw [clock_of_straight_run_equal_ticks_times_one_tick experiment.light (same _) (adds _) experiment.whole,
    clock_of_straight_run_equal_ticks_times_one_tick experiment.light (same _) (adds _) experiment.whole]
  constructive_ring

/-- **No second rule for the neutron.** Plain words: two counts that are marks as page 4.1.7 asks, and whose clocks
agree on the two roads, give the neutron the same number. So a pass can't use one rule for the clock and another for
the neutron. -/
theorem neutron_number_is_fixed_by_clock_rates (experiment : Experiment) {first second : Fraction → V → Fraction}
    (same_first : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (first height))
    (adds_first : ∀ height, AddsAtRest (· + ·) 0 (first height))
    (same_second : ∀ height, SameForEveryObserver experiment.lightScale experiment.speedOfLight (second height))
    (adds_second : ∀ height, AddsAtRest (· + ·) 0 (second height))
    (high : first experiment.highRoad tick = second experiment.highRoad tick) (low : first experiment.lowRoad tick = second experiment.lowRoad tick) :
    neutronNumber experiment first = neutronNumber experiment second := by
  unfold neutronNumber
  rw [gap_of_level_leg_equal_ticks_times_gain_of_clock experiment same_first adds_first, gap_of_level_leg_equal_ticks_times_gain_of_clock experiment same_second adds_second, high, low]

/-! ## The two target lines, said for this model -/

/-- **A clock gain of the measured size meets the clock target.** Plain words: if a clock higher up gains exactly the
fall rate times the height over the square of light's speed, the clock target holds. Formally: if
(rate h − rate h')·c² = g·h − g·h' for all heights, with c and g above nought, then `MeetsClockTarget`. -/
theorem clock_gain_of_fall_rate_times_height_meets_clock_target {speedOfLight fallRate : Fraction} {rate : Fraction → Fraction}
    (light_moves : 0 < speedOfLight) (falls : 0 < fallRate)
    (gain : ∀ high low, (rate high - rate low) * (speedOfLight * speedOfLight) = fallRate * high - fallRate * low) :
    MeetsClockTarget speedOfLight fallRate rate := by
  have nonzero : fallRate ≠ 0 := OrderedFieldFacts.ne_of_gt falls
  have back (potential : Fraction) : fallRate * (potential / fallRate) = potential := (Fraction.mul_comm _ _).trans (OrderedFieldFacts.div_mul_cancel nonzero)
  refine ⟨light_moves, ⟨(0 : Fraction), Fraction.mul_zero fallRate⟩, fun small positive => ⟨(small / fallRate : Fraction), ?_, ?_, ?_⟩, (0 : Fraction), fun (high low most : Fraction) above below => ?_⟩
  · rw [back]; exact Or.inr positive
  · show -small ≤ fallRate * (small / fallRate)
    rw [back]; have positive : (0 : Fraction) < small := positive; constructive_linarith
  · show fallRate * (small / fallRate) ≤ small
    rw [back]; exact OrderedFieldFacts.le_refl
  · rw [gain]
    exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **A clock gain that is off by more than the measured slack fails the clock target.** Plain words: let a clock higher
up gain `share` times the known amount. If the share misses one by more than 53 parts in a million, either way, the clock
target fails, whatever allowance of second order is tried. (The target allows 52, and one more part here covers the
allowance.) Formally: if (rate h − rate 0)·c² = share·(g·h) for all h, with g above nought and 53 < 10⁶·(1 − share) or
53 < 10⁶·(share − 1), then not `MeetsClockTarget`. -/
theorem clock_gain_off_by_more_than_measured_slack_fails_clock_target {speedOfLight fallRate share : Fraction} {rate : Fraction → Fraction}
    (falls : 0 < fallRate) (gain : ∀ height, (rate height - rate 0) * (speedOfLight * speedOfLight) = share * (fallRate * height))
    (off : 53 < 1000000 * (1 - share) ∨ 53 < 1000000 * (share - 1)) :
    ¬ MeetsClockTarget speedOfLight fallRate rate := by
  intro met
  have ⟨_, _, _, allowance, near⟩ := met
  have allowance_is : ∃ potential : Fraction, 0 < potential ∧ allowance * potential ≤ 1 :=
    if small : allowance ≤ 1 then ⟨1, OrderedFieldFacts.zero_lt_one, (Fraction.mul_one _).symm ▸ small⟩
    else
      have big : (1 : Fraction) < allowance := OrderedFieldFacts.lt_of_not_le small
      have positive : (0 : Fraction) < allowance := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one (OrderedFieldFacts.le_of_lt big)
      ⟨allowance⁻¹, OrderedFieldFacts.inv_pos_of_pos positive, OrderedFieldFacts.le_of_eq (OrderedFieldFacts.mul_inv_cancel allowance (OrderedFieldFacts.ne_of_gt positive))⟩
  have ⟨potential, positive, bounded⟩ := allowance_is
  have back : fallRate * (potential / fallRate) = potential := (Fraction.mul_comm _ _).trans (OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt falls))
  have read := near (potential / fallRate) 0 potential (by rw [back]; constructive_linarith) (by rw [back]; constructive_linarith)
  rw [gain, back, Fraction.mul_zero] at read
  have second_order : allowance * (potential * potential + 0 * 0) ≤ potential :=
    calc allowance * (potential * potential + 0 * 0) = allowance * potential * potential := by constructive_ring
      _ ≤ 1 * potential := OrderedFieldFacts.mul_le_mul_of_nonneg_right bounded (OrderedFieldFacts.le_of_lt positive)
      _ = potential := Fraction.one_mul potential
  have ⟨low, high⟩ := read
  generalize allowance * (potential * potential + 0 * 0) = second at low high second_order
  cases off with
  | inl short =>
    have product := OrderedFieldFacts.mul_lt_mul_of_pos_right short positive
    have spread : 1000000 * (1 - share) * potential = 1000000 * (potential - share * potential) := by constructive_ring
    rw [spread] at product
    generalize share * potential = gained at high product
    exact OrderedFieldFacts.lt_irrefl _ (show (0 : Fraction) < 0 by constructive_linarith)
  | inr long =>
    have product := OrderedFieldFacts.mul_lt_mul_of_pos_right long positive
    have spread : 1000000 * (share - 1) * potential = 1000000 * (share * potential - potential) := by constructive_ring
    rw [spread] at product
    generalize share * potential = gained at low product
    exact OrderedFieldFacts.lt_irrefl _ (show (0 : Fraction) < 0 by constructive_linarith)

/-! ## The count of page 4.1.7 doesn't hear the height, and fails -/

/-- **A count that doesn't hear the height shows no gap.** Plain words: on page 4.1.7 a mark is a rule on the step
alone. The neutron's two level legs are the same step, so they carry the same mark. -/
theorem count_that_does_not_hear_height_has_no_gap (experiment : Experiment) (mark : V → Fraction) : gapOfLevelLeg experiment (fun _ => mark) = 0 := by
  unfold gapOfLevelLeg; constructive_ring

/-- **A count that doesn't hear the height fails the neutron target.** Plain words: no gap in ticks, so the two arrows come back in line, and
nought is outside the measured window. It holds for every mark and every experiment. -/
theorem count_that_does_not_hear_height_fails_neutron_target (experiment : Experiment) (mark : V → Fraction) :
    ¬ MeetsNeutronTarget (neutronNumber experiment fun _ => mark) := by
  unfold neutronNumber
  rw [count_that_does_not_hear_height_has_no_gap, Fraction.mul_zero]
  decide +kernel

/-- **A count that doesn't hear the height fails the clock target.** Plain words: two waits of one tick at two heights are the same step, so
the two clocks run alike, and the measured gain is missing in full. It holds for every mark, wherever things fall. -/
theorem count_that_does_not_hear_height_fails_clock_target (experiment : Experiment) (falls : 0 < experiment.fallRate) (mark : V → Fraction) :
    ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate fun _ => mark tick :=
  clock_gain_off_by_more_than_measured_slack_fails_clock_target (share := 0) falls (fun _ => by constructive_ring) (Or.inl (by decide +kernel))

/-- **So it fails the two-target test, on both lines.** -/
theorem count_that_does_not_hear_height_fails_two_target_test (experiment : Experiment) (mark : V → Fraction) :
    ¬ MeetsBothTargets experiment fun _ => mark :=
  fun met => count_that_does_not_hear_height_fails_neutron_target experiment mark met.2.2.2.2

/-! ## The experiment's numbers, all declared inputs -/

/-- The quantum of action h in joule seconds (exact, SI 2019). -/
def quantumOfAction : Fraction := 662607015 / 10 ^ 42
/-- The neutron's mass in kilograms (CODATA 2022). -/
def neutronMass : Fraction := 167492750056 / 10 ^ 38
/-- The speed of light in metres a second (exact). -/
def lightInMetersASecond : Fraction := 299792458
/-- The neutron's wavelength in metres (Littrell, Allman and Werner 1997). -/
def neutronWavelength : Fraction := 18796 / 10 ^ 14
/-- The circle's number, as Reality Check's quantum mechanics sheet types it. -/
def circleNumber : Fraction := 314159265358979 / 10 ^ 14
/-- Local gravity at the reactor in metres a second squared: worked out for the site from the standard gravity formula
(WGS 84), as Reality Check declares it, and not measured there. No clock and no neutron goes into it. -/
def fallRateAtReactor : Fraction := 98001 / 10 ^ 4
/-- The length of one tick in seconds. Put in: short enough that one tick turns the arrow by less than half a turn. -/
def tickInSeconds : Fraction := 1 / 10 ^ 24
/-- The height between the two roads and the length of the level leg, in metres. Only their product is measured:
the area 30.26 cm² (same source). -/
def heightBetweenRoads : Fraction := 3026 / 10 ^ 5
def lengthOfLevelLeg : Fraction := 1 / 10

/-- The neutron's speed h/(m·λ), in metres a second. -/
def neutronSpeed : Fraction := quantumOfAction / (neutronMass * neutronWavelength)
/-- Half the neutron's speed as a share of light's, which names the leg's step in whole ticks. -/
def halfSpeedShare : Fraction := neutronSpeed / (2 * lightInMetersASecond)
/-- The level leg's own ticks: its length over the speed, in ticks, rounded up to a whole tick. -/
def ticksOfLevelLeg : Nat := Fraction.ceilNat (lengthOfLevelLeg / (neutronSpeed * tickInSeconds))

/-- **The experiment** of Littrell, Allman and Werner, in metres and ticks. The level leg is n whole ticks at the speed
named by u = v/2c: the step n·((1 + u²)/(1 − u²), c·2u/(1 − u²)), whose speed is v to better than one part in 10¹⁰. One tick
turns the arrow by 2π·m·c²/h times the tick's length (the Compton frequency; put in). -/
def experiment : Experiment where
  speedOfLight := lightInMetersASecond * tickInSeconds
  lightScale := 1 / ((lightInMetersASecond * tickInSeconds) * (lightInMetersASecond * tickInSeconds))
  light := by decide +kernel
  fallRate := fallRateAtReactor * tickInSeconds * tickInSeconds
  lowRoad := 0
  highRoad := heightBetweenRoads
  levelLeg := ⟨ticksOfLevelLeg * (1 + halfSpeedShare * halfSpeedShare) / (1 - halfSpeedShare * halfSpeedShare),
    ticksOfLevelLeg * (lightInMetersASecond * tickInSeconds) * (2 * halfSpeedShare) / (1 - halfSpeedShare * halfSpeedShare)⟩
  legTicks := ticksOfLevelLeg
  whole := by decide +kernel
  hundredthsOfRadianForOneTick := 200 * circleNumber * (neutronMass * (lightInMetersASecond * lightInMetersASecond) / quantumOfAction) * tickInSeconds

/-- **One tick turns the arrow by less than half a turn.** Plain words: were one tick a whole turn, a gap of whole
ticks would never show. Here a tick is under a quarter of a turn, so the gap of about 35.6 turns shows. -/
theorem one_tick_turns_arrow_less_than_half_turn : experiment.hundredthsOfRadianForOneTick < 100 * circleNumber := by decide +kernel

/-! ## Test of the test: a calibration, and rigged tries -/

/-- **A count with the answer typed in.** Plain words: at each height one tick's mark is 1 plus `share` times the fall
rate times the height over the square of light's speed, carried to every straight run as page 4.1.7 does. With share
1 it is the known redshift, typed in and not derived. -/
def countWithGainTypedIn (experiment : Experiment) (share : Fraction) (height : Fraction) : V → Fraction :=
  ruleOfOneMark experiment.lightScale 1 (· + ·) 0 (1 + share * (experiment.fallRate * height) * experiment.lightScale)

/-- That count is a mark as page 4.1.7 asks, and says what one tick carries. -/
theorem count_with_gain_typed_in_is_mark (experiment : Experiment) (share height : Fraction) :
    SameForEveryObserver experiment.lightScale experiment.speedOfLight (countWithGainTypedIn experiment share height) ∧
    AddsAtRest (· + ·) 0 (countWithGainTypedIn experiment share height) ∧
    countWithGainTypedIn experiment share height tick = 1 + share * (experiment.fallRate * height) * experiment.lightScale := by
  have at_rest (ticks : Nat) : countWithGainTypedIn experiment share height ⟨(ticks : Fraction), 0⟩ = marksInARow (· + ·) 0 (1 + share * (experiment.fallRate * height) * experiment.lightScale) ticks := by
    unfold countWithGainTypedIn; rw [ruleOfOneMark_eq_marksInARow, Nat.one_mul]
  have of_one : countWithGainTypedIn experiment share height tick = 1 + share * (experiment.fallRate * height) * experiment.lightScale := (at_rest 1).trans (OrderedFieldFacts.zero_add _)
  exact ⟨sameForEveryObserver_ruleOfOneMark _ _ 1 _ _ _, ⟨at_rest 0, fun ticks => by rw [at_rest, at_rest, of_one]; rfl⟩, of_one⟩

/-- The clock's gain for that count: `share` times the fall rate times the height. -/
theorem gain_of_count_with_gain_typed_in (experiment : Experiment) (share high low : Fraction) :
    (countWithGainTypedIn experiment share high tick - countWithGainTypedIn experiment share low tick) * (experiment.speedOfLight * experiment.speedOfLight) = share * (experiment.fallRate * high - experiment.fallRate * low) := by
  rw [(count_with_gain_typed_in_is_mark experiment share high).2.2, (count_with_gain_typed_in_is_mark experiment share low).2.2]
  have light := experiment.light
  calc _ = share * (experiment.fallRate * high - experiment.fallRate * low) * (experiment.lightScale * (experiment.speedOfLight * experiment.speedOfLight)) := by constructive_ring
    _ = _ := by rw [light, Fraction.mul_one]

/-- The neutron's number for that count, by the link. -/
theorem neutron_number_of_count_with_gain_typed_in (experiment : Experiment) (share : Fraction) :
    neutronNumber experiment (countWithGainTypedIn experiment share) = wholeNumberAwayFromNought (experiment.hundredthsOfRadianForOneTick *
      ((experiment.legTicks : Fraction) * (1 + share * (experiment.fallRate * experiment.highRoad) * experiment.lightScale - (1 + share * (experiment.fallRate * experiment.lowRoad) * experiment.lightScale)))) := by
  unfold neutronNumber
  rw [gap_of_level_leg_equal_ticks_times_gain_of_clock experiment (fun height => (count_with_gain_typed_in_is_mark experiment share height).1) (fun height => (count_with_gain_typed_in_is_mark experiment share height).2.1),
    (count_with_gain_typed_in_is_mark experiment share _).2.2, (count_with_gain_typed_in_is_mark experiment share _).2.2]

/-- **Calibration, not a pass: the answer is put in.** Plain words: with the known redshift typed in, the one count
meets both target lines for the experiment's declared numbers. The neutron's phase comes out as 223.78 rad, read as 22379 whole hundredths since `neutronNumber` rounds away from nought. So the
test isn't broken and can be met. It doesn't count as a pass, because the count's dependence on height is typed in. -/
theorem calibration_meets_both_targets_with_answer_put_in : MeetsBothTargets experiment (countWithGainTypedIn experiment 1) := by
  refine ⟨fun height => (count_with_gain_typed_in_is_mark experiment 1 height).1, fun height => (count_with_gain_typed_in_is_mark experiment 1 height).2.1, ?_, ?_, ?_⟩
  · rw [(count_with_gain_typed_in_is_mark experiment 1 0).2.2]; decide +kernel
  · exact clock_gain_of_fall_rate_times_height_meets_clock_target (by decide +kernel) (by decide +kernel) fun high low => by
      rw [gain_of_count_with_gain_typed_in, Fraction.one_mul]
  · exact (neutron_number_of_count_with_gain_typed_in experiment 1 ▸ (by decide +kernel))

/-- **Rigged try: the wrong sign.** A count whose clocks run slower higher up fails both lines. -/
theorem count_with_wrong_sign_is_turned_away :
    ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countWithGainTypedIn experiment (-1) height tick) ∧
    ¬ MeetsNeutronTarget (neutronNumber experiment (countWithGainTypedIn experiment (-1))) ∧
    ¬ MeetsBothTargets experiment (countWithGainTypedIn experiment (-1)) := by
  have neutron : ¬ MeetsNeutronTarget (neutronNumber experiment (countWithGainTypedIn experiment (-1))) := by rw [neutron_number_of_count_with_gain_typed_in]; decide +kernel
  refine ⟨clock_gain_off_by_more_than_measured_slack_fails_clock_target (share := -1) (by decide +kernel) (fun height => ?_) (Or.inl (by decide +kernel)), neutron, fun met => neutron met.2.2.2.2⟩
  rw [gain_of_count_with_gain_typed_in]; constructive_ring

/-- **Rigged try: double size.** A count whose clocks gain twice the measured amount fails both lines. -/
theorem count_with_double_gain_is_turned_away :
    ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countWithGainTypedIn experiment 2 height tick) ∧
    ¬ MeetsNeutronTarget (neutronNumber experiment (countWithGainTypedIn experiment 2)) ∧
    ¬ MeetsBothTargets experiment (countWithGainTypedIn experiment 2) := by
  have neutron : ¬ MeetsNeutronTarget (neutronNumber experiment (countWithGainTypedIn experiment 2)) := by rw [neutron_number_of_count_with_gain_typed_in]; decide +kernel
  refine ⟨clock_gain_off_by_more_than_measured_slack_fails_clock_target (share := 2) (by decide +kernel) (fun height => ?_) (Or.inr (by decide +kernel)), neutron, fun met => neutron met.2.2.2.2⟩
  rw [gain_of_count_with_gain_typed_in]; constructive_ring

/-- **Rigged try: one percent short.** Plain words: a count whose clocks gain ninety-nine hundredths of the known amount
lands inside the neutron's window, which is that wide. The clock line turns it away. So the neutron line alone isn't
enough. -/
theorem count_one_percent_short_is_turned_away_by_clock :
    MeetsNeutronTarget (neutronNumber experiment (countWithGainTypedIn experiment (99 / 100))) ∧
    ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countWithGainTypedIn experiment (99 / 100) height tick) ∧
    ¬ MeetsBothTargets experiment (countWithGainTypedIn experiment (99 / 100)) := by
  have clock : ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countWithGainTypedIn experiment (99 / 100) height tick) := by
    refine clock_gain_off_by_more_than_measured_slack_fails_clock_target (share := 99 / 100) (by decide +kernel) (fun height => ?_) (Or.inl (by decide +kernel))
    rw [gain_of_count_with_gain_typed_in]; constructive_ring
  exact ⟨(neutron_number_of_count_with_gain_typed_in experiment (99 / 100) ▸ (by decide +kernel)), clock, fun met => clock met.2.2.2.1⟩

/-- **A count that starts at two.** Plain words: one tick at height nought counts two, and the gain with height is put on
top. The gain has the right size, but it is only half the right share of a tick. -/
def countThatStartsAtTwo (experiment : Experiment) (height : Fraction) : V → Fraction :=
  ruleOfOneMark experiment.lightScale 1 (· + ·) 0 (2 + experiment.fallRate * height * experiment.lightScale)

/-- **Rigged try: a count that starts at two.** Plain words: The clock target compares differences of rates,
so it lets this one through. The line that one tick at height nought counts one turns it away. -/
theorem count_that_starts_at_two_is_turned_away (experiment : Experiment) (light_moves : 0 < experiment.speedOfLight) (falls : 0 < experiment.fallRate) :
    MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countThatStartsAtTwo experiment height tick) ∧
    ¬ MeetsBothTargets experiment (countThatStartsAtTwo experiment) := by
  have of_one (height : Fraction) : countThatStartsAtTwo experiment height tick = 2 + experiment.fallRate * height * experiment.lightScale :=
    (ruleOfOneMark_eq_marksInARow experiment.lightScale 1 (· + ·) 0 (2 + experiment.fallRate * height * experiment.lightScale) 1).trans (OrderedFieldFacts.zero_add _)
  refine ⟨clock_gain_of_fall_rate_times_height_meets_clock_target light_moves falls fun high low => ?_, fun met => ?_⟩
  · have light := experiment.light
    rw [of_one, of_one]
    calc _ = (experiment.fallRate * high - experiment.fallRate * low) * (experiment.lightScale * (experiment.speedOfLight * experiment.speedOfLight)) := by constructive_ring
      _ = _ := by rw [light, Fraction.mul_one]
  · have start := met.2.2.1
    rw [of_one, Fraction.mul_zero, Fraction.zero_mul] at start
    exact absurd start (by decide +kernel)

/-- **A count that is right on a wait and blind on a moving leg.** Plain words: on a step that stays in place it
counts as the calibration does. On a step that moves it counts the observer's time and doesn't hear the height. It is
two rules in one coat. -/
def countRightOnWaitAndBlindOnLeg (experiment : Experiment) (height : Fraction) (step : V) : Fraction :=
  if step.y = 0 then (1 + experiment.fallRate * height * experiment.lightScale) * step.x else step.x

/-- **Rigged try: right for the clock, blind for the neutron.** Plain words: this count meets the clock target, so the
clock half alone would let it through. The neutron reads the same count on its legs, finds no gap, and the test turns
it away. It holds for every experiment whose leg moves. -/
theorem count_right_for_clock_and_blind_on_leg_is_turned_away (experiment : Experiment) (light_moves : 0 < experiment.speedOfLight) (falls : 0 < experiment.fallRate) (moves : experiment.levelLeg.y ≠ 0) :
    MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => countRightOnWaitAndBlindOnLeg experiment height tick) ∧
    ¬ MeetsNeutronTarget (neutronNumber experiment (countRightOnWaitAndBlindOnLeg experiment)) ∧
    ¬ MeetsBothTargets experiment (countRightOnWaitAndBlindOnLeg experiment) := by
  have neutron : ¬ MeetsNeutronTarget (neutronNumber experiment (countRightOnWaitAndBlindOnLeg experiment)) := by
    have gap : gapOfLevelLeg experiment (countRightOnWaitAndBlindOnLeg experiment) = 0 := by
      unfold gapOfLevelLeg countRightOnWaitAndBlindOnLeg; rw [ite_eq_right moves, ite_eq_right moves]; constructive_ring
    unfold neutronNumber
    rw [gap, Fraction.mul_zero]
    decide +kernel
  refine ⟨clock_gain_of_fall_rate_times_height_meets_clock_target light_moves falls fun high low => ?_, neutron, fun met => neutron met.2.2.2.2⟩
  have at_rest (height : Fraction) : countRightOnWaitAndBlindOnLeg experiment height tick = (1 + experiment.fallRate * height * experiment.lightScale) * 1 := ite_eq_left rfl
  have light := experiment.light
  rw [at_rest, at_rest]
  calc _ = (experiment.fallRate * high - experiment.fallRate * low) * (experiment.lightScale * (experiment.speedOfLight * experiment.speedOfLight)) := by constructive_ring
    _ = _ := by rw [light, Fraction.mul_one]

/-- **For the experiment's own numbers.** The count of page 4.1.7 as it stands fails the clock target, fails the
neutron target and so fails the test, for every mark. -/
theorem count_that_does_not_hear_height_fails_both_targets_of_experiment (mark : V → Fraction) :
    ¬ MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun _ => mark tick) ∧
    ¬ MeetsNeutronTarget (neutronNumber experiment fun _ => mark) ∧
    ¬ MeetsBothTargets experiment fun _ => mark :=
  ⟨count_that_does_not_hear_height_fails_clock_target experiment (by decide +kernel) mark, count_that_does_not_hear_height_fails_neutron_target experiment mark, count_that_does_not_hear_height_fails_two_target_test experiment mark⟩

end TwoTargetTest
