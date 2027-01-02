/-
  4.1.7.9 The level-ground test: one count of ticks, read along time and along space
  =================================================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_9__level-ground-test/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Lamps that blink together. Run past them: they blink slower, and out of step, in a ripple. The slower blinking is
  relativity. The ripple is the quantum wave. One count of ticks has to give both, at the measured size: how much slower a
  moving clock runs, `MeetsMovingClockTarget`, and how far apart an electron's stripes are, `MeetsSlowElectronTarget` and
  `AgreesWithFastElectrons`. The first two are targets L5 and Q22 of Reality Check, said here in the project's own fractions;
  that they say the same is proved on the answer sheet, RootCompositionRealityCheck.lean.

  It rests on the crowd rule, proposed and **under review** (docs/AXIOMS.md): a thing has an arrow at each place and moment, and
  for a thing left alone on a level they match for whoever goes along with it, one carried to the other along links. Here the
  second half is `AllAlikeForWhoRunsAlong` of page 4.1.7.8.2, used as it stands: the same rule, read from zeros that fit (page
  4.1.7.11, which also says the stripes for any zeros). That the arrow turns with the ticks, Tick, is a hypothesis beside it,
  `TurnsWithTheTicks`, under review too. Why a tick turns the arrow is open.

  1. One crowd, read twice. `crowd_read_along_time`: followed, the crowd's arrow makes n ticks in the time x.
     `crowd_read_along_space`: at one moment the crowd is y/n ticks out of step for each step sideways.
     `square_of_stagger_equal_square_of_time_of_tick_less_one`: s² = a² - 1, for every speed.
     `crowd_has_one_slowing_and_one_stagger`: a crowd that keeps the rule and turns with the ticks has no other.
     `arrows_are_alike_one_stripe_on`: where the stagger adds up to one whole turn, the arrows are alike again.
  2. The test, `MeetsLevelGroundTest`, and its pass: `level_ground_test_is_met_if_things_run_as_crowds_of_arrows`.
  3. The rivals. `crowd_exists_with_any_slowing_and_any_stagger`: a rival can be written down as a crowd of arrows.
     Five are turned away, such as `stagger_equal_speed_is_caught_by_fast_electrons_alone`.
  4. Not hollow: `assumptions_hold_together`.

  Known physics throughout: the slowing of moving clocks (Einstein 1905) and the wave of a moving thing (de Broglie 1924).
-/
import CausalComposition.Topics.Lean_4_1_7_8_2__MostTicksFromArrows

namespace LevelGroundTest

open NumberJobs SpeedRuler Moves TicksAlongAPath MostTicksFromArrows

/-! ## 1. One crowd, read twice -/

section Readings

variable {K : Type} [Lean.Grind.CommRing K]

/-- **Read along time.** Follow the thing for a share of its leg: its arrow makes `perTime` ticks for each unit of time that passes. -/
def ReadsAlongTime (turn : Fraction → K) (leg : V) (perTime : Fraction) (crowd : V → K) : Prop :=
  ∀ (event : V) (share : Fraction), crowd ⟨event.x + share * leg.x, event.y + share * leg.y⟩ = turn (share * leg.x * perTime) * crowd event

/-- **Read along space.** Stay at one moment and step aside: the arrow there is behind by `perPlace` ticks for each unit of place. -/
def ReadsAlongSpace (turn : Fraction → K) (perPlace : Fraction) (crowd : V → K) : Prop :=
  ∀ moment place aside : Fraction, crowd ⟨moment, place + aside⟩ = turn (-(aside * perPlace)) * crowd ⟨moment, place⟩

/-- **Along time.** The crowd's arrow makes the leg's n ticks in the leg's time x. Each tick takes the time a = x/n. The crowd rule isn't used: whoever goes along follows one arrow. -/
theorem crowd_read_along_time {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (one : mark tick = 1) {crowd : V → K} (turned : TurnsWithTheTicks turn mark leg crowd) :
    ReadsAlongTime turn leg (ticks / leg.x) crowd := by
  intro event share
  rw [turned event share, clock_of_straight_run_equal_ticks_times_one_tick light same adds whole, one]
  refine congrArg (turn · * _) ?_
  have inverse := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt whole.2.1)
  rw [OrderedFieldFacts.div_def]
  calc share * (ticks * 1) = share * ticks * (leg.x * leg.x⁻¹) := by rw [inverse]; constructive_ring
    _ = _ := by constructive_ring

/-- **Along space.** At one moment the crowd is out of step by q·y/n ticks for each unit of place (y/n where light's speed is one). It isn't put in: whoever goes along finds all arrows alike, and their moment is not the moment of who stands still. This is where the crowd rule (proposed, under review) does its work. -/
theorem crowd_read_along_space {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (one : mark tick = 1) {crowd : V → K} (alike : AllAlikeForWhoRunsAlong q leg crowd) (turned : TurnsWithTheTicks turn mark leg crowd) :
    ReadsAlongSpace turn (q * (leg.y / ticks)) crowd := by
  intro moment place aside
  have square := square_of_ticks_equal_time_square_less_place_square light whole
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.2 whole.1))
  have line := clock_of_straight_run_equal_ticks_times_one_tick light same adds whole
  rw [OrderedFieldFacts.div_def]
  generalize (ticks : Fraction) = n at *
  generalize n⁻¹ = i at *
  have move := turned ⟨moment, place⟩ (-(q * leg.y * aside) * (i * i))
  have side := alike ⟨moment + -(q * leg.y * aside) * (i * i) * leg.x, place + -(q * leg.y * aside) * (i * i) * leg.y⟩ ⟨-(-(q * leg.y * aside) * (i * i) * leg.x), aside - -(q * leg.y * aside) * (i * i) * leg.y⟩ ?_
  · rw [line, one] at move
    refine Eq.trans (Eq.trans ?_ side) (move.trans (congrArg (turn · * _) ?_))
    · refine congrArg crowd (Pl.ext ?_ ?_)
      · show moment = moment + -(q * leg.y * aside) * (i * i) * leg.x + -(-(q * leg.y * aside) * (i * i) * leg.x)
        constructive_ring
      · show place + aside = place + -(q * leg.y * aside) * (i * i) * leg.y + (aside - -(q * leg.y * aside) * (i * i) * leg.y)
        constructive_ring
    · calc _ = -(q * leg.y * aside) * i * (n * i) := by constructive_ring
        _ = _ := by rw [inverse]; constructive_ring
  · show leg.x * (-(-(q * leg.y * aside) * (i * i) * leg.x)) = q * (leg.y * (aside - -(q * leg.y * aside) * (i * i) * leg.y))
    have : leg.x * (-(-(q * leg.y * aside) * (i * i) * leg.x)) - q * (leg.y * (aside - -(q * leg.y * aside) * (i * i) * leg.y)) = q * leg.y * aside * ((n * i) * (n * i) - 1) := by
      calc _ = q * leg.y * aside * ((leg.x * leg.x - q * (leg.y * leg.y)) * (i * i) - 1) := by constructive_ring
        _ = _ := by rw [square]; constructive_ring
    rw [inverse] at this
    constructive_linarith

/-- **The one statement.** Plain words: how slowly a moving clock ticks settles how far the crowd is out of step, and the other way round. With a = x/n, the time each tick takes, and s = q·y/n, the stagger: (c·s)² = a² - 1. For every speed, and before any number is measured. -/
theorem square_of_stagger_equal_square_of_time_of_tick_less_one {q c : Fraction} (light : q * (c * c) = 1) {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks) :
    (c * (q * (leg.y / ticks))) * (c * (q * (leg.y / ticks))) = (leg.x / ticks) * (leg.x / ticks) - 1 := by
  have square := square_of_ticks_equal_time_square_less_place_square light whole
  have inverse := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.2 whole.1))
  simp only [OrderedFieldFacts.div_def]
  generalize (ticks : Fraction) = n at *
  generalize n⁻¹ = i at *
  calc _ = (q * (c * c)) * (leg.x * leg.x - (leg.x * leg.x - q * (leg.y * leg.y))) * (i * i) := by constructive_ring
    _ = leg.x * leg.x * (i * i) - (n * i) * (n * i) := by rw [light, square]; constructive_ring
    _ = _ := by rw [inverse]; constructive_ring

/-- Something is there: the arrow at some event can be cancelled from a product. -/
def SomethingIsThere (crowd : V → K) : Prop := ∃ event, ∀ a b : K, a * crowd event = b * crowd event → a = b

/-- **No other slowing and no other stagger.** Plain words: read any crowd that keeps the crowd rule (proposed, under review). Its clock is the one of page 4.1.7 and its stagger is the one above. There is nothing left to adjust. -/
theorem crowd_has_one_slowing_and_one_stagger {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} (turns : TurnsAnArrow turn) {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (one : mark tick = 1) {crowd : V → K} (alike : AllAlikeForWhoRunsAlong q leg crowd) (turned : TurnsWithTheTicks turn mark leg crowd) (there : SomethingIsThere crowd)
    {perTime perPlace : Fraction} (time : ReadsAlongTime turn leg perTime crowd) (space : ReadsAlongSpace turn perPlace crowd) : perTime = ticks / leg.x ∧ perPlace = q * (leg.y / ticks) := by
  have ⟨event, cancel⟩ := there
  have at_rest : turn 0 = 1 := by
    refine cancel _ _ ?_
    have := turned event 0
    rw [Fraction.zero_mul, Fraction.zero_mul, Fraction.zero_mul, Fraction.add_zero, Fraction.add_zero] at this
    rw [← this]; constructive_ring
  have inverse := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt whole.2.1)
  constructor
  · refine turnings_that_always_agree_are_the_same turns at_rest fun wait => ?_
    have first := time event (wait * leg.x⁻¹)
    have second := crowd_read_along_time light whole same adds one turned event (wait * leg.x⁻¹)
    have agree := cancel _ _ (first.symm.trans second)
    have all : wait * leg.x⁻¹ * leg.x = wait := by
      calc _ = wait * (leg.x * leg.x⁻¹) := by constructive_ring
        _ = _ := by rw [inverse, Fraction.mul_one]
    rw [all] at agree; exact agree
  · refine turnings_that_always_agree_are_the_same turns at_rest fun wait => ?_
    have first := space event.x event.y (-wait)
    have second := crowd_read_along_space light whole same adds one alike turned event.x event.y (-wait)
    have agree := cancel _ _ (first.symm.trans second)
    rw [show -(-wait * perPlace) = wait * perPlace by constructive_ring, show -(-wait * (q * (leg.y / ticks))) = wait * (q * (leg.y / ticks)) by constructive_ring] at agree
    exact agree

/-- **One stripe on, the arrows are alike again.** If a number of ticks makes one whole turn, then at one moment the crowd repeats over the distance at which its stagger adds up to that number. So the stripes are the ticks of one whole turn, divided by the stagger. -/
theorem arrows_are_alike_one_stripe_on {turn : Fraction → K} (turns : TurnsAnArrow turn) {ticksOfOneTurn : Fraction} (full : turn ticksOfOneTurn = 1) {perPlace stripe : Fraction} (adds_up : stripe * perPlace = ticksOfOneTurn)
    {crowd : V → K} (space : ReadsAlongSpace turn perPlace crowd) (moment place : Fraction) : crowd ⟨moment, place + stripe⟩ = crowd ⟨moment, place⟩ := by
  have back : turn (-ticksOfOneTurn) = 1 := by
    have still : turn 0 = 1 := by
      have := turns.together 0 ticksOfOneTurn
      rw [show 0 + ticksOfOneTurn = ticksOfOneTurn by constructive_ring, full] at this; rw [this]; constructive_ring
    have := turns.together (-ticksOfOneTurn) ticksOfOneTurn
    rw [full, show -ticksOfOneTurn + ticksOfOneTurn = 0 by constructive_ring, still] at this
    rw [this]; constructive_ring
  rw [space, adds_up, back]; constructive_ring

/-- **A rival crowd exists.** Plain words: put an arrow at every place, let it make the right number of ticks along the leg, and stagger the crowd by any amount you like. Such a crowd can be written down. So a rival with the right slowing and a wrong stagger is a real try, and only the crowd rule (or a measurement) rules it out. -/
theorem crowd_exists_with_any_slowing_and_any_stagger {turn : Fraction → K} (turns : TurnsAnArrow turn) {leg : V} (forward : 0 < leg.x) (perTime perPlace : Fraction) : ∃ crowd : V → K, ReadsAlongTime turn leg perTime crowd ∧ ReadsAlongSpace turn perPlace crowd := by
  have inverse := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt forward)
  refine ⟨fun event => turn ((perTime + perPlace * leg.y * leg.x⁻¹) * event.x - perPlace * event.y), fun event share => ?_, fun moment place aside => ?_⟩
  · rw [← turns.together]
    refine congrArg turn ?_
    show (perTime + perPlace * leg.y * leg.x⁻¹) * (event.x + share * leg.x) - perPlace * (event.y + share * leg.y) = _
    calc _ = share * leg.x * perTime + ((perTime + perPlace * leg.y * leg.x⁻¹) * event.x - perPlace * event.y) + share * perPlace * leg.y * (leg.x * leg.x⁻¹ - 1) := by constructive_ring
      _ = _ := by rw [inverse]; constructive_ring
  · rw [← turns.together]
    refine congrArg turn ?_
    show (perTime + perPlace * leg.y * leg.x⁻¹) * moment - perPlace * (place + aside) = _
    constructive_ring

end Readings

/-! ## 2. The test -/

/-- Planck's constant, in joule seconds. -/
def quantumOfAction : Fraction := 662607015 / 10 ^ 42
/-- The electron's mass, in kilograms (CODATA 2022). -/
def electronMass : Fraction := 91093837139 / 10 ^ 41
/-- The electron's charge, in coulombs. -/
def electronCharge : Fraction := 1602176634 / 10 ^ 28
/-- Light's speed, in metres a second. -/
def lightSpeed : Fraction := 299792458

/-- **The ticks of one whole turn**, h/(m·c), where a tick lasts as long as light takes for one picometre. So places are in picometres and light's speed is one. -/
def ticksOfOneTurn : Fraction := quantumOfAction / (electronMass * lightSpeed) * 10 ^ 12

/-- The share by which a voltage lengthens the electron's ticks: e·V/(m·c²). Put in. -/
def shareOfVoltage (volts : Fraction) : Fraction := volts * electronCharge / (electronMass * (lightSpeed * lightSpeed))

/-- **An electron set going by a voltage between two bounds.** A steady leg to the right, n whole ticks long, on which each tick takes a = x/n, with a between 1 + e·V/(m·c²) for the two voltages. -/
structure SetGoingBetween (lowVolts highVolts : Fraction) (leg : V) (ticks : Nat) : Prop where
  whole : WholeTicks 1 leg ticks
  rightward : 0 < leg.y
  least : 1 + shareOfVoltage lowVolts ≤ leg.x / ticks
  most : leg.x / ticks ≤ 1 + shareOfVoltage highVolts

/-- The smallest of the five measured wavelengths of the fast electrons, in picometres, from the distances on the plate and silicon's cell (checks.py), rounded down. No voltage went into them. -/
def smallestMeasured : Fraction := 537314 / 100000
/-- The largest of the five, rounded up. -/
def largestMeasured : Fraction := 537360 / 100000

/-- **Agreeing with the fast electrons.** Within one percent of every one of the five measured wavelengths. -/
def AgreesWithFastElectrons (stripe : Fraction) : Prop := 99 / 100 * largestMeasured ≤ stripe ∧ stripe ≤ 101 / 100 * smallestMeasured
/-- **A rival's miss.** Outside one percent of every one of the five. -/
def MissesFastElectrons (stripe : Fraction) : Prop := stripe < 99 / 100 * smallestMeasured ∨ 101 / 100 * largestMeasured < stripe

/-- **The moving clock target.** Plain words: moving clocks run slow. For speeds between 0.33 and 0.35 of light's, the square of the clock's rate is one less the square of the speed, to 5 parts in 10⁹ (lithium ions, Botermann and others 2014). Every clock slower than light has a rate above nought, some mover is near the measured speed, and the rate is the one that a change of observer gives. A mover is named by how much its frame stretches the forward light reading, so its leg of one tick is `turnOf 1 stretch` (page 4.1.5). It is Reality Check's target L5 for movers on a line, with light's speed one. The answer sheet `RootCompositionRealityCheck.lean` proves that it says the same.
Formally: with v² for the square of the speed and r for the rate, some mover has 1024 ≤ 10⁴·v² ≤ 1225; r > 0 where v² < 1; 10⁹·|r² - (1 - v²)| ≤ 5 where 1089 ≤ 10⁴·v² ≤ 1225; and a step that stays where it is, read by who moves, lasts 1/r times as long. -/
def MeetsMovingClockTarget (perTime : V → Fraction) : Prop :=
  (∃ stretch : Fraction, 0 ≤ stretch ∧ 1024 ≤ 10000 * (speed (clockRay stretch) * speed (clockRay stretch)) ∧ 10000 * (speed (clockRay stretch) * speed (clockRay stretch)) ≤ 1225) ∧
  (∀ stretch, 0 ≤ stretch → speed (clockRay stretch) * speed (clockRay stretch) < 1 → 0 < perTime (turnOf 1 stretch)) ∧
  (∀ stretch, 0 ≤ stretch → 1089 ≤ 10000 * (speed (clockRay stretch) * speed (clockRay stretch)) → 10000 * (speed (clockRay stretch) * speed (clockRay stretch)) ≤ 1225 →
    1000000000 * (perTime (turnOf 1 stretch) * perTime (turnOf 1 stretch) - (1 - speed (clockRay stretch) * speed (clockRay stretch))) ≤ 5 ∧
    1000000000 * ((1 - speed (clockRay stretch) * speed (clockRay stretch)) - perTime (turnOf 1 stretch) * perTime (turnOf 1 stretch)) ≤ 5) ∧
  ∀ stretch, 0 ≤ stretch → speed (clockRay stretch) * speed (clockRay stretch) < 1 → ∀ wait : Fraction, (pmul 0 1 ⟨wait, 0⟩ (turnOf 1 stretch)).x * perTime (turnOf 1 stretch) = wait

/-- **The slow electron target.** Plain words: electrons of 54 electronvolts leave a nickel crystal as waves of 162 to 172 picometres (Davisson and Germer 1927). It is Reality Check's target Q22, and the answer sheet proves that it says the same. -/
def MeetsSlowElectronTarget (picometres : Int) : Prop := 162 ≤ picometres ∧ picometres ≤ 172

instance (picometres : Int) : Decidable (MeetsSlowElectronTarget picometres) := inferInstanceAs (Decidable (_ ∧ _))

/-- The leg of an electron at 54 volts, to one part in a million, in whole ticks. -/
def slowLeg : V := ⟨((5661 ^ 4 + 5620 ^ 4 : Nat) : Fraction), ((5661 ^ 4 - 5620 ^ 4 : Nat) : Fraction)⟩
/-- The ticks of `slowLeg`. -/
def slowTicks : Nat := 2 * 5661 ^ 2 * 5620 ^ 2
/-- The leg of an electron at 50,000 volts, to one part in a million, in whole ticks. -/
def fastLeg : V := ⟨((4761 ^ 4 + 3823 ^ 4 : Nat) : Fraction), ((4761 ^ 4 - 3823 ^ 4 : Nat) : Fraction)⟩
/-- The ticks of `fastLeg`. -/
def fastTicks : Nat := 2 * 4761 ^ 2 * 3823 ^ 2

/-- **The stripes of the slow electron,** in picometres, rounded up to a whole number: one whole turn over the reading along space. -/
def slowStripe (perPlace : V → Fraction) : Int := (Fraction.ceilNat (ticksOfOneTurn / perPlace slowLeg) : Int)

/-- An electron at 54 volts, to one part in a million. -/
abbrev AtSlowVoltage (leg : V) (ticks : Nat) : Prop := SetGoingBetween (54 * (999999 / 1000000)) (54 * (1000001 / 1000000)) leg ticks
/-- An electron at 50,000 volts, to one part in a million. -/
abbrev AtFastVoltage (leg : V) (ticks : Nat) : Prop := SetGoingBetween (50000 * (999999 / 1000000)) (50000 * (1000001 / 1000000)) leg ticks

/-- **The test,** for one reading along time and one along space, as functions of the leg. Plain words: the clock's rate meets the moving clock target; the slow electron's stripes meet the slow electron target, and before rounding they lie in its window for every leg at 54 volts; and for every leg at 50,000 volts the stripes agree with the fast electrons to one percent. A pass also has to clear the lines on the page that Lean can't check. -/
structure MeetsLevelGroundTest (perTime perPlace : V → Fraction) : Prop where
  movingClocks : MeetsMovingClockTarget perTime
  slowElectron : MeetsSlowElectronTarget (slowStripe perPlace)
  slowElectrons : ∀ leg ticks, AtSlowVoltage leg ticks → 162 ≤ ticksOfOneTurn / perPlace leg ∧ ticksOfOneTurn / perPlace leg ≤ 172
  fastElectrons : ∀ leg ticks, AtFastVoltage leg ticks → AgreesWithFastElectrons (ticksOfOneTurn / perPlace leg)

/-- **Both readings, off one crowd.** Plain words: for every steady leg there is one crowd of arrows. It is alike for whoever goes along (the crowd rule, proposed and under review), it turns with the ticks, and something is there. The two readings are read off that one crowd. -/
def ReadOffOneCrowd {K : Type} [Lean.Grind.CommRing K] (turn : Fraction → K) (mark : V → Fraction) (perTime perPlace : V → Fraction) : Prop :=
  ∀ (leg : V) (ticks : Nat), WholeTicks 1 leg ticks → ∃ crowd : V → K, AllAlikeForWhoRunsAlong 1 leg crowd ∧ TurnsWithTheTicks turn mark leg crowd ∧ SomethingIsThere crowd ∧ ReadsAlongTime turn leg (perTime leg) crowd ∧ ReadsAlongSpace turn (perPlace leg) crowd

/-! ### Bounds, by squares -/

theorem one_turn_takes_some_ticks : 0 < ticksOfOneTurn := by decide +kernel

/-- A stripe is caught between two bounds if the square of the stagger is. -/
theorem stripe_lies_between_bounds {perPlace square least most low high : Fraction} (positive : 0 < perPlace) (squared : perPlace * perPlace = square) (from_below : least ≤ square) (from_above : square ≤ most)
    (high_nonneg : 0 ≤ high) (lower : low * low * most ≤ ticksOfOneTurn * ticksOfOneTurn) (upper : ticksOfOneTurn * ticksOfOneTurn ≤ high * high * least) :
    low ≤ ticksOfOneTurn / perPlace ∧ ticksOfOneTurn / perPlace ≤ high := by
  have turn_pos := one_turn_takes_some_ticks
  generalize ticksOfOneTurn = T at *
  have inverse := OrderedFieldFacts.mul_inv_cancel perPlace (OrderedFieldFacts.ne_of_gt positive)
  have back : T / perPlace * perPlace = T := by
    rw [OrderedFieldFacts.div_def]
    calc _ = T * (perPlace * perPlace⁻¹) := by constructive_ring
      _ = _ := by rw [inverse, Fraction.mul_one]
  constructor
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := perPlace) ?_ positive
    rw [back]
    refine Moves.Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt turn_pos) ?_
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left from_above (OrderedFieldFacts.mul_self_nonneg low)
    calc low * perPlace * (low * perPlace) = low * low * square := by rw [← squared]; constructive_ring
      _ ≤ _ := this
      _ ≤ _ := lower
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := perPlace) ?_ positive
    rw [back]
    refine Moves.Roots.le_of_sq_le (OrderedFieldFacts.mul_nonneg high_nonneg (OrderedFieldFacts.le_of_lt positive)) ?_
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left from_below (OrderedFieldFacts.mul_self_nonneg high)
    calc T * T ≤ _ := upper
      _ ≤ _ := this
      _ = high * perPlace * (high * perPlace) := by rw [← squared]; constructive_ring

/-- Bounds on the time of a tick are bounds on its square. -/
theorem square_lies_between_squares_of_bounds {a least most : Fraction} (positive : 0 ≤ least) (from_below : least ≤ a) (from_above : a ≤ most) : least * least ≤ a * a ∧ a * a ≤ most * most := by
  have a_nonneg := OrderedFieldFacts.le_trans positive from_below
  exact ⟨OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left from_below positive) (OrderedFieldFacts.mul_le_mul_of_nonneg_right from_below a_nonneg),
    OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left from_above a_nonneg) (OrderedFieldFacts.mul_le_mul_of_nonneg_right from_above (OrderedFieldFacts.le_trans a_nonneg from_above))⟩

theorem speed_of_light_is_one : (1 : Fraction) * (1 * 1) = 1 := by decide +kernel

/-- The stagger of the crowd, for a leg to the right. -/
theorem stagger_is_above_nought {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) (positive : 0 < leg.y) : 0 < leg.y / ticks := by
  rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos positive (OrderedFieldFacts.inv_pos.mpr (OrderedFieldFacts.natCast_pos.2 whole.1))

/-- s² = a² - 1, with light's speed one. -/
theorem square_of_stagger_with_speed_of_light_one {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) : leg.y / ticks * (leg.y / ticks) = leg.x / ticks * (leg.x / ticks) - 1 := by
  rw [← square_of_stagger_equal_square_of_time_of_tick_less_one speed_of_light_is_one whole]; constructive_ring

/-! ### The pass -/

/-- A mover with D more than nought makes one whole tick on its leg. -/
theorem leg_of_mover_is_one_tick {stretch : Fraction} (positive : 0 < stretch) : WholeTicks 1 (turnOf 1 stretch) 1 := by
  have nonzero := OrderedFieldFacts.ne_of_gt positive
  have inverse := OrderedFieldFacts.mul_inv_cancel stretch nonzero
  have sum := turnOf_plus 1 stretch (by decide +kernel) nonzero
  have difference := turnOf_minus 1 stretch (by decide +kernel) nonzero
  refine ⟨by decide, ?_, ?_⟩
  · have rate := turnOf_rate 1 stretch nonzero
    have pos := rate_pos stretch positive
    rw [← rate, OrderedFieldFacts.div_def, Fraction.one_mul] at pos
    exact OrderedFieldFacts.inv_pos.mp pos
  · rw [sum, difference, OrderedFieldFacts.div_def, Fraction.one_mul, inverse]; decide +kernel

/-- **The moving clock target is met by the right rate.** If on every leg of one tick the clock makes one tick in the leg's time, the target is met, exactly. -/
theorem moving_clock_target_is_met_by_one_tick_in_time_of_leg {perTime : V → Fraction} (rate_of_leg : ∀ stretch, 0 < stretch → perTime (turnOf 1 stretch) = 1 / (turnOf 1 stretch).x) : MeetsMovingClockTarget perTime := by
  have above {stretch : Fraction} (nonneg : 0 ≤ stretch) (slow : speed (clockRay stretch) * speed (clockRay stretch) < 1) : 0 < stretch := by
    rcases OrderedFieldFacts.lt_or_eq_of_le nonneg with h | h
    · exact h
    · exact absurd h.symm ((ray_speed_sq_lt stretch).mp (by rw [Fraction.mul_one]; exact slow))
  refine ⟨⟨7 / 5, by decide +kernel, by decide +kernel, by decide +kernel⟩, fun stretch nonneg slow => ?_, fun stretch nonneg _ upper => ?_, fun stretch nonneg slow wait => ?_⟩
  · rw [rate_of_leg _ (above nonneg slow), turnOf_rate 1 stretch (OrderedFieldFacts.ne_of_gt (above nonneg slow))]
    exact rate_pos stretch (above nonneg slow)
  · have slow : speed (clockRay stretch) * speed (clockRay stretch) < 1 := by
      generalize speed (clockRay stretch) * speed (clockRay stretch) = s at upper ⊢
      constructive_linarith
    have nonzero := OrderedFieldFacts.ne_of_gt (above nonneg slow)
    have exactly : perTime (turnOf 1 stretch) * perTime (turnOf 1 stretch) = 1 - speed (clockRay stretch) * speed (clockRay stretch) := by
      rw [rate_of_leg _ (above nonneg slow), turnOf_rate 1 stretch nonzero, rate_sq_ray stretch nonzero]
    rw [exactly]
    generalize speed (clockRay stretch) * speed (clockRay stretch) = s
    constructor <;> constructive_linarith
  · have forward := (leg_of_mover_is_one_tick (above nonneg slow)).2.1
    have inverse := OrderedFieldFacts.mul_inv_cancel (turnOf 1 stretch).x (OrderedFieldFacts.ne_of_gt forward)
    rw [rate_of_leg _ (above nonneg slow), OrderedFieldFacts.div_def]
    simp only [pmul]
    calc _ = wait * ((turnOf 1 stretch).x * (turnOf 1 stretch).x⁻¹) := by constructive_ring
      _ = _ := by rw [inverse, Fraction.mul_one]

/-- The two legs are what they are called. -/
theorem slow_leg_is_at_slow_voltage : AtSlowVoltage slowLeg slowTicks := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem fast_leg_is_at_fast_voltage : AtFastVoltage fastLeg fastTicks := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The pass.** Plain words: let every thing that runs steadily be a crowd of arrows, alike for whoever goes along with it. Read its clock along time and its stripes along space, off one and the same crowd. Then moving clocks run slow by the measured amount, and electrons have stripes of the measured spacing, slow ones and fast ones. It rests on the crowd rule, proposed and under review, and on what the page lists as put in. -/
theorem level_ground_test_is_met_if_things_run_as_crowds_of_arrows {K : Type} [Lean.Grind.CommRing K] {turn : Fraction → K} (turns : TurnsAnArrow turn) {mark : V → Fraction}
    (same : SameForEveryObserver 1 1 mark) (adds : AddsAtRest (· + ·) 0 mark) (one : mark tick = 1) {perTime perPlace : V → Fraction} (read : ReadOffOneCrowd turn mark perTime perPlace) :
    MeetsLevelGroundTest perTime perPlace := by
  have readings {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) : perTime leg = ticks / leg.x ∧ perPlace leg = leg.y / ticks := by
    have ⟨crowd, alike, turned, there, time, space⟩ := read leg ticks whole
    have ⟨clock, stagger⟩ := crowd_has_one_slowing_and_one_stagger speed_of_light_is_one turns whole same adds one alike turned there time space
    exact ⟨clock, by rw [stagger]; constructive_ring⟩
  refine ⟨moving_clock_target_is_met_by_one_tick_in_time_of_leg fun stretch positive => ?_, ?_, fun leg ticks going => ?_, fun leg ticks going => ?_⟩
  · rw [(readings (leg_of_mover_is_one_tick positive)).1]; rfl
  · unfold slowStripe
    rw [(readings slow_leg_is_at_slow_voltage.whole).2]
    decide +kernel
  · rw [(readings going.whole).2]
    have ⟨lower, upper⟩ := square_lies_between_squares_of_bounds (by decide +kernel) going.least going.most
    have square := square_of_stagger_with_speed_of_light_one going.whole
    exact stripe_lies_between_bounds (stagger_is_above_nought going.whole going.rightward) square
      (least := (1 + shareOfVoltage (54 * (999999 / 1000000))) * (1 + shareOfVoltage (54 * (999999 / 1000000))) - 1) (most := (1 + shareOfVoltage (54 * (1000001 / 1000000))) * (1 + shareOfVoltage (54 * (1000001 / 1000000))) - 1)
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [(readings going.whole).2]
    have ⟨lower, upper⟩ := square_lies_between_squares_of_bounds (by decide +kernel) going.least going.most
    have square := square_of_stagger_with_speed_of_light_one going.whole
    exact stripe_lies_between_bounds (stagger_is_above_nought going.whole going.rightward) square
      (least := (1 + shareOfVoltage (50000 * (999999 / 1000000))) * (1 + shareOfVoltage (50000 * (999999 / 1000000))) - 1) (most := (1 + shareOfVoltage (50000 * (1000001 / 1000000))) * (1 + shareOfVoltage (50000 * (1000001 / 1000000))) - 1)
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 3. The rivals

Each rival is a pair of readings. `crowd_exists_with_any_slowing_and_any_stagger` writes down a crowd of arrows for each of A, B, C and E. The voltage guard for line 3 is 49.5 to 50.5 kilovolts. -/

/-- An electron at any voltage that the source's "about 50 kilovolts" may mean. -/
abbrev AboutFiftyKilovolts (leg : V) (ticks : Nat) : Prop := SetGoingBetween 49500 50500 leg ticks

/-- What a rival does that only fast electrons catch: at 54 volts its stripes are inside the measured window, and at every voltage about 50 kilovolts they miss every one of the measured wavelengths by more than one percent. -/
def CaughtByFastElectronsAlone (perPlace : V → Nat → Fraction → Prop) : Prop :=
  (∀ leg ticks stagger, AtSlowVoltage leg ticks → perPlace leg ticks stagger → 162 ≤ ticksOfOneTurn / stagger ∧ ticksOfOneTurn / stagger ≤ 172) ∧
  ∀ leg ticks stagger, AboutFiftyKilovolts leg ticks → perPlace leg ticks stagger → MissesFastElectrons (ticksOfOneTurn / stagger)

/-- The time of a tick is more than nought, and one over it is the clock's rate. -/
theorem rate_times_time_of_tick_equal_one {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) : ticks / leg.x * (leg.x / ticks) = 1 := by
  have i1 := OrderedFieldFacts.mul_inv_cancel (ticks : Fraction) (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.2 whole.1))
  have i2 := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt whole.2.1)
  simp only [OrderedFieldFacts.div_def]
  calc _ = ((ticks : Fraction) * (ticks : Fraction)⁻¹) * (leg.x * leg.x⁻¹) := by constructive_ring
    _ = 1 := by rw [i1, i2]; decide +kernel

/-- The square of the speed, y/x, is one less the square of the clock's rate, and the rate lies between one over the two bounds. -/
theorem square_of_speed_lies_between_bounds {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) {least most : Fraction} (positive : 0 < least) (from_below : least ≤ leg.x / ticks) (from_above : leg.x / ticks ≤ most) :
    1 - 1 / least * (1 / least) ≤ leg.y / leg.x * (leg.y / leg.x) ∧ leg.y / leg.x * (leg.y / leg.x) ≤ 1 - 1 / most * (1 / most) := by
  have square := square_of_ticks_equal_time_square_less_place_square speed_of_light_is_one whole
  have product := rate_times_time_of_tick_equal_one whole
  have inverse := OrderedFieldFacts.mul_inv_cancel leg.x (OrderedFieldFacts.ne_of_gt whole.2.1)
  have rate_pos : 0 < ticks / leg.x := by rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.natCast_pos.2 whole.1) (OrderedFieldFacts.inv_pos.mpr whole.2.1)
  have speed_is : leg.y / leg.x * (leg.y / leg.x) = 1 - ticks / leg.x * (ticks / leg.x) := by
    simp only [OrderedFieldFacts.div_def]
    calc _ = (leg.x * leg.x⁻¹) * (leg.x * leg.x⁻¹) - (leg.x * leg.x - 1 * (leg.y * leg.y)) * (leg.x⁻¹ * leg.x⁻¹) := by constructive_ring
      _ = _ := by rw [inverse, square]; constructive_ring
  rw [speed_is]
  generalize (ticks : Fraction) / leg.x = r at *
  generalize leg.x / (ticks : Fraction) = a at *
  have most_pos : 0 < most := OrderedFieldFacts.lt_of_lt_of_le positive (OrderedFieldFacts.le_trans from_below from_above)
  have il := OrderedFieldFacts.mul_inv_cancel least (OrderedFieldFacts.ne_of_gt positive)
  have im := OrderedFieldFacts.mul_inv_cancel most (OrderedFieldFacts.ne_of_gt most_pos)
  have low : 1 / most ≤ r := by
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := most) ?_ most_pos
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left from_above (OrderedFieldFacts.le_of_lt rate_pos)
    rw [product] at this
    calc 1 / most * most = most * most⁻¹ := by rw [OrderedFieldFacts.div_def]; constructive_ring
      _ = 1 := im
      _ ≤ _ := this
  have high : r ≤ 1 / least := by
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := least) ?_ positive
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left from_below (OrderedFieldFacts.le_of_lt rate_pos)
    rw [product] at this
    calc r * least ≤ 1 := this
      _ = least * least⁻¹ := il.symm
      _ = 1 / least * least := by rw [OrderedFieldFacts.div_def]; constructive_ring
  have nonneg : 0 ≤ 1 / most := by rw [OrderedFieldFacts.div_def, Fraction.one_mul]; exact OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr most_pos)
  have ⟨lower, upper⟩ := square_lies_between_squares_of_bounds nonneg low high
  constructor <;> constructive_linarith

/-- **A. Right slowing, stagger v** in place of v/√(1 - v²). It breaks the one count, and only the fast electrons see it. -/
theorem stagger_equal_speed_is_caught_by_fast_electrons_alone : CaughtByFastElectronsAlone fun leg _ stagger => stagger = leg.y / leg.x := by
  have positive {leg : V} {ticks : Nat} {low high : Fraction} (going : SetGoingBetween low high leg ticks) : 0 < leg.y / leg.x := by
    rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos going.rightward (OrderedFieldFacts.inv_pos.mpr going.whole.2.1)
  refine ⟨fun leg ticks stagger going rule => ?_, fun leg ticks stagger going rule => Or.inr ?_⟩ <;> subst rule
  · have ⟨lower, upper⟩ := square_of_speed_lies_between_bounds going.whole (by decide +kernel) going.least going.most
    exact stripe_lies_between_bounds (positive going) rfl lower upper (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have ⟨lower, upper⟩ := square_of_speed_lies_between_bounds going.whole (by decide +kernel) going.least going.most
    exact OrderedFieldFacts.lt_of_lt_of_le (b := 584 / 100) (by decide +kernel) (stripe_lies_between_bounds (high := 600 / 100) (positive going) rfl lower upper (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

/-- The square of a stagger that is some number of times the count's. -/
theorem square_of_stagger_times_a_number {leg : V} {ticks : Nat} (whole : WholeTicks 1 leg ticks) (times : Fraction) : times * (leg.y / ticks) * (times * (leg.y / ticks)) = times * times * (leg.x / ticks * (leg.x / ticks) - 1) := by
  rw [← square_of_stagger_with_speed_of_light_one whole]; constructive_ring

/-- **B, first half. A stagger a fiftieth too large.** -/
theorem stagger_fiftieth_larger_is_caught_by_fast_electrons_alone : CaughtByFastElectronsAlone fun leg ticks stagger => stagger = 102 / 100 * (leg.y / ticks) := by
  refine ⟨fun leg ticks stagger going rule => ?_, fun leg ticks stagger going rule => Or.inl ?_⟩ <;> subst rule
  all_goals
    have ⟨lower, upper⟩ := square_lies_between_squares_of_bounds (by decide +kernel) going.least going.most
    have positive := OrderedFieldFacts.mul_pos (show (0 : Fraction) < 102 / 100 by decide +kernel) (stagger_is_above_nought going.whole going.rightward)
    have lower := OrderedFieldFacts.mul_le_mul_of_nonneg_left lower (show (0 : Fraction) ≤ 102 / 100 * (102 / 100) by decide +kernel)
    have upper := OrderedFieldFacts.mul_le_mul_of_nonneg_left upper (show (0 : Fraction) ≤ 102 / 100 * (102 / 100) by decide +kernel)
  · exact stripe_lies_between_bounds positive (square_of_stagger_times_a_number going.whole _)
      (least := 102 / 100 * (102 / 100) * ((1 + shareOfVoltage (54 * (999999 / 1000000))) * (1 + shareOfVoltage (54 * (999999 / 1000000)))) - 102 / 100 * (102 / 100)) (most := 102 / 100 * (102 / 100) * ((1 + shareOfVoltage (54 * (1000001 / 1000000))) * (1 + shareOfVoltage (54 * (1000001 / 1000000)))) - 102 / 100 * (102 / 100))
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact OrderedFieldFacts.lt_of_le_of_lt (b := 528 / 100) (stripe_lies_between_bounds (low := 5) positive (square_of_stagger_times_a_number going.whole _)
      (least := 102 / 100 * (102 / 100) * ((1 + shareOfVoltage 49500) * (1 + shareOfVoltage 49500)) - 102 / 100 * (102 / 100)) (most := 102 / 100 * (102 / 100) * ((1 + shareOfVoltage 50500) * (1 + shareOfVoltage 50500)) - 102 / 100 * (102 / 100))
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)

/-- **B, second half. A stagger a fiftieth too small.** -/
theorem stagger_fiftieth_smaller_is_caught_by_fast_electrons_alone : CaughtByFastElectronsAlone fun leg ticks stagger => stagger = 100 / 102 * (leg.y / ticks) := by
  refine ⟨fun leg ticks stagger going rule => ?_, fun leg ticks stagger going rule => Or.inr ?_⟩ <;> subst rule
  all_goals
    have ⟨lower, upper⟩ := square_lies_between_squares_of_bounds (by decide +kernel) going.least going.most
    have positive := OrderedFieldFacts.mul_pos (show (0 : Fraction) < 100 / 102 by decide +kernel) (stagger_is_above_nought going.whole going.rightward)
    have lower := OrderedFieldFacts.mul_le_mul_of_nonneg_left lower (show (0 : Fraction) ≤ 100 / 102 * (100 / 102) by decide +kernel)
    have upper := OrderedFieldFacts.mul_le_mul_of_nonneg_left upper (show (0 : Fraction) ≤ 100 / 102 * (100 / 102) by decide +kernel)
  · exact stripe_lies_between_bounds positive (square_of_stagger_times_a_number going.whole _)
      (least := 100 / 102 * (100 / 102) * ((1 + shareOfVoltage (54 * (999999 / 1000000))) * (1 + shareOfVoltage (54 * (999999 / 1000000)))) - 100 / 102 * (100 / 102)) (most := 100 / 102 * (100 / 102) * ((1 + shareOfVoltage (54 * (1000001 / 1000000))) * (1 + shareOfVoltage (54 * (1000001 / 1000000)))) - 100 / 102 * (100 / 102))
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact OrderedFieldFacts.lt_of_lt_of_le (b := 543 / 100) (by decide +kernel) (stripe_lies_between_bounds (high := 6) positive (square_of_stagger_times_a_number going.whole _)
      (least := 100 / 102 * (100 / 102) * ((1 + shareOfVoltage 49500) * (1 + shareOfVoltage 49500)) - 100 / 102 * (100 / 102)) (most := 100 / 102 * (100 / 102) * ((1 + shareOfVoltage 50500) * (1 + shareOfVoltage 50500)) - 100 / 102 * (100 / 102))
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

/-- **E. Right slowing, slow-speed stripes:** s² = 2·(a - 1), as slow-speed quantum theory has it. -/
theorem slow_speed_stripes_are_caught_by_fast_electrons_alone : CaughtByFastElectronsAlone fun leg ticks stagger => 0 < stagger ∧ stagger * stagger = 2 * (leg.x / ticks - 1) := by
  refine ⟨fun leg ticks stagger going ⟨positive, rule⟩ => ?_, fun leg ticks stagger going ⟨positive, rule⟩ => Or.inr ?_⟩ <;> have lower := going.least <;> have upper := going.most
  · exact stripe_lies_between_bounds positive rule (least := 2 * shareOfVoltage (54 * (999999 / 1000000))) (most := 2 * shareOfVoltage (54 * (1000001 / 1000000)))
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact OrderedFieldFacts.lt_of_lt_of_le (b := 545 / 100) (by decide +kernel) (stripe_lies_between_bounds (high := 6) positive rule (least := 2 * shareOfVoltage 49500) (most := 2 * shareOfVoltage 50500)
      (by constructive_linarith) (by constructive_linarith) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

/-- Rival E is not empty: the slow leg has such a stagger, in fractions. -/
theorem slow_speed_stripe_exists : ((5661 * 5661 - 5620 * 5620) / (5661 * 5620) : Fraction) * ((5661 * 5661 - 5620 * 5620) / (5661 * 5620)) = 2 * (slowLeg.x / slowTicks - 1) := by decide +kernel

/-- **C. A crowd alike for whoever stands still.** With no stagger, no distance adds up to one whole turn: there are no stripes, slow or fast. -/
theorem crowd_without_stagger_has_no_stripes (stripe : Fraction) : stripe * 0 ≠ ticksOfOneTurn := by
  rw [Fraction.mul_zero]; exact fun equal => OrderedFieldFacts.lt_irrefl _ (equal ▸ one_turn_takes_some_ticks)

/-- **D. Clocks that never slow.** The moving clock target turns them away, whatever their stripes. -/
theorem clock_that_never_slows_fails_moving_clock_target : ¬ MeetsMovingClockTarget fun _ => 1 := by
  intro ⟨_, _, near, _⟩
  exact absurd (near (17 / 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)

/-! ## 4. Not hollow -/

/-- **The assumptions hold together.** Some mark, some arrows and some pair of readings keep every hypothesis of `level_ground_test_is_met_if_things_run_as_crowds_of_arrows`. The arrow is the dual number of page 4.1.7.8.2: it turns by every share of a tick, in fractions alone, but it never comes round. So this shows only that the hypotheses don't clash. -/
theorem assumptions_hold_together : ∃ (mark : V → Fraction) (perTime perPlace : V → Fraction), TurnsAnArrow smallTurn ∧ SameForEveryObserver 1 1 mark ∧ AddsAtRest (· + ·) 0 mark ∧ mark tick = 1 ∧
    ReadOffOneCrowd smallTurn mark perTime perPlace := by
  have ⟨mark, same, adds, one⟩ := every_mark_is_carried_by_some_rule (M := Fraction) 1 1 (join := (· + ·)) (nothing := 0) (one := 1) (by decide +kernel)
  refine ⟨mark, fun leg => mark leg / leg.x, fun leg => leg.y / mark leg, turnsAnArrow_smallTurn, same, adds, one, fun leg ticks whole => ?_⟩
  have count : mark leg = ticks := by rw [clock_of_straight_run_equal_ticks_times_one_tick speed_of_light_is_one same adds whole, one, Fraction.mul_one]
  have alike := allAlikeForWhoRunsAlong_crowdInStep 1 smallTurn (mark tick) leg ticks
  have turned := turnsWithTheTicks_crowdInStep speed_of_light_is_one turnsAnArrow_smallTurn whole same adds
  refine ⟨_, alike, turned, ⟨⟨0, 0⟩, fun a b equal => ?_⟩, ?_, ?_⟩
  · have here : crowdInStep 1 smallTurn (mark tick) leg ticks ⟨0, 0⟩ = 1 := by
      show smallTurn (mark tick * ((leg.x * 0 - 1 * (leg.y * 0)) / ticks)) = smallTurn 0
      refine congrArg smallTurn ?_
      rw [OrderedFieldFacts.div_def]; constructive_ring
    rw [here] at equal
    calc a = a * 1 := by constructive_ring
      _ = b * 1 := equal
      _ = b := by constructive_ring
  · show ReadsAlongTime smallTurn leg (mark leg / leg.x) _
    rw [count]; exact crowd_read_along_time speed_of_light_is_one whole same adds one turned
  · show ReadsAlongSpace smallTurn (leg.y / mark leg) _
    rw [count, show leg.y / (ticks : Fraction) = 1 * (leg.y / ticks) by constructive_ring]; exact crowd_read_along_space speed_of_light_is_one whole same adds one alike turned

end LevelGroundTest
