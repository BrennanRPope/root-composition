/-
  Tests of Lean_4_1_7_9__LevelGroundTest: the ticks of one whole turn, what a voltage adds, the stripes, the windows' edges, and the rivals' numbers.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_9__LevelGroundTest

open LevelGroundTest SpeedRuler Moves

-- One whole turn is the electron's wavelength at rest, 2.426310 picometres (the Compton wavelength in tables).
#guard 2426310 / 1000000 < ticksOfOneTurn ∧ ticksOfOneTurn < 2426311 / 1000000
-- The electron's rest energy is 510,999 electronvolts, so that many volts add between 1 and one part in 100,000 more. No volts add nothing.
#guard 1 < shareOfVoltage 511000 ∧ shareOfVoltage 510998 < 1 ∧ shareOfVoltage 0 = 0

-- A leg of time 5 and place 3 is four ticks: each takes 5/4. That is between what 0 and 511,000 volts give, 1 and 2, and not between 0 and 1,000 volts.
#guard TicksAlongAPath.WholeTicks 1 ⟨5, 3⟩ 4 ∧ (5 / 4 : Fraction) ≤ 1 + shareOfVoltage 511000 ∧ ¬ (5 / 4 : Fraction) ≤ 1 + shareOfVoltage 1000
-- The two electrons' legs: time squared less place squared is their ticks squared.
#guard slowLeg.x * slowLeg.x - slowLeg.y * slowLeg.y = (slowTicks : Fraction) * slowTicks ∧ fastLeg.x * fastLeg.x - fastLeg.y * fastLeg.y = (fastTicks : Fraction) * fastTicks

-- A stagger of one leaves stripes of 2.4263 picometres, rounded up to 3. One of a hundredth, 242.6, so 243. The count's own at 54 volts, 166.89, so 167.
#guard slowStripe (fun _ => 1) = 3 ∧ slowStripe (fun _ => 1 / 100) = 243 ∧ slowStripe (fun leg => leg.y / slowTicks) = 167

-- The slow window's edges are in, and one step past them is out.
#guard [161, 162, 172, 173].map (fun picometres => decide (MeetsSlowElectronTarget picometres)) = [false, true, true, false]

instance (stripe : Fraction) : Decidable (AgreesWithFastElectrons stripe) := inferInstanceAs (Decidable (_ ∧ _))
instance (stripe : Fraction) : Decidable (MissesFastElectrons stripe) := inferInstanceAs (Decidable (_ ∨ _))
-- One percent of 5.373 is 0.054. The count's 5.355 agrees. At 5.31 and 5.43 it is past the line, and 5.32 and 5.42 are inside it.
#guard ([5355 / 1000, 532 / 100, 542 / 100, 531 / 100, 543 / 100] : List Fraction).map (fun stripe => decide (AgreesWithFastElectrons stripe)) = [true, true, true, false, false]
#guard ([5355 / 1000, 532 / 100, 542 / 100, 531 / 100, 543 / 100] : List Fraction).map (fun stripe => decide (MissesFastElectrons stripe)) = [false, false, false, true, true]
-- At 50,000 volts: the count's stripe agrees, and rival A's, with stagger y/x, misses.
#guard AgreesWithFastElectrons (ticksOfOneTurn / (fastLeg.y / fastTicks)) ∧ MissesFastElectrons (ticksOfOneTurn / (fastLeg.y / fastLeg.x))
