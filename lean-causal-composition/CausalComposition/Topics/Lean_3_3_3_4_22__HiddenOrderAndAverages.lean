/-
  3.3.3.4.22 A hidden order, and averages over many runs
  ======================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_22__hidden-order-and-averages/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Core result 2.11 rested on ensemble additivity until Dec 29, 2026: a tick adds member by member over the readings a far frame leaves. Each of those readings is itself an average over what the state still allows (`OwnZeroTick.pairReading`), and the pull acts on that average.
  Every average here is an average of counts of steps (`StepCoords.toSteps`). On dial zero these are the values' own averages; on other dials they are not.
  1. `tick_hides_order_if_and_only_if_pair_tick_local`: for any pull with its own zero, on every dial, a hidden order is 2.11's second condition as it was written then.
  2. `tick_hides_order_if_and_only_if_tick_keeps_average`: and it says that the tick of an average is the average of the ticks.
  3. The bounds. `hidesItsOrderOn_even_tick_pullBetweenSteps`, `not_hidesItsOrder_tick_pullBetweenSteps`: asked of single readings only, a hidden order says nothing about a rule on averages. `variance_of_left_gap_in_flat_and_joined_frame`: a second thing that a rule on averages could read, shown as far as its values. `average_of_pulls_never_shows_far_frame`: if a run averages the pulls instead, ensemble additivity holds for every pull, bent ones too (`not_hidesItsOrder_tick_squaredGap`). `not_keepsAverage_larger_clock`, `not_keepsAverage_oddOrEven`: without a clock that coasts, averages ask for more than a hidden order.

  Nothing here assumes that a pull sends no signal, or ensemble additivity.
-/
import CausalComposition.Topics.Lean_3_3_3_4_21__HiddenOrderGivesThePull

namespace HiddenOrderAndAverages

open OwnZeroTick HiddenOrderGivesThePull

variable {X : Type}

/-! ## A. Core result 2.11's own condition -/

/-- **A hidden order is ensemble additivity, as 2.11 had it until Dec 29, 2026.** Plain words: use a clock's tick at two far-apart ends. Nobody can tell which end ticked first exactly when the pull adds up the same over the runs, whichever way the far cell was read. In each run the pull acts on the average gap that the far reading left. Formally: `HidesItsOrder (tick D P) ↔ LocalPairTick (s ∘ P e ∘ s⁻¹)`, the second being word for word the condition of `OwnZeroTick.pull_is_meeting_local_on`. -/
theorem tick_hides_order_if_and_only_if_pair_tick_local {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) : HidesItsOrder (tick D P) ↔ LocalPairTick (pullInSteps D P) :=
  (tick_hides_order_if_and_only_if_pull_has_no_signal zero).trans ((localPairTick_iff_steeredPairNoSignal _).trans (steeredPairNoSignal_iff_pairNoSignal _)).symm

/-! ## B. Averaging and ticking trade places -/

/-- **An average of runs, taken over their counts of steps.** Plain words: count each reading in steps, and average the counts. On dial zero that is the average of the values. On other dials it isn't: on dial 1 with step 1 the values 0, 1, 3 stand at the counts 0, 1, 2, so the average of 0 and 3 is 1, and not one and a half. Formally: for each reading i, (number of runs) · s(average i) = Σ s(run i). It is an average that lands on a step. -/
def IsAverageOfRuns {ι : Type} (D : StepCoords X) (runs : List (ι → X)) (average : ι → X) : Prop := ∀ i, (runs.length : Int) * D.toSteps (average i) = (runs.map fun run => D.toSteps (run i)).sum

/-- **Averaging trades places with a rule.** Plain words: first average the runs and then use the rule, or use the rule in each run and then average. It comes to the same. -/
def KeepsAverage {ι : Type} (D : StepCoords X) (f : (ι → X) → X) : Prop := ∀ runs average, IsAverageOfRuns D runs average → (runs.length : Int) * D.toSteps (f average) = (runs.map fun run => D.toSteps (f run)).sum

/-- **A tick hides its order exactly when averaging trades places with it.** Plain words: a clock whose entries are averages over many runs ticks by the same rule as each run's clock, exactly when nobody can tell which of two far-apart ends ticked first. -/
theorem tick_hides_order_if_and_only_if_tick_keeps_average {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) : HidesItsOrder (tick D P) ↔ KeepsAverage D (tick D P) := by
  refine (tick_hides_order_if_and_only_if_pull_has_no_signal zero).trans ⟨fun quiet runs average is_average => ?_, fun trades => ?_⟩
  · have ⟨q, n, m, line⟩ : ∃ q n m, ∀ d d', pullInSteps D P (d, d') = q + d * n + d' * m := ⟨_, _, _, pairNoSignal_affine _ quiet⟩
    have summed : ∀ list : List (Read → X), (list.map fun run => D.toSteps (tick D P run)).sum = (list.length : Int) * q + (2 - n - m) * (list.map fun run => D.toSteps (run .now)).sum - (list.map fun run => D.toSteps (run .before)).sum + n * (list.map fun run => D.toSteps (run .left)).sum + m * (list.map fun run => D.toSteps (run .right)).sum := by
      intro list
      induction list with
      | nil => show (0 : Int) = 0 * q + (2 - n - m) * 0 - 0 + n * 0 + m * 0; constructive_ring
      | cons run rest rest_summed =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [rest_summed, toSteps_tick zero, line]
        rw [show ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 from rfl]; constructive_ring
    rw [summed, ← is_average, ← is_average, ← is_average, ← is_average, toSteps_tick zero, line]; constructive_ring
  · refine pairNoSignal_of_midpoints _ fun c c' a a' => ?_
    let level (d d' : Int) : Read → X := fun i => match i with | .before => D.ofSteps 0 | .now => D.ofSteps 0 | .left => D.ofSteps d | .right => D.ofSteps d'
    have h := trades [level (c + a) (c' + a'), level (c - a) (c' - a')] (level c c') fun i => by
      cases i <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, level, D.to_of] <;> show (2 : Int) * _ = _ <;> constructive_ring
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toSteps_tick zero, level, D.to_of, Int.sub_zero] at h
    change (2 : Int) * _ = _ at h
    constructive_linarith

/-! ## C. Single readings only: what slips through -/

/-- A pull that takes one step too many on odd gaps. With entries counted in half steps, a single reading is even, and an odd gap is an average that falls between two steps. -/
def pullBetweenSteps (x l _r : Int) : Int := (l - x) + (l - x) % 2

/-- **The order is hidden on single readings.** As `HidesItsOrder`, but asked only of tables whose entries are all readings that one run can have. -/
def HidesItsOrderOn {ι : Type} (single : X → Prop) (f : (ι → X) → X) : Prop := ∀ T : ι → ι → X, (∀ near far, single (T near far)) → f (fun far => f fun near => T near far) = f fun near => f (T near)

/-- **Asked of every table, it is the hidden order itself.** -/
theorem hidesItsOrder_iff_hidesItsOrderOn_true {ι : Type} {f : (ι → X) → X} : HidesItsOrder f ↔ HidesItsOrderOn (fun _ => True) f := ⟨fun hidden T _ => hidden T, fun hidden T => hidden T fun _ _ => trivial⟩

/-- It is a pull with its own zero: it reads only the gap. -/
theorem keepsZero_pullBetweenSteps : KeepsZero intSteps pullBetweenSteps := fun c x l r => by
  show (c + l - (c + x)) + (c + l - (c + x)) % 2 = (l - x) + (l - x) % 2
  rw [show c + l - (c + x) = l - x by constructive_ring]

/-- **Asked of single readings only, a hidden order leaves the averages free.** Plain words: count in half steps, so that every single reading is even. On every table of single readings this tick hides its order. But the average of the readings 0 and 2 is 1, and there the pull is 2, not the 1 that the two pulls 0 and 2 average to. -/
theorem hidesItsOrderOn_even_tick_pullBetweenSteps : HidesItsOrderOn (· % 2 = 0) (tick intSteps pullBetweenSteps) := fun T single => by
  have even_gap (w : Read → Int) (single : ∀ i, w i % 2 = 0) : tick intSteps pullBetweenSteps w = w .now - w .before + w .left := by
    show (w .now + (w .now + -(w .before))) + ((w .left - w .now) + (w .left - w .now) % 2) = _
    rw [Int.sub_emod, single, single]; show _ + (_ + 0) = _; constructive_ring
  have even_next (w : Read → Int) (single : ∀ i, w i % 2 = 0) : tick intSteps pullBetweenSteps w % 2 = 0 := by
    rw [even_gap w single, Int.add_emod, Int.sub_emod, single, single, single]; rfl
  rw [even_gap _ fun far => even_next _ fun near => single near far, even_gap _ fun near => even_next _ (single near)]
  simp only [even_gap _ (single _), even_gap (fun near => T near _) fun near => single near _]; constructive_ring

/-- **And on a table with averages in it the order shows.** -/
theorem not_hidesItsOrder_tick_pullBetweenSteps : ¬ HidesItsOrder (tick intSteps pullBetweenSteps) := fun hidden =>
  absurd (pairNoSignal_affine _ ((tick_hides_order_if_and_only_if_pull_has_no_signal keepsZero_pullBetweenSteps).1 hidden) 2 0) (by decide)

/-- **The variance of the left neighbour's gap** in a state, its spread: the average of its square, less the square of its average. -/
def varianceOfLeftGap (c a : Int) (state : PairRecord) : Int :=
  pairReading ⟨(c + a) * (c + a), (c + a) * (c + a), (c - a) * (c - a), (c - a) * (c - a)⟩ state - pairReading (leftDisp c a) state * pairReading (leftDisp c a) state

/-- **The spread, for two far readings.** Plain words: when each run's neighbours have one definite value, the spread is nothing. When the far reading ties the neighbours together, two of the four runs have a spread of a². So a pull that read the spread would act on something that no single reading shows and that the far reading changes. -/
theorem variance_of_left_gap_in_flat_and_joined_frame (c a : Int) : pairFrameFlat.map (varianceOfLeftGap c a) = [0, 0, 0, 0] ∧ pairFrameJoined.map (varianceOfLeftGap c a) = [a * a, a * a, 0, 0] := by
  have square : ((c + a) * (c + a) + (c - a) * (c - a)) / 2 = c * c + a * a := half_of _ _ (by constructive_ring)
  have middle : (c + a + (c - a)) / 2 = c := half_of _ _ (by constructive_ring)
  simp [pairFrameFlat, pairFrameJoined, varianceOfLeftGap, pairReading, leftDisp, square, middle]
  constructive_ring

/-! ## D. The average of the pulls -/

/-- **The average of the pulls,** counted in half steps so that it stays whole: the pull acts on each possible pair of gaps, and the results are averaged over what the state still allows. -/
def averageOfPullsInHalfSteps (Q : Int × Int → Int) (c c' a b : Int) (state : PairRecord) : Int :=
  pairReading ⟨2 * Q (c + a, c' + b), 2 * Q (c + a, c' - b), 2 * Q (c - a, c' + b), 2 * Q (c - a, c' - b)⟩ state

/-- **The average of the pulls never shows the far frame, whatever the pull is.** Plain words: if a run pulls on each possibility and averages the results, instead of pulling on the average, then the totals over the runs agree for every pull, bent ones too. So on that reading ensemble additivity says nothing about the pull. It is `OwnZeroTick.expectedValue_noSignal` for a record of two neighbours, read in the flat and in the joined frame. -/
theorem average_of_pulls_never_shows_far_frame (Q : Int × Int → Int) (c c' a b : Int) :
    (pairFrameFlat.map (averageOfPullsInHalfSteps Q c c' a b)).sum = (pairFrameJoined.map (averageOfPullsInHalfSteps Q c c' a b)).sum := by
  have half : (2 * Q (c + a, c' + b) + 2 * Q (c - a, c' - b)) / 2 = Q (c + a, c' + b) + Q (c - a, c' - b) := half_of _ _ (by constructive_ring)
  simp [pairFrameFlat, pairFrameJoined, averageOfPullsInHalfSteps, pairReading, half]
  constructive_ring

/-- The pull that is the square of the left gap. -/
def squaredGap (x l _r : Int) : Int := (l - x) * (l - x)

/-- It is a pull with its own zero: it reads only the gap. -/
theorem keepsZero_squaredGap : KeepsZero intSteps squaredGap := fun c x l r => by
  show (c + l - (c + x)) * (c + l - (c + x)) = (l - x) * (l - x); constructive_ring

/-- **A bent pull shows its order, though its averages add up.** By `average_of_pulls_never_shows_far_frame` the totals of the squared gap never show the far frame. Its tick still shows which end went first. So the average of the pulls doesn't lead back to a hidden order on single readings. -/
theorem not_hidesItsOrder_tick_squaredGap : ¬ HidesItsOrder (tick intSteps squaredGap) := fun hidden =>
  absurd (pairNoSignal_affine _ ((tick_hides_order_if_and_only_if_pull_has_no_signal keepsZero_squaredGap).1 hidden) 2 0) (by decide)

/-! ## E. Without a clock that coasts -/

/-- **Averages catch the larger clock.** "Take the larger of my clock and my left neighbour's" hides its order on every table (`larger_clock_hides`). Average the runs (0, 2) and (2, 0): the rule gives 1 on the average and 2 in each run. -/
theorem not_keepsAverage_larger_clock : ¬ KeepsAverage intSteps (fun w : Place → Int => max (w .cell) (w .left)) := fun trades => by
  have h := trades [fun i => match i with | .cell => 0 | .left => 2 | .right => 0, fun i => match i with | .cell => 2 | .left => 0 | .right => 0] (fun i => match i with | .cell => 1 | .left => 1 | .right => 0) fun i => by cases i <;> decide
  exact absurd h (by decide)

/-- **Averages catch odd or even too.** It hides its order as a bare pull (`hidesItsOrder_oddOrEven_and_not_pairNoSignal`). Average the gaps 0 and 2: the rule gives 1 on the average and 0 in each run. -/
theorem not_keepsAverage_oddOrEven : ¬ KeepsAverage intSteps (atPlaces oddOrEven) := fun trades => by
  have h := trades [fun _ => 0, fun i => match i with | .cell => 0 | .left => 2 | .right => 0] (fun i => match i with | .cell => 0 | .left => 1 | .right => 0) fun i => by cases i <;> decide
  exact absurd h (by decide)

end HiddenOrderAndAverages
