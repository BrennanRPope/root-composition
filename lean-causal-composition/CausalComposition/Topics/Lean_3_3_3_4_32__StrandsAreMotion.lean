/-
  3.3.3.4.32 Does each strand add the same bit of motion to its clock?
  ====================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_32__strands-are-motion/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A clock made of strands: how far it moves in a tick goes by how many strands stand in its cell, and a tick may bring strands over or take some away (`MadeOfStrands`). Its step keeps its own zero and motion (`KeepsZeroAndMotion`, axioms 2b and 2c). Nothing is said about how the motion goes by the count.

  1. `motion_gained_is_same_for_any_count`: what the strands that come over add to the motion is the clock's pull, and it is the same however many stood there.
  2. `crowd_draws_no_more_when_strands_are_kept`: if a tick makes no strand and loses none, then at the same readings as many strands come over whoever stands by. A cell's neighbours read what its hand shows, and it doesn't show how many stand there.
  3. `strands_are_motion_when_strands_are_kept`: then, if some gaps bring one strand to an empty cell and the pull isn't always nought (axiom 3b), each strand adds the same bit of motion to its clock, and not nought: the candidate sentence of 3.3.3.4.31. In between stands an equivalence, `strands_are_motion_if_and_only_if_crowd_draws_no_more`.
  4. `pulls_cancel_round_ring_when_strands_are_kept`: for the clocks, what one gains in motion its neighbours lose.
  5. `clock_made_of_strands_that_are_not_motion`: a clock that meets all of this but that its strands are kept, and the sentence fails for it. Its crowd doubles. In general, if a crowd draws k more for each that stands there, the motion counts the steps of dial k that built the crowd (`motion_counts_steps_when_more_come_to_a_crowd`).
  6. `clock_made_of_kept_strands_meets_all_conditions`: a clock that does meet all of this, so the conditions hold together.
  7. `some_two_strands_get_a_turn_when_pull_is_not_always_nought`: that the pull isn't always nought gives, by itself, a turn for some two strands.

  Of the pull this uses only that it isn't always nought. Not used: the clock net's rule or its sine, core result 2.11's straight pull, a hidden order, or a turn for each two strands.
-/
import CausalComposition.Topics.Lean_3_3_3_4_31__TurnForEachTwoStrands

namespace StrandsAreMotion

open HiddenOrderGivesThePull OwnZeroTick TurnForEachTwoStrands

variable {X : Type}

/-- How far a clock moved from one value to the next, counted in its steps. -/
def moved (D : StepCoords X) (before now : X) : Int := D.toSteps now - D.toSteps before

/-- **A clock made of strands.** Plain words: how far the clock moves in a tick goes by how many strands stand in its cell, and by nothing else. A tick may bring strands over or take some away, by what the clock and its neighbours show now and by how many stand there (`after`). The next move goes by the new count. A cell can't give what it hasn't got, so this is asked only where enough strands stand there for the tick (`needed`). -/
def MadeOfStrands (D : StepCoords X) (step : X → X → X → X → X) (motion : Nat → Int) (after : Nat → X → X → X → Nat) (needed : X → X → X → Nat) : Prop :=
  ∀ count before now left right, needed now left right ≤ count → moved D before now = motion count → moved D now (step before now left right) = motion (after count now left right)

/-- **Each strand adds the same bit of motion to its clock, and not nought.** Plain words: strands standing by, however many, show in nothing but a zero of the cell's own that runs, and each strand more does make it run faster or slower. (By 3.3.3.4.31 the first half says that each two strands get one and the same turn, so each strand more changes the rate by as much.) This is the candidate sentence of 3.3.3.4.31. It isn't an axiom. -/
def StrandsAreItsMotion (marks : Nat → Int) : Prop :=
  (∀ standing_by : Nat, DifferByOwnZero marks fun strands => marks (strands + standing_by)) ∧ ∀ strands, rateAt marks (strands + 1) ≠ rateAt marks strands

/-- **The crowd draws no more.** Plain words: at the same readings, as many strands come over or leave, whoever stands by. Formally: after(count) − count doesn't depend on the count, where enough stand there. -/
def CrowdDrawsNoMore (after : Nat → X → X → X → Nat) (needed : X → X → X → Nat) : Prop :=
  ∀ count other now left right, needed now left right ≤ count → needed now left right ≤ other → after count now left right + other = after other now left right + count

/-- **Strands are kept.** Plain words: on a ring of three cells, where each cell sees the other two, a tick makes no strand and loses none. Three is the smallest ring, and any reading a cell can have of itself and its neighbours is found on one. So this asks for less than keeping strands on every ring. -/
def StrandsAreKept (after : Nat → X → X → X → Nat) (needed : X → X → X → Nat) : Prop :=
  ∀ first second third x y z, needed x z y ≤ first → needed y x z ≤ second → needed z y x ≤ third → after first x z y + after second y x z + after third z y x = first + second + third

/-- **If strands are kept, a crowd draws no more.** Plain words: let one more strand stand by in a cell, with every hand where it was. The neighbours read what the hands show now, so they can't notice, and they do as before. Yet the total is kept, with one strand more in it. So that strand is still in its cell, and it drew nobody along.

*Shape:* lift one of three heights by one and hold the other two. If the sum of what comes out always equals the sum of what goes in, the one that was lifted comes out lifted by one. -/
theorem crowd_draws_no_more_when_strands_are_kept {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (kept : StrandsAreKept after needed) : CrowdDrawsNoMore after needed := fun count other now left right enough enough' => by
  have h := kept count (needed right now left) (needed left right now) now right left enough (Nat.le_refl _) (Nat.le_refl _)
  have h' := kept other (needed right now left) (needed left right now) now right left enough' (Nat.le_refl _) (Nat.le_refl _)
  refine Nat.add_right_cancel (m := after (needed right now left) right now left + after (needed left right now) left right now + (needed right now left + needed left right now)) ?_
  calc after count now left right + other + (after (needed right now left) right now left + after (needed left right now) left right now + (needed right now left + needed left right now))
      = after count now left right + after (needed right now left) right now left + after (needed left right now) left right now + (other + needed right now left + needed left right now) := by constructive_ring
    _ = after other now left right + after (needed right now left) right now left + after (needed left right now) left right now + (count + needed right now left + needed left right now) := by rw [h, h', Nat.add_comm]
    _ = _ := by constructive_ring

/-- **The pull is what the strands bring.** Plain words: a clock with its own zero and motion goes on as it went, but for a pull that reads the gaps to its neighbours. That pull can't read how fast the clock goes. If the clock is made of strands, its motion can only change by strands coming or going. So the strands that come over at given gaps add that pull to the motion, however many stood there before.

*Shape:* the same gaps lift you as high wherever on the curve of the motion you stand. -/
theorem motion_gained_is_same_for_any_count {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {motion : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step motion after needed)
    {count : Nat} {now left right : X} (enough : needed now left right ≤ count) : motion (after count now left right) = motion count + moved D now (step now now left right) := by
  have ⟨P, _, is_tick⟩ := (step_keeps_zero_and_motion_if_and_only_if_tick_of_pull D step).1 keeps
  have reads (before : X) : step before now left right = tick D P (fun i => match i with | .before => before | .now => now | .left => left | .right => right) := is_tick fun i => match i with | .before => before | .now => now | .left => left | .right => right
  have went : moved D (D.ofSteps (D.toSteps now - motion count)) now = motion count := by show D.toSteps now - D.toSteps (D.ofSteps _) = _; rw [D.to_of]; constructive_ring
  rw [← made count _ now left right enough went, reads, reads]
  simp only [moved, tick, D.to_op, StepCoords.undo, D.to_of]; constructive_ring

/-- **A pull gives a turn for two.** Plain words: take a clock made of strands, with its own zero and motion. If its pull isn't always nought (axiom 3b), its motion changes at some tick. Its motion goes by the count, so it goes at two rates, and then some two strands in the cell get a turn that they don't have alone. It isn't said that each two get the same one.

*Shape:* a curve of the motion that is flat everywhere has nowhere to go up. -/
theorem some_two_strands_get_a_turn_when_pull_is_not_always_nought {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {marks : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step (rateAt marks) after needed)
    {still beside other : X} (pulled : step still still beside other ≠ still) : ∃ strands, turnForTwo marks strands ≠ 0 := by
  have gained := motion_gained_is_same_for_any_count keeps made (Nat.le_refl (needed still beside other))
  let count := needed still beside other
  if first : rateAt marks count = rateAt marks 0 then
    if second : rateAt marks (after count still beside other) = rateAt marks 0 then
      refine absurd (D.ext ?_) pulled
      change _ = rateAt marks count + (D.toSteps _ - D.toSteps still) at gained
      rw [second, first] at gained; constructive_linarith
    else
      have ⟨strands, _, turned⟩ := clock_with_two_rates_has_a_turn_for_two second
      exact ⟨strands, turned⟩
  else
    have ⟨strands, _, turned⟩ := clock_with_two_rates_has_a_turn_for_two first
    exact ⟨strands, turned⟩

/-- **Each strand adds the same bit of motion exactly when a crowd draws no more.** Plain words: take a clock made of strands, with its own zero and motion. Say that some gaps bring one strand to an empty cell, and that the clock's pull isn't always nought. How the motion goes by the count is left open. Then each strand adds the same bit of motion, and not nought, exactly when the same gaps bring as many strands over whoever stands by. So a sentence about a clock's motion comes down to one about strands moving over.

*Shape:* each strand is one step up. If the same gaps always bring the same number of strands, and always lift you as high, all the steps are as high: the curve of the motion is a straight stair, and it isn't flat. -/
theorem strands_are_motion_if_and_only_if_crowd_draws_no_more {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {marks : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step (rateAt marks) after needed)
    {now left right : X} (no_strand_needed : needed now left right = 0) (one_strand_more : after 0 now left right = 1) {still beside other : X} (pulled : step still still beside other ≠ still) :
    StrandsAreItsMotion marks ↔ CrowdDrawsNoMore after needed := by
  constructor
  · intro ⟨own_zero, runs⟩ count other here l r enough enough'
    have ⟨turn, one_turn⟩ := (turn_for_two_is_one_for_all_if_and_only_if_more_strands_only_run_zero marks).2 own_zero
    have line : ∀ n : Nat, rateAt marks n = rateAt marks 0 + (n : Int) * turn := rateAt_eq_add_mul one_turn
    have not_nought : turn ≠ 0 := fun nought => runs 0 (by rw [line, line 0, nought]; constructive_ring)
    have h := motion_gained_is_same_for_any_count keeps made enough
    have h' := motion_gained_is_same_for_any_count keeps made enough'
    rw [line, line count] at h
    rw [line, line other] at h'
    have same : ((after count here l r + other : Nat) : Int) * turn = ((after other here l r + count : Nat) : Int) * turn := by
      rw [Int.natCast_add, Int.natCast_add]; constructive_linarith
    exact Int.ofNat.inj (Int.eq_of_mul_eq_mul_right not_nought same)
  · intro draws
    have comes : ∀ count, after count now left right = count + 1 := fun count => by
      have same := draws count 0 now left right (no_strand_needed.symm ▸ Nat.zero_le count) (no_strand_needed.symm ▸ Nat.zero_le 0)
      rw [one_strand_more, Nat.add_zero, Nat.add_comm] at same; exact same
    have each : ∀ strands, rateAt marks (strands + 1) = rateAt marks strands + moved D now (step now now left right) := fun strands => by
      have gained := motion_gained_is_same_for_any_count keeps made (count := strands) (no_strand_needed.symm ▸ Nat.zero_le strands)
      rwa [comes] at gained
    have one_for_all : ∀ strands, turnForTwo marks strands = moved D now (step now now left right) := fun strands => by
      show rateAt marks (strands + 1) - rateAt marks strands = _; rw [each]; constructive_ring
    refine ⟨(turn_for_two_is_one_for_all_if_and_only_if_more_strands_only_run_zero marks).1 ⟨_, one_for_all⟩, fun strands same => pulled (D.ext ?_)⟩
    have nought : moved D now (step now now left right) = 0 := by rw [← one_for_all strands]; show rateAt marks (strands + 1) - rateAt marks strands = 0; rw [same]; constructive_ring
    have flat : ∀ count, rateAt marks count = rateAt marks 0 := fun count => by
      induction count with
      | zero => rfl
      | succ count known => rw [each, nought, known]; constructive_ring
    have gained := motion_gained_is_same_for_any_count keeps made (Nat.le_refl (needed still beside other))
    rw [flat, flat (needed still beside other)] at gained
    have none : D.toSteps (step still still beside other) - D.toSteps still = 0 := by
      show moved D still (step still still beside other) = 0
      constructive_linarith
    constructive_linarith

/-- **Each strand adds the same bit of motion, if strands are kept.** Plain words: take a clock made of strands, with its own zero and motion, whose neighbours see its hand and not its count, and let a tick make no strand and lose none. Say that some gaps bring one strand to an empty cell, and that the clock's pull isn't always nought. Then strands standing by show in nothing but a zero of the cell's own that runs, and each strand more makes it run faster or slower. How the motion goes by the count was left open, and this settles it. -/
theorem strands_are_motion_when_strands_are_kept {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {marks : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step (rateAt marks) after needed) (kept : StrandsAreKept after needed)
    {now left right : X} (no_strand_needed : needed now left right = 0) (one_strand_more : after 0 now left right = 1) {still beside other : X} (pulled : step still still beside other ≠ still) : StrandsAreItsMotion marks :=
  (strands_are_motion_if_and_only_if_crowd_draws_no_more keeps made no_strand_needed one_strand_more pulled).2 (crowd_draws_no_more_when_strands_are_kept kept)

/-- **What one clock gains, its neighbours lose.** Plain words: take a ring of three clocks made of kept strands, where each two strands in a cell get one and the same turn. The pulls add up to nought at every tick, whatever the clocks show. Each strand adds the same bit of motion wherever it stands, and strands only change places. (Asked where some strands stand that could make the tick.) -/
theorem pulls_cancel_round_ring_when_strands_are_kept {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {marks : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step (rateAt marks) after needed) (kept : StrandsAreKept after needed)
    {turn : Int} (one_turn : ∀ strands, turnForTwo marks strands = turn) (x y z : X) : moved D x (step x x z y) + moved D y (step y y x z) + moved D z (step z z y x) = 0 := by
  have line : ∀ n : Nat, rateAt marks n = rateAt marks 0 + (n : Int) * turn := rateAt_eq_add_mul one_turn
  have first := motion_gained_is_same_for_any_count keeps made (Nat.le_refl (needed x z y))
  have second := motion_gained_is_same_for_any_count keeps made (Nat.le_refl (needed y x z))
  have third := motion_gained_is_same_for_any_count keeps made (Nat.le_refl (needed z y x))
  have total : ((after (needed x z y) x z y + after (needed y x z) y x z + after (needed z y x) z y x : Nat) : Int) * turn = ((needed x z y + needed y x z + needed z y x : Nat) : Int) * turn := by
    rw [kept _ _ _ x y z (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)]
  rw [line, line (needed x z y)] at first
  rw [line, line (needed y x z)] at second
  rw [line, line (needed z y x)] at third
  simp only [Int.natCast_add] at total
  constructive_linarith

/-! ## A clock that meets every condition -/

/-- A clock that goes on as it went, and is pulled by both of its gaps, one mark for each mark of gap. -/
def pulledByBothGaps (before now left right : Int) : Int := 2 * now - before + (left - now + (right - now))

/-- The strands that stand in its cell after the tick: one comes over for each mark of gap, and one leaves for each mark the other way. -/
def crowdFollowsGaps (count : Nat) (now left right : Int) : Nat := (count + (left - now + (right - now))).toNat

/-- How many have to stand there, so that those who leave are there to go. -/
def leavingByGaps (now left right : Int) : Nat := (-(left - now + (right - now))).toNat

/-- **There is a clock that meets every condition.** Plain words: this clock has its own zero and motion. It is made of strands, and moves one mark a tick for each strand in its cell. A tick makes no strand and loses none. One gap brings one strand to an empty cell, where none need stand for it, and the clock is pulled. So the conditions of `strands_are_motion_when_strands_are_kept` hold together. -/
theorem clock_made_of_kept_strands_meets_all_conditions :
    KeepsZeroAndMotion intSteps pulledByBothGaps ∧ MadeOfStrands intSteps pulledByBothGaps (rateAt fun strands => (pairsAmong strands : Int)) crowdFollowsGaps leavingByGaps ∧ StrandsAreKept crowdFollowsGaps leavingByGaps ∧
      leavingByGaps 0 1 0 = 0 ∧ crowdFollowsGaps 0 0 1 0 = 1 ∧ pulledByBothGaps 0 0 1 0 ≠ 0 := by
  have counted {count : Nat} {now left right : Int} (enough : leavingByGaps now left right ≤ count) : (crowdFollowsGaps count now left right : Int) = count + (left - now + (right - now)) := by
    have leaves : -(left - now + (right - now)) ≤ (count : Int) := Int.le_trans (Int.self_le_toNat _) (Int.ofNat_le.2 enough)
    exact Int.toNat_of_nonneg (by constructive_linarith)
  have rate (count : Nat) : rateAt (fun strands => (pairsAmong strands : Int)) count = count := by
    show ((pairsAmong count + count : Nat) : Int) - pairsAmong count = count; rw [Int.natCast_add]; constructive_ring
  refine ⟨fun c v b x l r => ?_, fun count before now left right enough went => ?_, fun first second third x y z enough enough' enough'' => ?_, rfl, rfl, by decide⟩
  · show 2 * (c + x) - (c + -v + b) + (c + l - (c + x) + (c + r - (c + x))) = c + v + (2 * x - b + (l - x + (r - x)))
    constructive_ring
  · change now - before = _ at went
    show 2 * now - before + (left - now + (right - now)) - now = _
    rw [rate] at went; rw [rate, counted enough, ← went]; constructive_ring
  · refine Int.ofNat.inj ?_
    show ((_ + _ + _ : Nat) : Int) = ((_ + _ + _ : Nat) : Int)
    simp only [Int.natCast_add]
    rw [counted enough, counted enough', counted enough'']; constructive_ring

/-! ## If a crowd draws more -/

/-- A crowd built up in steps on a dial, here a whole number `more`: one comes, and so many more for each who stands there. -/
def crowdOnDial (more : Nat) : Nat → Nat
  | 0 => 0
  | steps + 1 => crowdOnDial more steps + 1 + more * crowdOnDial more steps

/-- **If a crowd draws more, motion counts the steps.** Plain words: the same clock, but the given gaps bring one strand and so many `more` for each that stands there. Each such step still adds the same motion. So the motion goes by how many steps built the crowd. On dial 0 that is the count. On any other dial the crowd grows by factors while the motion grows by equal steps, as a logarithm does. -/
theorem motion_counts_steps_when_more_come_to_a_crowd {D : StepCoords X} {step : X → X → X → X → X} (keeps : KeepsZeroAndMotion D step) {motion : Nat → Int} {after : Nat → X → X → X → Nat} {needed : X → X → X → Nat} (made : MadeOfStrands D step motion after needed)
    {more : Nat} {now left right : X} (no_strand_needed : needed now left right = 0) (more_come : ∀ count, after count now left right = count + 1 + more * count) (steps : Nat) :
    motion (crowdOnDial more steps) = motion 0 + steps * moved D now (step now now left right) := by
  induction steps with
  | zero => show motion 0 = _; rw [Int.natCast_zero, Int.zero_mul, Int.add_zero]
  | succ steps known =>
    have gained := motion_gained_is_same_for_any_count keeps made (count := crowdOnDial more steps) (no_strand_needed.symm ▸ Nat.zero_le _)
    rw [more_come, known] at gained
    show motion (crowdOnDial more steps + 1 + more * crowdOnDial more steps) = _
    rw [gained, Int.natCast_succ]; constructive_ring

/-- A clock that goes on as it went, and is pulled one mark on when its left neighbour shows one mark more than it does. -/
def pulledByOne (before now left _right : Int) : Int := 2 * now - before + if left - now = 1 then 1 else 0

/-- A crowd that doubles, and one more, at that same reading. At any other nobody moves. -/
def crowdDoubles (count : Nat) (now left _right : Int) : Nat := if left - now = 1 then 2 * count + 1 else count

/-- Marks that add up a rate which goes by how often the crowd doubled. -/
def marksOfDoublings : Nat → Int
  | 0 => 0
  | strands + 1 => marksOfDoublings strands + ((strands + 1).log2 : Int)

/-- **A clock made of strands whose strands don't each add the same.** Plain words: this clock has its own zero and motion, it is made of strands, one gap brings one strand to an empty cell, and it is pulled. But the crowd doubles at that gap. So the clock goes on by how often the crowd doubled, and the sentence fails. It makes strands out of nothing, and that is the one thing it does wrong. -/
theorem clock_made_of_strands_that_are_not_motion :
    KeepsZeroAndMotion intSteps pulledByOne ∧ MadeOfStrands intSteps pulledByOne (rateAt marksOfDoublings) crowdDoubles (fun _ _ _ => 0) ∧ crowdDoubles 0 0 1 0 = 1 ∧ pulledByOne 0 0 1 0 ≠ 0 ∧ ¬ StrandsAreItsMotion marksOfDoublings := by
  have keeps : KeepsZeroAndMotion intSteps pulledByOne := fun c v b x l r => by
    show 2 * (c + x) - (c + -v + b) + (if c + l - (c + x) = 1 then 1 else 0) = c + v + (2 * x - b + if l - x = 1 then 1 else 0)
    rw [show c + l - (c + x) = l - x by constructive_ring]; constructive_ring
  have rate (count : Nat) : rateAt marksOfDoublings count = ((count + 1).log2 : Int) := by
    show marksOfDoublings count + ((count + 1).log2 : Int) - marksOfDoublings count = _; constructive_ring
  have doubled (count : Nat) : (2 * count + 1 + 1).log2 = (count + 1).log2 + 1 := by
    rw [Nat.log2_def (2 * count + 1 + 1), ite_eq_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))), show 2 * count + 1 + 1 = 2 * (count + 1) from rfl, Nat.mul_div_cancel_left _ (Nat.succ_pos 1)]
  have made : MadeOfStrands intSteps pulledByOne (rateAt marksOfDoublings) crowdDoubles (fun _ _ _ => 0) := fun count before now left right _ went => by
    change now - before = _ at went
    show 2 * now - before + (if left - now = 1 then 1 else 0) - now = rateAt marksOfDoublings (if left - now = 1 then 2 * count + 1 else count)
    rw [rate] at went
    split
    · rw [rate, doubled, Int.natCast_succ, ← went]; constructive_ring
    · rw [rate, ← went]; constructive_ring
  refine ⟨keeps, made, rfl, by decide, fun strands_are => ?_⟩
  have same := (strands_are_motion_if_and_only_if_crowd_draws_no_more keeps made (now := 0) (left := 1) (right := 0) rfl rfl (still := 0) (beside := 1) (other := 0) (by decide)).1 strands_are 0 1 0 1 0 (Nat.zero_le _) (Nat.zero_le _)
  exact absurd same (by decide)

end StrandsAreMotion
