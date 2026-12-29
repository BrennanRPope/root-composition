/-
  3.3.3.4.35 A log of events, and what an event with two parties gives to clock readings
  ======================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom, and nothing here rests on a reading of the log.

  The page reads the growing log as made of events, with those who took part as properties and each event with an action (two named readings, adopted).
  That the action turns an arrow is a proposal, under review. This file proves what needs none of them.
  1. Any events, any parties. `events_leave_same_history_in_every_order`: a log of events has one history whoever takes part and whatever the rule, so bent pulls pass.
     `same_view_in_every_order`: what one of them took part in, in order, is the same in every order in which the log can grow.
  2. The shared step. `clocks_that_disagree_once_share_one_tied_step`: read two clocks since the last event they shared. If they disagree by one step at one meeting and agree
     again at the next, the table has exactly one tied step.
  3. What it takes for that step to bind the pull. `page_ticks_hide_order_if_and_only_if_pair_tick_local`: both ticks have to act on that table page by page, and then
     the demand is ensemble additivity again. `no_pull_ticks_as_one_number_on_every_page`: a tick that is one number can't do that.
  4. An action for each event, counted once. `jointAction_equal_own_add_own_minus_action_behind_both`: what two readings share is the action of the events behind both. In one
     small log, with sizes, signs and places chosen by hand, that is exactly one tied step (`jointAction_of_smallLog_equal_oneTiedStep`), and binding the pull asks the same as
     before. `tie_of_shared_turn`: a turn that only the pair gets ties its arrows; the turn is given, and no event stands in the theorem.
-/
import CausalComposition.Topics.Lean_3_3_3_4_34__OneTiedStep
import CausalComposition.Topics.Lean_3_3_3_4_13__OneRecord

namespace LogOfEvents

open HiddenOrderGivesThePull HiddenOrderAndAverages OwnZeroTick OneHiddenOrder OneRecord OneTiedStep

variable {I E V X : Type}

/-! ## 1. Any events, any parties -/

/-- **A log of events.** `takesPart e i`: i took part in event e. `parents e`: the events that e waits for and reads. `rule e`: what e writes, from what its parents
wrote. Who took part is a property of the event. Nobody comes first in it. -/
structure EventLog (I E V : Type) where
  takesPart : E → I → Bool
  parents : E → List E
  rule : E → List V → V

/-- What is written at each of these events, once all of them are written. -/
def allWritten (h : History E V) : List E → Option (List V)
  | [] => some []
  | e :: events => (h e).bind fun v => (allWritten h events).bind fun rest => some (v :: rest)

/-- An event writes once all its parents have, and by its own rule. -/
def EventLog.write (L : EventLog I E V) (e : E) (h : History E V) : Option V := (allWritten h (L.parents e)).map (L.rule e)

/-- One event is a parent of another when the other reads it. -/
def EventLog.Parent (L : EventLog I E V) (p e : E) : Prop := p ∈ L.parents e

theorem exists_eq_some_of_allWritten_eq_some {h : History E V} : ∀ {events : List E} {values : List V}, allWritten h events = some values → ∀ p ∈ events, ∃ v, h p = some v
  | [], _, _, _, among => absurd among List.not_mem_nil
  | e :: events, values, all, p, among => by
    unfold allWritten at all
    cases first : h e with
    | none => rw [first] at all; cases all
    | some v => cases rest : allWritten h events with
      | none => rw [first, rest] at all; cases all
      | some others => cases among with
        | head => exact ⟨v, first⟩
        | tail _ among => exact exists_eq_some_of_allWritten_eq_some rest p among

theorem allWritten_congr {h h' : History E V} : ∀ {events : List E}, (∀ p ∈ events, h p = h' p) → allWritten h events = allWritten h' events
  | [], _ => rfl
  | e :: events, alike => by
    unfold allWritten
    rw [alike e List.mem_cons_self, allWritten_congr fun p among => alike p (List.mem_cons_of_mem e among)]

/-- A log of events reads parents only, whoever takes part. -/
theorem EventLog.write_reads_parents_only (L : EventLog I E V) : ReadsParentsOnly L.Parent L.write where
  waits e h v written p parent := by
    cases all : allWritten h (L.parents e) with
    | none => rw [EventLog.write, all] at written; cases written
    | some values => exact exists_eq_some_of_allWritten_eq_some all p parent
  reads e h h' alike := congrArg (Option.map (L.rule e)) (allWritten_congr alike)

variable [DecidableEq E]

/-- **A log of events is the same in every order, whoever takes part and whatever the rule.** Plain words: events may have one party, two or many, and what they write
may follow a straight pull or a bent one. Nobody can tell in which order far-apart events were written. So being made of events doesn't make a pull straight.
Formally: 4.4.38's `same_history_in_every_order` for `EventLog.write`, with no condition on `takesPart` or `rule`. -/
theorem events_leave_same_history_in_every_order (L : EventLog I E V) {l l' : List E} {h h' : History E V} (grown : Grows L.write l h) (grown_in_other_order : Grows L.write l' h')
    (finished : Finished L.write h) (finished_in_other_order : Finished L.write h') : h = h' := same_history_in_every_order L.write_reads_parents_only grown grown_in_other_order finished finished_in_other_order

/-- **What one of them went through:** the events it took part in, in the order in which they were written. A view of the log and not a log of its own. The list l has
the latest birth first. -/
def EventLog.view (L : EventLog I E V) (i : I) (l : List E) : List E := l.reverse.filter fun e => L.takesPart e i

/-- **Everyone's view is the same in every order.** Plain words: take one who took part in some events, and let any two of those events be one before the other, as
steps through time are. Then what it went through, and in what order, doesn't depend on the order in which the log was written. So no shared clock is needed to say
what happened to each. Shape: many lines through one net of events. The order of drawing changes; no line does. Formally: if the events of i are comparable under
`Before L.Parent`, two finished logs of one rule give `L.view i l = L.view i l'`. -/
theorem same_view_in_every_order (L : EventLog I E V) (i : I) {l l' : List E} {h h' : History E V} (grown : Grows L.write l h) (grown_in_other_order : Grows L.write l' h')
    (finished : Finished L.write h) (finished_in_other_order : Finished L.write h')
    (line : ∀ e e', L.takesPart e i = true → L.takesPart e' i = true → e = e' ∨ Before L.Parent e e' ∨ Before L.Parent e' e) : L.view i l = L.view i l' := by
  have R := L.write_reads_parents_only
  have same : l.reverse.Perm l'.reverse := (List.reverse_perm l).trans ((OutsideTheFuture.same_members_perm (born_once grown) (born_once grown_in_other_order)
    (same_events_in_every_order R grown grown_in_other_order finished finished_in_other_order)).trans (List.reverse_perm l').symm)
  have ordered {m : List E} {k : History E V} (g : Grows L.write m k) : (L.view i m).Pairwise fun x y => ¬ Before L.Parent y x := (ancestors_come_first R g).filter _
  refine List.Perm.eq_of_pairwise (fun a b ha hb ab ba => ?_) (ordered grown) (ordered grown_in_other_order) (same.filter _)
  exact (line a b (List.mem_filter.1 ha).2 (List.mem_filter.1 hb).2).elim id fun far => far.elim (absurd · ba) (absurd · ab)

/-! ## 2. The shared step: two clocks read since they last met -/

/-- **Two clocks read since they last met.** Plain words: nobody can hold far-apart clocks side by side. What can be said is how far each has gone on since the last
event they shared, and that one is ahead of the other by so much. Formally: (xᵢ ⊖ here m) ∘ ⊖(yⱼ ⊖ there m), with m the last meeting that lies behind both reading i
here and reading j there. -/
def readingsAfterLastMeeting {ι κ M : Type} (D : StepCoords X) (x : ι → X) (y : κ → X) (here there : M → X) (last : ι → κ → M) (near : ι) (far : κ) : X :=
  D.op (D.op (x near) (D.undo (here (last near far)))) (D.undo (D.op (y far) (D.undo (there (last near far)))))

/-- Three meetings of the two clocks, one after the other. -/
inductive Meeting
  | first
  | second
  | third

/-- Which readings here lie after a meeting: all of them after the first, and only one of them after the second and third. -/
def behindHere (near₀ : Read) : Meeting → Read → Bool
  | .first, _ => true
  | .second, near => near == near₀
  | .third, near => near == near₀

/-- Which readings of the far clock lie after a meeting: all after the first, its own two readings after the second, and only the one now after the third. -/
def behindThere : Meeting → Read → Bool
  | .first, _ => true
  | .second, .before => true
  | .second, .now => true
  | .second, .left => false
  | .second, .right => false
  | .third, .before => false
  | .third, .now => true
  | .third, .left => false
  | .third, .right => false

/-- The last meeting that lies behind both. -/
def lastMeeting (near₀ near far : Read) : Meeting :=
  if behindHere near₀ .third near && behindThere .third far then .third
  else if behindHere near₀ .second near && behindThere .second far then .second else .first

/-- **Two clocks that have met can share a step.** Plain words: two clocks meet three times. At the second meeting they disagree by one step more than at the first,
and at the third they agree as at the first. Read them since they last met. Then every entry is a part for each clock, but for one: that one is a step more, and it
belongs to both. Shape: a loop of two clocks' counts that doesn't close. Formally: with the readings put against each other, `readingsAfterLastMeeting` is `oneTiedStep` at
(near₀, before). -/
theorem clocks_that_disagree_once_share_one_tied_step (D : StepCoords X) (x y : Read → X) (here there : Meeting → X) (near₀ : Read)
    (one_more_at_second : D.toSteps (there .second) - D.toSteps (here .second) = D.toSteps (there .first) - D.toSteps (here .first) + 1)
    (same_at_third : D.toSteps (there .third) - D.toSteps (here .third) = D.toSteps (there .first) - D.toSteps (here .first)) :
    readingsAfterLastMeeting D x y here there (lastMeeting near₀) =
      oneTiedStep D (fun i => D.op (x i) (D.undo (here .first))) (fun j => D.undo (D.op (y j) (D.undo (there .first)))) near₀ .before := by
  funext near far
  refine D.ext ?_
  by_cases at_tie : near = near₀
  · subst at_tie
    cases far <;> simp only [readingsAfterLastMeeting, oneTiedStep, lastMeeting, behindHere, behindThere, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, true_and, reduceCtorEq, D.to_op, StepCoords.undo, StepCoords.zero, D.to_of] <;> constructive_linarith
  · simp only [readingsAfterLastMeeting, oneTiedStep, lastMeeting, behindHere, beq_iff_eq, at_tie, false_and, Bool.and_eq_true, ite_false, D.to_op, StepCoords.zero, D.to_of, Int.add_zero]

/-- **Clocks that always agree when they meet share no step.** Then reading them since they last met gives a part for each clock and nothing more. -/
theorem own_readings_when_clocks_agree_at_every_meeting {ι κ M : Type} (D : StepCoords X) (x : ι → X) (y : κ → X) (here there : M → X) (last : ι → κ → M) {ahead : Int}
    (agree : ∀ m, D.toSteps (there m) - D.toSteps (here m) = ahead) : ∃ (own : ι → X) (far_own : κ → X), ∀ i j, readingsAfterLastMeeting D x y here there last i j = D.op (own i) (far_own j) :=
  ⟨fun i => D.op (x i) (D.ofSteps ahead), fun j => D.undo (y j), fun i j => D.ext (by
    have h := agree (last i j)
    simp only [readingsAfterLastMeeting, D.to_op, StepCoords.undo, D.to_of]; constructive_linarith)⟩

/-! ## 3. What it takes for the shared step to bind the pull -/

/-- The tick of the far clock, on a table where its readings enter with a minus. -/
def farTick (D : StepCoords X) (P : X → X → X → X) (w : Read → X) : X := D.undo (tick D P fun far => D.undo (w far))

/-- The far clock's pull, seen with that minus. -/
def seenFromHere (D : StepCoords X) (P : X → X → X → X) (x l r : X) : X := D.undo (P (D.undo x) (D.undo l) (D.undo r))

theorem keepsZero_seenFromHere {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) : KeepsZero D (seenFromHere D P) := fun c x l r => by
  have apart (a : X) : D.undo (D.op c a) = D.op (D.undo c) (D.undo a) := D.ext (by simp only [StepCoords.undo, D.to_op, D.to_of]; constructive_ring)
  unfold seenFromHere; rw [apart, apart, apart, zero]

/-- The far clock's tick, seen from here, is again the tick of a pull with its own zero. -/
theorem farTick_is_tick_of_pull_seenFromHere {D : StepCoords X} {P : X → X → X → X} : farTick D P = tick D (seenFromHere D P) := funext fun w => D.ext (by
  simp only [farTick, seenFromHere, tick, StepCoords.undo, D.to_op, D.to_of]; constructive_ring)

/-- **What has to be assumed for the shared step to bind the pull.** Plain words: let two clocks that have met three times, and disagreed by one step in between, both
tick on the table of what they read since they last met, page by page, and let the same be written whichever ticks first. A pull with its own zero does that exactly
when it adds up member by member, which is what core result 2.11 assumed until Dec 29, 2026. So the events give the step, and this is what they don't give. Formally: the two
routes agree on every such table exactly when `LocalPairTick (pullInSteps D P)`. -/
theorem page_ticks_hide_order_if_and_only_if_pair_tick_local {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    (∀ (x y : Read → X) (here there : Meeting → X) (near₀ : Read), near₀ ≠ .before →
      D.toSteps (there .second) - D.toSteps (here .second) = D.toSteps (there .first) - D.toSteps (here .first) + 1 →
      D.toSteps (there .third) - D.toSteps (here .third) = D.toSteps (there .first) - D.toSteps (here .first) →
      (farTick D P fun far => tick D P fun near => readingsAfterLastMeeting D x y here there (lastMeeting near₀) near far) =
        tick D P fun near => farTick D P (readingsAfterLastMeeting D x y here there (lastMeeting near₀) near)) ↔ LocalPairTick (pullInSteps D P) := by
  refine Iff.trans ⟨fun hidden => ?_, fun quiet x y here there near₀ _ _ _ => ?_⟩ ((tick_hides_order_if_and_only_if_pull_has_no_signal zero).symm.trans (tick_hides_order_if_and_only_if_pair_tick_local zero))
  · refine pull_has_no_signal_when_order_hidden_with_one_tied_step zero (keepsZero_seenFromHere zero) fun x y near₀ later => ?_
    have h := hidden x (fun j => D.undo (y j)) (fun _ => D.zero) (fun m => match m with | .first => D.zero | .second => D.ofSteps 1 | .third => D.zero) near₀ later
      (by simp only [StepCoords.zero, D.to_of]; constructive_ring) rfl
    rw [clocks_that_disagree_once_share_one_tied_step D _ _ _ _ near₀ (by simp only [StepCoords.zero, D.to_of]; constructive_ring) rfl, farTick_is_tick_of_pull_seenFromHere] at h
    have same_here : (fun i => D.op (x i) (D.undo D.zero)) = x := funext fun i => D.ext (by simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring)
    have same_there : (fun j => D.undo (D.op (D.undo (y j)) (D.undo D.zero))) = y := funext fun j => D.ext (by simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring)
    rw [same_here, same_there] at h
    exact h
  · generalize readingsAfterLastMeeting D x y here there (lastMeeting near₀) = T
    have ⟨q, n, m, line⟩ : ∃ q n m, ∀ d d', pullInSteps D P (d, d') = q + d * n + d' * m := ⟨_, _, _, pairNoSignal_affine _ quiet⟩
    refine D.ext ?_
    simp only [farTick, StepCoords.undo, D.to_of, toSteps_tick zero, line]
    constructive_ring

/-- **A tick that is one number can't act on every page.** Plain words: in the log a tick writes one number. If that number is then read since the last meeting, a page
on which a reading here stood a step higher has to show the tick a step higher too. No pull does that for each of the readings now, left and right. So clocks with one
number each don't tick page by page, whatever their pull: the assumption above asks for more than the log holds. Shape: three slopes that would all have to be one,
while they always add up to two. Formally: for no P is tick P (x with one step more at i) = tick P x ∘ 1 for all x and i = now, left, right. -/
theorem no_pull_ticks_as_one_number_on_every_page {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    ¬ ∀ (x : Read → X) (i₀ : Read), i₀ ≠ .before → (tick D P fun i => D.op (x i) (if i = i₀ then D.ofSteps 1 else D.zero)) = D.op (tick D P x) (D.ofSteps 1) := fun pages => by
  let level (c c' : Int) : Read → X := fun i => match i with | .before => D.zero | .now => D.zero | .left => D.ofSteps c | .right => D.ofSteps c'
  have page (c c' : Int) (i₀ : Read) (later : i₀ ≠ .before) := congrArg D.toSteps (pages (level c c') i₀ later)
  simp only [toSteps_tick zero, level, D.to_op, D.to_of, StepCoords.zero] at page
  have left := page (-1) (-1) .left (by decide)
  have right := page 0 (-1) .right (by decide)
  have now := page 0 0 .now (by decide)
  simp only [reduceCtorEq, ite_true, ite_false, D.to_of] at left right now
  simp only [show (-1 : Int) + 1 - (0 + 0) = 0 by decide, show (-1 : Int) + 0 - (0 + 0) = -1 by decide, show (0 : Int) + 0 - (0 + 0) = 0 by decide, show (0 : Int) - 0 = 0 by decide,
    show (-1 : Int) - 0 = -1 by decide, show (0 : Int) + 0 - (0 + 1) = -1 by decide] at left right now
  constructive_linarith

/-! ## 4. An action for each event, counted once -/

/-- One for an event that lies behind, nought for one that doesn't. -/
def countIf {K : Type} [Lean.Grind.CommRing K] (behind : Bool) : K := if behind then 1 else 0

/-- **The action behind two readings:** every event that lies behind the reading i here or the reading j there gives its action, and an event behind both gives it once. -/
def jointAction {K ι κ : Type} [Lean.Grind.CommRing K] (events : List E) (action : E → K) (here : E → ι → Bool) (there : E → κ → Bool) (i : ι) (j : κ) : K :=
  (events.map fun e => action e * CircleOp.circK (-1) (countIf (here e i)) (countIf (there e j))).sum

/-- The total action of the events that pass a test, each counted once: of those behind one reading, say, or behind two. -/
def actionOf {K : Type} [Lean.Grind.CommRing K] (events : List E) (action : E → K) (test : E → Bool) : K := (events.map fun e => action e * countIf (test e)).sum

/-- **An event behind both is counted once,** by the operation on dial minus one: either, or both, is one. -/
theorem behind_either_equal_circK_minus_one {K : Type} [Lean.Grind.CommRing K] (a b : Bool) : countIf (K := K) (a || b) = CircleOp.circK (-1) (countIf a) (countIf b) := by
  cases a <;> cases b <;> (simp only [countIf, CircleOp.circK, Bool.or_true, Bool.or_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)

omit [DecidableEq E] in
/-- **What two readings share is the action of the events behind both.** Plain words: add up what lies behind the reading here and what lies behind the reading there.
The events behind both have then been counted twice, so take them away once. That part belongs to the pair and to neither alone. Shape: two circles that overlap.
Formally: joint(i, j) = own(i) + own(j) − Σ over events behind both, the pair term of a ∘₋₁ b = a + b − a·b. -/
theorem jointAction_equal_own_add_own_minus_action_behind_both {K ι κ : Type} [Lean.Grind.CommRing K] (action : E → K) (here : E → ι → Bool) (there : E → κ → Bool) (i : ι) (j : κ) : ∀ events : List E,
    jointAction events action here there i j = actionOf events action (here · i) + actionOf events action (there · j) - actionOf events action (fun e => here e i && there e j)
  | [] => by show (0 : K) = 0 + 0 - 0; constructive_ring
  | e :: events => by
    have rest := jointAction_equal_own_add_own_minus_action_behind_both action here there i j events
    unfold jointAction actionOf at rest ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [rest]
    cases here e i <;> cases there e j <;> (simp only [countIf, CircleOp.circK, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)

/-- The events of a small log: some that only one of the clocks took part in, and two that both did. -/
inductive SmallLog
  | here (reading : Read)
  | there (reading : Read)
  | earlier
  | later

/-- What lies behind a clock's own reading: its reading now has its reading before behind it. -/
def ownPast : Read → Read → Bool
  | .before, near => near == .before || near == .now
  | .now, near => near == .now
  | .left, near => near == .left
  | .right, near => near == .right

/-- Which events lie behind each reading here: its own, and both shared events behind one of them. -/
def pastHere (near₀ : Read) : SmallLog → Read → Bool
  | .here reading, near => ownPast reading near
  | .there _, _ => false
  | .earlier, near => near == near₀
  | .later, near => near == near₀

/-- Which events lie behind each reading there: its own, the earlier shared event from its reading before on, and the later one behind its reading now. -/
def pastThere : SmallLog → Read → Bool
  | .here _, _ => false
  | .there reading, far => ownPast reading far
  | .earlier, far => ownPast .before far
  | .later, far => ownPast .now far

/-- All events of the small log. -/
def smallLog : List SmallLog := [.here .before, .here .now, .here .left, .here .right, .there .before, .there .now, .there .left, .there .right, .earlier, .later]

/-- The actions of the small log: the two shared events have one step of action each, with opposite signs, and the rest builds up any readings x here and y there. -/
def smallAction (x y : Read → Int) : SmallLog → Int
  | .here .before => x .before
  | .here .now => x .now - x .before
  | .here .left => x .left
  | .here .right => x .right
  | .there .before => y .before + 1
  | .there .now => y .now - (y .before + 1)
  | .there .left => y .left
  | .there .right => y .right
  | .earlier => -1
  | .later => 1

/-- **In one small log, shared events' action, counted once, is a tied step.** Plain words: two clocks, each with events of its own, take part in two events together. Those two have
one step of action, with opposite signs. Add up the action behind a reading here and a reading there, each event once. Every entry is a part for each clock, but for
one, which is a step more. The sizes, the signs and the readings that the two lie behind (`smallAction`, `pastHere`, `pastThere`) are chosen by hand; given them, the step
comes from counting a shared event once, and it has the opposite sign to the action behind both. Formally: `jointAction` on `smallLog` is `oneTiedStep` at
(near₀, before), for any own readings x and y. -/
theorem jointAction_of_smallLog_equal_oneTiedStep (x y : Read → Int) {near₀ : Read} (near far : Read) :
    jointAction smallLog (smallAction x y) (pastHere near₀) pastThere near far = oneTiedStep intSteps x y near₀ .before near far := by
  have tied : oneTiedStep intSteps x y near₀ .before near far = x near + y far + (if near = near₀ ∧ far = .before then 1 else 0) := by
    unfold oneTiedStep; by_cases at_tie : near = near₀ ∧ far = .before
    · rw [ite_eq_left at_tie, ite_eq_left at_tie]; rfl
    · rw [ite_eq_right at_tie, ite_eq_right at_tie]; rfl
  rw [tied, jointAction_equal_own_add_own_minus_action_behind_both]
  by_cases row : near = near₀
  · subst row
    cases near <;> cases far <;> (simp [actionOf, smallLog, smallAction, pastHere, pastThere, ownPast, countIf]; try constructive_ring)
  · cases near <;> cases far <;> (simp [actionOf, smallLog, smallAction, pastHere, pastThere, ownPast, countIf, row]; try constructive_ring)

/-- **For the pull, a log of actions asks the same as before.** Plain words: let both clocks tick page by page on the action behind their two readings, and let the same
be written whichever ticks first, for every small log. A pull with its own zero does that exactly when it adds up member by member. So the shared action gives the
step, and ticking on every page is still the assumption, worth ensemble additivity. Formally: the two routes agree on every `jointAction` of a small log exactly when
`LocalPairTick (pullInSteps intSteps P)`. -/
theorem page_ticks_on_shared_action_hide_order_if_and_only_if_pair_tick_local {P : Int → Int → Int → Int} (zero : KeepsZero intSteps P) :
    (∀ (x y : Read → Int) (near₀ : Read), near₀ ≠ .before → (tick intSteps P fun far => tick intSteps P fun near => jointAction smallLog (smallAction x y) (pastHere near₀) pastThere near far) =
      tick intSteps P fun near => tick intSteps P (jointAction smallLog (smallAction x y) (pastHere near₀) pastThere near)) ↔ LocalPairTick (pullInSteps intSteps P) := by
  refine Iff.trans ⟨fun hidden => ?_, fun quiet x y near₀ _ => ?_⟩ ((tick_hides_order_if_and_only_if_pull_has_no_signal zero).symm.trans (tick_hides_order_if_and_only_if_pair_tick_local zero))
  · refine pull_has_no_signal_when_order_hidden_with_one_tied_step zero zero fun x y near₀ later => ?_
    have h := hidden x y near₀ later
    have rows (near : Read) : jointAction smallLog (smallAction x y) (pastHere near₀) pastThere near = oneTiedStep intSteps x y near₀ .before near := funext fun far => jointAction_of_smallLog_equal_oneTiedStep x y near far
    simp only [rows] at h
    exact h
  · exact (tick_hides_order_if_and_only_if_pull_has_no_signal zero).2 quiet _

/-- **A turn that only the pair gets ties its arrows.** Plain words: two paths each may or may not go through an event. Each has arrows of its own, and the pair's arrow is
turned by a given w, once, and only where both went through it. Then the pair is tied, unless w is no turn at all. Shape: one corner of the square is turned and the other
three aren't. Formally: the tie of p, q ↦ f(p)·g(q)·(w if p and q, else 1) is f(no)·f(yes)·g(no)·g(yes)·(w − 1). -/
theorem tie_of_shared_turn {K : Type} [Lean.Grind.CommRing K] (f g : Bool → K) (w : K) :
    OneTickForTwo.tie (fun p q => f p * g q * if p && q then w else 1) = f false * f true * (g false * g true) * (w - 1) := by
  simp only [OneTickForTwo.tie, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring

end LogOfEvents
