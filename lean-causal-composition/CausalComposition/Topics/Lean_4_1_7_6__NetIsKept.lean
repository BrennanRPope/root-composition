/-
  4.1.7.6 The net is kept on every scatter of events
  ==================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_6__gates-on-scattered-events/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The picture. Events lie scattered. Each takes in the arrows that earlier events sent it, and sends one on: what the start gives it, and a stop's weight times the arrow it took in. The net counts the area the arrows sweep. A stop pushes an arrow along itself, and that sweeps no area, as a planet pulled toward the sun goes on sweeping equal areas.

  1. `push_along_arrow_sweeps_no_area`: the piece that both sides rest on.
  2. `one_more_event_adds_its_own_area`, `stop_leaves_net_alone`: one event more in the log, and one stop more.
  3. `net_at_moment_is_what_the_start_put_in`, `net_is_the_same_at_every_moment_after_the_start`: for any events, any weights of the hops and any order that the log allows. `sentInOrder_isSentAlong`: such arrows always exist.
  4. `stop_that_turns_arrow_adds_sideways_part_times_square`: a stop with a sideways part doesn't keep it.
  5. In one line of space, `area_swept_across_moment_is_net`: the net is the area swept across a moment, and it is twice the signed area (Lean_9_2_5_9_1__LayerAggregates) of a walk made of the arrows.
  6. For quantum theory, `area_swept_is_the_same_at_every_moment_after_the_start`. For relativity, `net_is_the_same_for_every_observer`. For gravity as Newton had it, `pull_toward_center_sweeps_equal_areas`.

  Known physics: this net is the charge of a complex wave, kept because all its arrows can be turned together, and the equal areas are Newton's. That arrows of different paths add, and the weights of hop and stop, are put in by hand.
-/
import CausalComposition.Topics.Lean_4_1_7_5__NearZigzagsDecide
import FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerAggregates

namespace NetIsKept

open Moves Moves.Borrowed Moves.Layers CircleOp NumberJobs

variable {R Event : Type} [Lean.Grind.CommRing R]

/-! ## The area between two arrows -/

/-- **The area between two arrows**: that of the parallelogram they span, positive when the second is turned forward from the first. The library's `cross`. -/
def areaBetween (first second : ComplexNumber R) : R := cross (first.re, first.im) (second.re, second.im)

/-- An arrow made longer or shorter, or turned round, without a turn to the side. -/
def scaledBy (factor : R) (arrow : ComplexNumber R) : ComplexNumber R := ⟨factor * arrow.re, factor * arrow.im⟩

theorem areaBetween_add_left (first second third : ComplexNumber R) : areaBetween (first + second) third = areaBetween first third + areaBetween second third := by
  show (first.re + second.re) * third.im - third.re * (first.im + second.im) = (first.re * third.im - third.re * first.im) + (second.re * third.im - third.re * second.im); constructive_ring

theorem areaBetween_add_right (first second third : ComplexNumber R) : areaBetween first (second + third) = areaBetween first second + areaBetween first third := by
  show first.re * (second.im + third.im) - (second.re + third.re) * first.im = (first.re * second.im - second.re * first.im) + (first.re * third.im - third.re * first.im); constructive_ring

theorem areaBetween_scaledBy_left (factor : R) (first second : ComplexNumber R) : areaBetween (scaledBy factor first) second = factor * areaBetween first second := by
  show factor * first.re * second.im - second.re * (factor * first.im) = factor * (first.re * second.im - second.re * first.im); constructive_ring

theorem areaBetween_eq_neg (first second : ComplexNumber R) : areaBetween second first = -areaBetween first second := cross_swap _ _

theorem areaBetween_self (arrow : ComplexNumber R) : areaBetween arrow arrow = 0 := by
  show arrow.re * arrow.im - arrow.re * arrow.im = 0; constructive_ring

theorem areaBetween_zero_left (arrow : ComplexNumber R) : areaBetween 0 arrow = 0 := by
  show 0 * arrow.im - arrow.re * 0 = 0; constructive_ring

theorem areaBetween_zero_right (arrow : ComplexNumber R) : areaBetween arrow 0 = 0 := by
  show arrow.re * 0 - 0 * arrow.im = 0; constructive_ring

/-- **A push along an arrow sweeps no area.** Plain words: add to what is sent any multiple of the arrow itself. The area between the arrow and what is sent stays as it was.

*Shape:* a parallelogram slid along its own side keeps its area. *Known:* the step in Newton's proof that a planet sweeps equal areas. -/
theorem push_along_arrow_sweeps_no_area (arrow sent : ComplexNumber R) (push : R) : areaBetween arrow (sent + scaledBy push arrow) = areaBetween arrow sent := by
  show arrow.re * (sent.im + push * arrow.im) - (sent.re + push * arrow.re) * arrow.im = arrow.re * sent.im - sent.re * arrow.im; constructive_ring

/-! ## Gravity as Newton had it -/

/-- **A pull toward the center sweeps equal areas.** Plain words: a body goes one step at a time. At each place it gets a pull straight toward the center, or away from it, of any strength. Then every step sweeps the same area as seen from the center.

*Shape:* the pull changes the step along the line to the center, and a push along that line sweeps nothing. *Known:* Newton's Principia, Book I, Proposition 1, with Kepler's equal areas. -/
theorem pull_toward_center_sweeps_equal_areas (place step : Nat → ComplexNumber R) (pull : Nat → R) (goes : ∀ n, place (n + 1) = place n + step n) (pulled : ∀ n, step (n + 1) = step n + scaledBy (pull n) (place (n + 1))) : ∀ n, areaBetween (place n) (step n) = areaBetween (place 0) (step 0)
  | 0 => rfl
  | n + 1 => by
    rw [pulled, push_along_arrow_sweeps_no_area, goes, areaBetween_add_left, areaBetween_self, pull_toward_center_sweeps_equal_areas place step pull goes pulled n]
    constructive_ring

/-! ## Sums over events -/

/-- Add up what `f` gives for each event. -/
def total {α : Type} [Lean.Grind.CommRing α] (events : List Event) (f : Event → α) : α := (events.map f).sum

section Totals
variable {α : Type} [Lean.Grind.CommRing α]

theorem total_cons (event : Event) (events : List Event) (f : Event → α) : total (event :: events) f = f event + total events f := rfl

theorem total_congr {events : List Event} {f g : Event → α} (same : ∀ event ∈ events, f event = g event) : total events f = total events g := congrArg List.sum (List.map_congr_left same)

theorem total_append (first second : List Event) (f : Event → α) : total (first ++ second) f = total first f + total second f := by
  unfold total; rw [List.map_append, TurnsMakeTheTick.sum_append]

theorem total_eq_zero {events : List Event} {f : Event → α} (each_zero : ∀ event ∈ events, f event = 0) : total events f = 0 := by
  induction events with
  | nil => rfl
  | cons event events known =>
    rw [total_cons, each_zero event (.head _), known fun other among => each_zero other (.tail _ among)]; constructive_ring

theorem total_add (events : List Event) (f g : Event → α) : (total events fun event => f event + g event) = total events f + total events g := by
  induction events with
  | nil => show (0 : α) = 0 + 0; constructive_ring
  | cons event events known => rw [total_cons, total_cons, total_cons, known]; constructive_ring

/-- The order in which events are added makes no difference. -/
theorem total_perm {events others : List Event} (same : events.Perm others) (f : Event → α) : total events f = total others f := by
  induction same with
  | nil => rfl
  | cons event _ known => rw [total_cons, total_cons, known]
  | swap first second rest => rw [total_cons, total_cons, total_cons, total_cons]; constructive_ring
  | trans _ _ first second => exact first.trans second

end Totals

/-- The area between a sum of arrows and one more is the sum of the areas. -/
theorem areaBetween_total_left (events : List Event) (f : Event → ComplexNumber R) (arrow : ComplexNumber R) : areaBetween (total events f) arrow = total events fun event => areaBetween (f event) arrow := by
  induction events with
  | nil => exact areaBetween_zero_left arrow
  | cons event events known => rw [total_cons, areaBetween_add_left, known]; rfl

/-! ## Arrows sent from event to event -/

/-- **The arrow that comes in at an event**: what each of the events sent, times the weight of the hop from there to here. -/
def arrowAt (events : List Event) (hop : Event → Event → R) (sent : Event → ComplexNumber R) (here : Event) : ComplexNumber R := total events fun before => scaledBy (hop before here) (sent before)

/-- **The net among some events**: for each two of them, the weight of the hop times the area between what the one sent and what the other sent. -/
def netAmong (events : List Event) (hop : Event → Event → R) (sent : Event → ComplexNumber R) : R := total events fun here => areaBetween (arrowAt events hop sent here) (sent here)

/-- **Arrows sent along**: each event sends what the start gives it, and its stop's weight times the arrow that comes in. The weight is a plain number, so a stop pushes the arrow along itself. -/
def IsSentAlong (events : List Event) (hop : Event → Event → R) (start : Event → ComplexNumber R) (stop : Event → R) (sent : Event → ComplexNumber R) : Prop := ∀ here ∈ events, sent here = start here + scaledBy (stop here) (arrowAt events hop sent here)

/-- **A moment**: it parts the events into those already there and those later, and no hop goes from a later one back. -/
def IsMoment (hop : Event → Event → R) (already later : List Event) : Prop := ∀ here ∈ already, ∀ after ∈ later, hop after here = 0

theorem scaledBy_zero (arrow : ComplexNumber R) : scaledBy 0 arrow = 0 := by
  apply ComplexNumber.ext
  · show 0 * arrow.re = 0; constructive_ring
  · show 0 * arrow.im = 0; constructive_ring

/-- Later events send nothing back, so the arrow at an event is known once those before it are. -/
theorem arrowAt_append_of_isMoment {hop : Event → Event → R} {already later : List Event} (moment : IsMoment hop already later) (sent : Event → ComplexNumber R) {here : Event} (among : here ∈ already) : arrowAt (already ++ later) hop sent here = arrowAt already hop sent here := by
  unfold arrowAt; rw [total_append, total_eq_zero (events := later) fun after late => by rw [moment here among after late, scaledBy_zero]]; constructive_ring

/-- **One more event adds its own area.** Plain words: write one more event in the log, one that sends nothing back and nothing to itself. The net grows by the area between the arrow that comes in there and what it sends, and nothing written before changes. -/
theorem one_more_event_adds_its_own_area {hop : Event → Event → R} {already : List Event} {new : Event} (moment : IsMoment hop already [new]) (not_to_itself : hop new new = 0) (sent : Event → ComplexNumber R) : netAmong (already ++ [new]) hop sent = netAmong already hop sent + areaBetween (arrowAt already hop sent new) (sent new) := by
  have own : arrowAt (already ++ [new]) hop sent new = arrowAt already hop sent new := by
    unfold arrowAt; rw [total_append, total_cons, not_to_itself, scaledBy_zero]
    show _ + (0 + 0) = _; constructive_ring
  unfold netAmong
  rw [total_append, total_congr fun here among => by rw [arrowAt_append_of_isMoment moment sent among], total_cons, own]
  show _ + (_ + 0) = _; constructive_ring

/-- **A stop leaves the net alone.** Plain words: if the new event only sends on a multiple of the arrow that comes in, the net stays as it was. -/
theorem stop_leaves_net_alone {hop : Event → Event → R} {already : List Event} {new : Event} (moment : IsMoment hop already [new]) (not_to_itself : hop new new = 0) {sent : Event → ComplexNumber R} (stop : R) (only_sent_on : sent new = scaledBy stop (arrowAt already hop sent new)) : netAmong (already ++ [new]) hop sent = netAmong already hop sent := by
  have none := push_along_arrow_sweeps_no_area (arrowAt already hop sent new) 0 stop
  rw [areaBetween_zero_right, show (0 : ComplexNumber R) + scaledBy stop (arrowAt already hop sent new) = sent new by rw [only_sent_on]; constructive_ring] at none
  rw [one_more_event_adds_its_own_area moment not_to_itself, none]; constructive_ring

/-- **The net at a moment is what the start put in.** Plain words: at any moment the net is the sum, over the events already there, of the area between the arrow that came in and what the start gave. No stop shows in it.

It holds for any events, any weights of the hops and any weights of the stops, as long as those are plain numbers. -/
theorem net_at_moment_is_what_the_start_put_in {hop : Event → Event → R} {start : Event → ComplexNumber R} {stop : Event → R} {sent : Event → ComplexNumber R} {already later : List Event} (along : IsSentAlong (already ++ later) hop start stop sent) (moment : IsMoment hop already later) : netAmong already hop sent = total already fun here => areaBetween (arrowAt (already ++ later) hop sent here) (start here) := total_congr fun here among => by
  rw [← arrowAt_append_of_isMoment moment sent among]
  exact (congrArg (areaBetween _) (along here (List.mem_append_left _ among))).trans (push_along_arrow_sweeps_no_area _ _ _)

theorem arrowAt_perm {events others : List Event} (same : events.Perm others) (hop : Event → Event → R) (sent : Event → ComplexNumber R) (here : Event) : arrowAt events hop sent here = arrowAt others hop sent here := total_perm same _

/-- **The net is the same at every moment after the start.** Plain words: take the same events twice, written in any two orders and parted at any two moments, with the whole start already there. The net is the same. So it is kept from event to event, on this one scatter, with no average taken. -/
theorem net_is_the_same_at_every_moment_after_the_start {hop : Event → Event → R} {start : Event → ComplexNumber R} {stop : Event → R} {sent : Event → ComplexNumber R} {already later already' later' : List Event} (along : IsSentAlong (already ++ later) hop start stop sent) (same_events : (already ++ later).Perm (already' ++ later')) (moment : IsMoment hop already later) (other_moment : IsMoment hop already' later') (no_later_start : ∀ after ∈ later, start after = 0) (no_later_start_either : ∀ after ∈ later', start after = 0) : netAmong already hop sent = netAmong already' hop sent := by
  have along' : IsSentAlong (already' ++ later') hop start stop sent := fun here among => by rw [← arrowAt_perm same_events]; exact along here (same_events.mem_iff.2 among)
  have whole {first rest : List Event} (none : ∀ after ∈ rest, start after = 0) (arrow : Event → ComplexNumber R) : (total first fun here => areaBetween (arrow here) (start here)) = total (first ++ rest) fun here => areaBetween (arrow here) (start here) := by
    rw [total_append, total_eq_zero (events := rest) fun after late => by rw [none after late, areaBetween_zero_right]]; constructive_ring
  rw [net_at_moment_is_what_the_start_put_in along moment, net_at_moment_is_what_the_start_put_in along' other_moment, whole no_later_start, whole (first := already') no_later_start_either, total_perm same_events]
  exact total_congr fun here _ => by rw [arrowAt_perm same_events]

/-! ## Such arrows always exist -/

/-- What the first so many events of the log send, worked out one event at a time. -/
def sentUpTo (hop : Nat → Nat → R) (start : Nat → ComplexNumber R) (stop : Nat → R) : Nat → Nat → ComplexNumber R
  | 0, _ => 0
  | count + 1, event => if event = count then start count + scaledBy (stop count) (arrowAt (List.range count) hop (sentUpTo hop start stop count) count) else sentUpTo hop start stop count event

/-- What each event sends, when the events are written in the order 0, 1, 2 and so on. -/
def sentInOrder (hop : Nat → Nat → R) (start : Nat → ComplexNumber R) (stop : Nat → R) (event : Nat) : ComplexNumber R := sentUpTo hop start stop (event + 1) event

theorem sentUpTo_eq_sentInOrder (hop : Nat → Nat → R) (start : Nat → ComplexNumber R) (stop : Nat → R) {event : Nat} : ∀ {count}, event < count → sentUpTo hop start stop count event = sentInOrder hop start stop event
  | count + 1, before => by
    by_cases last : event = count
    · subst last; rfl
    · rw [← sentUpTo_eq_sentInOrder hop start stop (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ before) last)]
      exact ite_eq_right last

/-- **Write the events in any order in which no hop goes back, and the arrows are there.** Plain words: each event sends what the start and its stop say, worked out from those before it, and nothing written later changes it. -/
theorem sentInOrder_isSentAlong {hop : Nat → Nat → R} (no_hop_back : ∀ here after, here ≤ after → hop after here = 0) (start : Nat → ComplexNumber R) (stop : Nat → R) (count : Nat) : IsSentAlong (List.range count) hop start stop (sentInOrder hop start stop) := fun here among => by
  have before := List.mem_range.1 among
  have now : sentInOrder hop start stop here = start here + scaledBy (stop here) (arrowAt (List.range here) hop (sentUpTo hop start stop here) here) := ite_eq_left rfl
  have parted : List.range count = List.range here ++ (List.range (count - here)).map (here + ·) := by rw [← List.range_add, Nat.add_sub_cancel' (Nat.le_of_lt before)]
  have back : ∀ after ∈ (List.range (count - here)).map (here + ·), scaledBy (hop after here) (sentInOrder hop start stop after) = 0 := fun after late => by
    obtain ⟨more, _, same⟩ := List.mem_map.1 late
    rw [← same, no_hop_back here _ (Nat.le_add_right ..), scaledBy_zero]
  have come : arrowAt (List.range count) hop (sentInOrder hop start stop) here = arrowAt (List.range here) hop (sentUpTo hop start stop here) here := by
    unfold arrowAt; rw [parted, total_append, total_eq_zero back, total_congr fun before among => by rw [← sentUpTo_eq_sentInOrder hop start stop (List.mem_range.1 among)]]
    constructive_ring
  rw [now, come]

/-! ## A stop with a sideways part -/

/-- **A stop that turns the arrow changes the net.** Plain words: let the stop's weight have a sideways part. Then the event adds that part times the square of the arrow that comes in, so the net stays only if the part is nought or no arrow comes in. -/
theorem stop_that_turns_arrow_adds_sideways_part_times_square (arrow : ComplexNumber R) (along sideways : R) : areaBetween arrow (⟨along, sideways⟩ * arrow) = sideways * ComplexNumber.squaredNorm arrow := by
  show arrow.re * (along * arrow.im + sideways * arrow.re) - (along * arrow.re - sideways * arrow.im) * arrow.im = sideways * (arrow.re * arrow.re + arrow.im * arrow.im); constructive_ring

/-! ## The net is a signed area -/

/-- An arrow as a step of a walk: how far along, and how far up. -/
def asStep (arrow : ComplexNumber R) : Bool → R := fun up => if up then arrow.im else arrow.re

/-- **Twice the signed area of the walk that takes one arrow after another**: the library's area from composition, on dial 1. -/
def twiceAreaOfWalk (arrows : List (ComplexNumber R)) : R := (layerAggregatesOfSteps 1 (arrows.map asStep)).twiceSignedArea false true

theorem length_layerAggregatesOfSteps_map_asStep (up : Bool) : ∀ arrows : List (ComplexNumber R), (layerAggregatesOfSteps 1 (arrows.map asStep)).length up = asStep arrows.sum up
  | [] => by cases up <;> rfl
  | arrow :: arrows => by
    show (layerAggregatesOfSteps 1 (asStep arrow :: arrows.map asStep)).length up = _
    rw [layerAggregatesOfSteps_cons, LayerAggregates.length_compose, length_layerAggregatesOfSteps_map_asStep up arrows]
    cases up <;> rfl

/-- One arrow more in front adds the area between it and all the rest together. -/
theorem twiceAreaOfWalk_cons (arrow : ComplexNumber R) (arrows : List (ComplexNumber R)) : twiceAreaOfWalk (arrow :: arrows) = areaBetween arrow arrows.sum + twiceAreaOfWalk arrows := by
  unfold twiceAreaOfWalk LayerAggregates.twiceSignedArea
  rw [List.map_cons, layerAggregatesOfSteps_cons, LayerAggregates.face_compose, LayerAggregates.face_compose, length_layerAggregatesOfSteps_map_asStep, length_layerAggregatesOfSteps_map_asStep, face_step, face_step]
  show 0 + _ + 1 * (arrow.re * arrows.sum.im) - (0 + _ + 1 * (arrow.im * arrows.sum.re)) = (arrow.re * arrows.sum.im - arrows.sum.re * arrow.im) + _
  constructive_ring

theorem areaBetween_total_right (events : List Event) (f : Event → ComplexNumber R) (arrow : ComplexNumber R) : areaBetween arrow (total events f) = total events fun event => areaBetween arrow (f event) := by
  induction events with
  | nil => exact areaBetween_zero_right arrow
  | cons event events known => rw [total_cons, areaBetween_add_right, known]; rfl

/-- **Twice the area of a walk is the sum, over each two of its arrows, of the area between them**, the earlier one first. -/
theorem twiceAreaOfWalk_map_eq_total (arrow : Event → ComplexNumber R) {isBefore : Event → Event → Prop} [∀ a b, Decidable (isBefore a b)] (not_itself : ∀ event, ¬ isBefore event event) : ∀ {events : List Event}, events.Pairwise (fun first second => isBefore first second ∧ ¬ isBefore second first) → twiceAreaOfWalk (events.map arrow) = total events fun here => total events fun before => (if isBefore before here then 1 else 0) * areaBetween (arrow before) (arrow here)
  | [], _ => by show (0 : R) - 0 = 0; constructive_ring
  | event :: events, sorted => by
    have ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    have own : (total (event :: events) fun before => (if isBefore before event then (1 : R) else 0) * areaBetween (arrow before) (arrow event)) = 0 := total_eq_zero fun before among => by
      have not_before : ¬ isBefore before event := by
        cases among with
        | head => exact not_itself event
        | tail _ among => exact (first before among).2
      rw [ite_eq_right not_before]; constructive_ring
    have others : (total events fun here => total (event :: events) fun before => (if isBefore before here then (1 : R) else 0) * areaBetween (arrow before) (arrow here)) = total events fun here => areaBetween (arrow event) (arrow here) + total events fun before => (if isBefore before here then (1 : R) else 0) * areaBetween (arrow before) (arrow here) := total_congr fun here among => by
      rw [total_cons, ite_eq_left (first here among).1]; constructive_ring
    rw [List.map_cons, twiceAreaOfWalk_cons, twiceAreaOfWalk_map_eq_total arrow not_itself rest, total_cons, own, others, total_add, ← areaBetween_total_right]
    show areaBetween (arrow event) (total events arrow) + _ = _
    constructive_ring

/-! ## A moment in one line of space -/

/-- **The area swept across a moment**, from left to right. In one line of space the field is flat, with a jump at each light line. A line that goes left brings its jump to where it comes, and one that goes right takes its jump away. So the arrow's rate of change there is the jump, or the jump turned round, and the area swept is that between the field and that rate. `true` is a line that goes left. (The field in the middle of the jump gives the same area as the field before it.) -/
def areaSweptAcross : ComplexNumber R → List (Bool × ComplexNumber R) → R
  | _, [] => 0
  | field, (goesLeft, jump) :: lines => (if goesLeft then areaBetween field jump else -areaBetween field jump) + areaSweptAcross (field + jump) lines

/-- The jumps of the light lines that go one way, from left to right. -/
def jumpsOneWay (left : Bool) (lines : List (Bool × ComplexNumber R)) : List (ComplexNumber R) := (lines.filter fun line => line.1 == left).map (·.2)

/-- **The area swept across a moment is that of two walks.** Plain words: the jumps that go left make one walk and those that go right another. What is swept is twice the area of the first less that of the second, and a part that is nought when all is dark far away on both sides. How the two kinds of line lie among each other doesn't show, so two light lines that cross change nothing. -/
theorem area_swept_across_is_difference_of_two_walks : ∀ (field : ComplexNumber R) (lines : List (Bool × ComplexNumber R)), areaSweptAcross field lines = twiceAreaOfWalk (jumpsOneWay true lines) - twiceAreaOfWalk (jumpsOneWay false lines) + (areaBetween (jumpsOneWay false lines).sum (jumpsOneWay true lines).sum + areaBetween field ((jumpsOneWay true lines).sum - (jumpsOneWay false lines).sum))
  | field, [] => by
    show (0 : R) = (0 - 0) - (0 - 0) + ((0 * 0 - 0 * 0) + (field.re * (0 - 0) - (0 - 0) * field.im)); constructive_ring
  | field, (true, jump) :: lines => by
    show areaBetween field jump + areaSweptAcross (field + jump) lines = twiceAreaOfWalk (jump :: jumpsOneWay true lines) - twiceAreaOfWalk (jumpsOneWay false lines) + (areaBetween (jumpsOneWay false lines).sum (jump + (jumpsOneWay true lines).sum) + areaBetween field (jump + (jumpsOneWay true lines).sum - (jumpsOneWay false lines).sum))
    rw [area_swept_across_is_difference_of_two_walks, twiceAreaOfWalk_cons]
    generalize (jumpsOneWay true lines).sum = goLeft
    generalize (jumpsOneWay false lines).sum = goRight
    unfold areaBetween cross; simp only [ComplexNumber.re_add, ComplexNumber.im_add, ComplexNumber.re_sub, ComplexNumber.im_sub]; constructive_ring
  | field, (false, jump) :: lines => by
    show -areaBetween field jump + areaSweptAcross (field + jump) lines = twiceAreaOfWalk (jumpsOneWay true lines) - twiceAreaOfWalk (jump :: jumpsOneWay false lines) + (areaBetween (jump + (jumpsOneWay false lines).sum) (jumpsOneWay true lines).sum + areaBetween field ((jumpsOneWay true lines).sum - (jump + (jumpsOneWay false lines).sum)))
    rw [area_swept_across_is_difference_of_two_walks, twiceAreaOfWalk_cons]
    generalize (jumpsOneWay true lines).sum = goLeft
    generalize (jumpsOneWay false lines).sum = goRight
    unfold areaBetween cross; simp only [ComplexNumber.re_add, ComplexNumber.im_add, ComplexNumber.re_sub, ComplexNumber.im_sub]; constructive_ring

/-- In one line of space, a hop goes from one event to every later one that its light can reach or that lies inside: both light readings are later. All such hops weigh the same. -/
def lightHop (first second : Event → Fraction) : Event → Event → R := fun before here => if first before < first here ∧ second before < second here then 1 else 0

/-- **The light lines across a moment.** Each event already there sends an arrow both ways at the speed of light; `sent` is what goes each way. The left-going lines lie in the order of the second light reading, time and place added. The right-going ones lie in the order of the first, time less place, the largest first, and their jump is the arrow turned round. How the two kinds lie among each other is left open, since that is what the other_moments time and tilt decide. -/
def AreLinesAcross (first second : Event → Fraction) (sent : Event → ComplexNumber R) (already : List Event) (lines : List (Bool × ComplexNumber R)) : Prop :=
  ∃ byFirst bySecond : List Event, byFirst.Perm already ∧ bySecond.Perm already ∧ byFirst.Pairwise (fun a b => first b < first a) ∧ bySecond.Pairwise (fun a b => second a < second b) ∧ jumpsOneWay false lines = byFirst.map (fun event => -sent event) ∧ jumpsOneWay true lines = bySecond.map sent

theorem not_lt_of_lt {a b : Fraction} (less : a < b) : ¬ b < a := fun more => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le less (OrderedFieldFacts.le_of_lt more))

/-- What is the same from the one to the other as back adds up to no area. -/
theorem total_total_mul_areaBetween_eq_zero (weight : Event → Event → R) (arrow : Event → ComplexNumber R) : ∀ {events : List Event}, (∀ a ∈ events, ∀ b ∈ events, weight a b = weight b a) → (total events fun here => total events fun before => weight before here * areaBetween (arrow before) (arrow here)) = 0
  | [], _ => rfl
  | event :: events, same => by
    have rest := total_total_mul_areaBetween_eq_zero weight arrow fun a among b among' => same a (.tail _ among) b (.tail _ among')
    have both : (total events fun before => weight before event * areaBetween (arrow before) (arrow event)) + (total events fun here => weight event here * areaBetween (arrow event) (arrow here)) = 0 := by
      rw [← total_add]
      exact total_eq_zero fun other among => by rw [same other (.tail _ among) event (.head _), areaBetween_eq_neg (arrow event) (arrow other)]; constructive_ring
    have split : (total events fun here => total (event :: events) fun before => weight before here * areaBetween (arrow before) (arrow here)) = (total events fun here => weight event here * areaBetween (arrow event) (arrow here)) + total events fun here => total events fun before => weight before here * areaBetween (arrow before) (arrow here) := total_add ..
    rw [total_cons, total_cons, areaBetween_self, split, rest]
    calc _ = _ := by constructive_ring
      _ = _ := both

/-- Of two events in a sorted list, one comes first, or they are one. -/
theorem eq_or_lt_or_lt_of_pairwise {reading : Event → Fraction} : ∀ {events : List Event}, events.Pairwise (fun a b => reading a < reading b) → ∀ a ∈ events, ∀ b ∈ events, a = b ∨ reading a < reading b ∨ reading b < reading a
  | event :: events, sorted, a, amongA, b, amongB => by
    have ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    cases amongA with
    | head => cases amongB with
      | head => exact .inl rfl
      | tail _ amongB => exact .inr (.inl (first b amongB))
    | tail _ amongA => cases amongB with
      | head => exact .inr (.inr (first a amongA))
      | tail _ amongB => exact eq_or_lt_or_lt_of_pairwise rest a amongA b amongB

/-- **The area swept across a moment is the net.** Plain words: in one line of space, take any moment, flat or tilted, and any scatter of events already there, no two with the same light reading. The area that the arrow sweeps across that moment, from far left to far right, is twice the net among the events: for each two that light could join, the area between their arrows.

*Shape:* the left-going lines make one walk and the right-going ones another. What is swept is the difference of their areas. Two events far apart come in the same order in both, so they drop out. Two that light or anything slower could join come in opposite orders, and count twice. *Formally:* the area is the library's, from composing steps. *Known:* the charge of a complex wave, written with the sources instead of the field. -/
theorem area_swept_across_moment_is_net {first second : Event → Fraction} {sent : Event → ComplexNumber R} {already : List Event} {lines : List (Bool × ComplexNumber R)} (across : AreLinesAcross first second sent already lines) : areaSweptAcross 0 lines = 2 * netAmong already (lightHop first second) sent := by
  obtain ⟨byFirst, bySecond, sameFirst, sameSecond, sortedFirst, sortedSecond, right, left⟩ := across
  have turned : (total byFirst fun event => -sent event) = -(total already sent) := by
    rw [total_perm sameFirst]
    have none : (total already fun event => -sent event) + total already sent = 0 := by rw [← total_add]; exact total_eq_zero fun event _ => by constructive_ring
    calc _ = (total already fun event => -sent event) + total already sent - total already sent := by constructive_ring
      _ = _ := by rw [none]; constructive_ring
  have rightArea : twiceAreaOfWalk (jumpsOneWay false lines) = total already fun here => total already fun before => (if first here < first before then 1 else 0) * areaBetween (sent before) (sent here) := by
    rw [right, twiceAreaOfWalk_map_eq_total (isBefore := fun a b => first b < first a) _ (fun _ => OrderedFieldFacts.lt_irrefl _) (sortedFirst.imp fun less => ⟨less, not_lt_of_lt less⟩), total_perm sameFirst]
    exact total_congr fun here _ => (total_perm sameFirst _).trans (total_congr fun before _ => congrArg _ (by show -(sent before).re * -(sent here).im - -(sent here).re * -(sent before).im = (sent before).re * (sent here).im - (sent here).re * (sent before).im; constructive_ring))
  have leftArea : twiceAreaOfWalk (jumpsOneWay true lines) = total already fun here => total already fun before => (if second before < second here then 1 else 0) * areaBetween (sent before) (sent here) := by
    rw [left, twiceAreaOfWalk_map_eq_total (isBefore := fun a b => second a < second b) _ (fun _ => OrderedFieldFacts.lt_irrefl _) (sortedSecond.imp fun less => ⟨less, not_lt_of_lt less⟩), total_perm sameSecond]
    exact total_congr fun here _ => total_perm sameSecond _
  have dark : areaBetween (jumpsOneWay false lines).sum (jumpsOneWay true lines).sum + areaBetween 0 ((jumpsOneWay true lines).sum - (jumpsOneWay false lines).sum) = 0 := by
    rw [areaBetween_zero_left, right, left]
    show areaBetween (total byFirst fun event => -sent event) (total bySecond sent) + 0 = 0
    rw [turned, total_perm sameSecond]
    show -(total already sent).re * (total already sent).im - (total already sent).re * -(total already sent).im + 0 = 0
    constructive_ring
  -- what each two events count for, left less right less twice the hop, is the same either way round
  let weight : Event → Event → R := fun before here => (if second before < second here then 1 else 0) - (if first here < first before then 1 else 0) - 2 * lightHop first second before here
  have even : ∀ a ∈ already, ∀ b ∈ already, weight a b = weight b a := fun a amongA b amongB => by
    have apartFirst := eq_or_lt_or_lt_of_pairwise (reading := fun event => first event) (List.pairwise_reverse.2 sortedFirst) a (List.mem_reverse.2 (sameFirst.mem_iff.2 amongA)) b (List.mem_reverse.2 (sameFirst.mem_iff.2 amongB))
    have apartSecond := eq_or_lt_or_lt_of_pairwise sortedSecond a (sameSecond.mem_iff.2 amongA) b (sameSecond.mem_iff.2 amongB)
    rcases apartFirst with same | f | f
    · rw [same]
    all_goals rcases apartSecond with same | s | s
    all_goals first
      | rw [same]
      | (have f' := not_lt_of_lt f; have s' := not_lt_of_lt s
         simp only [weight, lightHop, f, s, f', s', and_true, and_false, ite_true, ite_false]; try constructive_ring)
  have net : netAmong already (lightHop first second) sent = total already fun here => total already fun before => lightHop first second before here * areaBetween (sent before) (sent here) := total_congr fun here _ => (areaBetween_total_left ..).trans (total_congr fun before _ => areaBetween_scaledBy_left ..)
  have parts : (total already fun here => total already fun before => (if second before < second here then (1 : R) else 0) * areaBetween (sent before) (sent here)) = (total already fun here => total already fun before => weight before here * areaBetween (sent before) (sent here)) + ((total already fun here => total already fun before => (if first here < first before then (1 : R) else 0) * areaBetween (sent before) (sent here)) + ((total already fun here => total already fun before => lightHop first second before here * areaBetween (sent before) (sent here)) + total already fun here => total already fun before => lightHop first second before here * areaBetween (sent before) (sent here))) := by
    rw [← total_add, ← total_add, ← total_add]
    refine total_congr fun here _ => ?_
    rw [← total_add, ← total_add, ← total_add]
    exact total_congr fun before _ => by simp only [weight]; constructive_ring
  rw [area_swept_across_is_difference_of_two_walks, dark, leftArea, rightArea, net, parts, total_total_mul_areaBetween_eq_zero weight sent even]
  constructive_ring

/-- **For quantum theory: the area swept is the same at every moment after the start.** Plain words: let arrows go from event to event over one scatter, in one line of space, adding wherever they meet, and let every event after the start only stop and send on. Then the area swept across the whole of space is the same at every moment, flat or tilted, before and after any number of stops. The squares of the arrows aren't kept on one scatter (in numbers, the page's checks). This is. -/
theorem area_swept_is_the_same_at_every_moment_after_the_start {first second : Event → Fraction} {start : Event → ComplexNumber R} {stop : Event → R} {sent : Event → ComplexNumber R} {already later already' later' : List Event} {lines lines' : List (Bool × ComplexNumber R)} (along : IsSentAlong (already ++ later) (lightHop first second) start stop sent) (same_events : (already ++ later).Perm (already' ++ later')) (moment : IsMoment (R := R) (lightHop first second) already later) (other_moment : IsMoment (R := R) (lightHop first second) already' later') (no_later_start : ∀ after ∈ later, start after = 0) (no_later_start_either : ∀ after ∈ later', start after = 0) (across : AreLinesAcross first second sent already lines) (other_across : AreLinesAcross first second sent already' lines') : areaSweptAcross 0 lines = areaSweptAcross 0 lines' := by
  rw [area_swept_across_moment_is_net across, area_swept_across_moment_is_net other_across, net_is_the_same_at_every_moment_after_the_start along same_events moment other_moment no_later_start no_later_start_either]

/-- **For relativity: every observer finds the same net.** Plain words: a moving observer reads the two light readings of an event larger and smaller by a factor each, the same for all events. That changes which far-apart events count as already there and how the light lines lie across a moment. The area swept is still the same, at any moment of either observer. -/
theorem net_is_the_same_for_every_observer {first second : Event → Fraction} {start : Event → ComplexNumber R} {stop : Event → R} {sent : Event → ComplexNumber R} {already later already' later' : List Event} {lines lines' : List (Bool × ComplexNumber R)} {factor factor' : Fraction} (positive : 0 < factor) (other_positive : 0 < factor') (along : IsSentAlong (already ++ later) (lightHop first second) start stop sent) (same_events : (already ++ later).Perm (already' ++ later')) (moment : IsMoment (R := R) (lightHop first second) already later) (other_moment : IsMoment (R := R) (lightHop (fun event => factor * first event) fun event => factor' * second event) already' later') (no_later_start : ∀ after ∈ later, start after = 0) (no_later_start_either : ∀ after ∈ later', start after = 0) (across : AreLinesAcross first second sent already lines) (other_across : AreLinesAcross (fun event => factor * first event) (fun event => factor' * second event) sent already' lines') : areaSweptAcross 0 lines = areaSweptAcross 0 lines' := by
  have less {scale : Fraction} (more : 0 < scale) (a b : Fraction) : scale * a < scale * b ↔ a < b := ⟨fun h => CircleOp.E.lt_of_mul_lt_mul_right (by rw [Fraction.mul_comm a, Fraction.mul_comm b]; exact h) (OrderedFieldFacts.le_of_lt more), fun h => OrderedFieldFacts.mul_lt_mul_of_pos_left h more⟩
  have same : (lightHop (fun event => factor * first event) (fun event => factor' * second event) : Event → Event → R) = lightHop first second := funext fun a => funext fun b => by
    show (if _ ∧ _ then (1 : R) else 0) = if _ ∧ _ then 1 else 0
    simp only [less positive, less other_positive]
  rw [area_swept_across_moment_is_net across, area_swept_across_moment_is_net other_across, same, net_is_the_same_at_every_moment_after_the_start along same_events moment (same ▸ other_moment) no_later_start no_later_start_either]

end NetIsKept
