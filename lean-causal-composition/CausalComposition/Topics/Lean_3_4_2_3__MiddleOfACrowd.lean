/-
  3.4.2.3 The middle of a crowd of arrows keeps the tick
  ======================================================

  Companion: topics/3__quantum/3_4_2__quantum-action/3_4_2_3__middle-of-a-crowd/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Events show whole numbers, and each may go round a ring of places. An arrow is turned by the action, and arrows add.
  1. Adding over all histories. `addedOver`: let each event of a list go once round all the places, and add the arrows. On a ring it makes no difference where the round begins
     (`addedOver_eq_addedOver_of_goesRound`), nor whether it goes one way or the other (`addedOver_neg`).
  2. All histories at once. `all_histories_together_turn_as_the_balanced_one`: if the pushes balance at the events that are free, then all the arrows together are the arrow of the
     balanced history, times one number that knows neither the ends nor the history. It is what a change does to the action (3.4.2.2), used at every event at once.
  3. One tick of a crowd. `crowd_set_off_is_crowd_at_rest_carried_by_tick`: clocks that pull each other by gaps, and a crowd of arrows over all they could show. Set the crowd off with a
     step. After a tick it is the crowd at rest, carried to where the clocks' tick goes.
  4. `middle_of_crowd_keeps_tick`: so if a crowd is even about a place, then after any number of ticks it is even about the place that the clocks' ticks lead to.

  Assumed, and not derived: that the action turns the arrow, that arrows add, that a step counts by its square, and how far one unit of action turns the arrow. Known: the sum over
  paths, that for squares it is the arrow of one path times a fixed number, and that the middle of a crowd moves like a thrown thing.
-/
import CausalComposition.Topics.Lean_3_4_2_2__BalanceOfPushes

namespace MiddleOfACrowd

open EvenHere SquaresHere AnyNumberOfSteps TotalOfClocks BalanceOfPushes
open CircleOp.E

variable {E I K : Type} [Entries E] [Entries I] [DecidableEq E] [DecidableEq I] [Lean.Grind.CommRing K]

/-! ## 1. Adding the arrows of all histories -/

omit [Entries E] in
/-- **The arrows of all histories, added.** Plain words: begin from what is shown, let each event of the list go once round all the places, and add the arrows. Events that aren't on the
list are held. Formally: Σ over b₁, …, bₙ < places of arrow(shown + b₁·unit e₁ + … + bₙ·unit eₙ). -/
def addedOver (places : Nat) : List E → ((E → Int) → K) → (E → Int) → K
  | [], arrow, shown => arrow shown
  | e :: free, arrow, shown => rsum (fun b => addedOver places free arrow fun f => shown f + b * unit e f) places

/-- **A ring of places.** Moving an event once round all the places brings its arrow home. -/
def GoesRound (places : Nat) (arrow : (E → Int) → K) : Prop := ∀ shown e, arrow (fun f => shown f + places * unit e f) = arrow shown

omit [Entries E] in
/-- Only histories that differ on the list count. -/
theorem addedOver_congr {places : Nat} {arrow other : (E → Int) → K} : ∀ (free : List E) (shown : E → Int),
    (∀ history, (∀ e, e ∉ free → history e = shown e) → arrow history = other history) → addedOver places free arrow shown = addedOver places free other shown
  | [], shown, same => same shown fun _ _ => rfl
  | e :: free, shown, same => rsum_congr _ fun b _ => addedOver_congr free _ fun history held => same history fun f out => by
      rw [held f fun h => out (List.mem_cons_of_mem _ h), show unit e f = 0 from ite_eq_right fun h => out (List.mem_cons.2 (.inl h)), Int.mul_zero, Int.add_zero]

omit [Entries E] in
/-- Adding from a history is adding the changes to it. -/
theorem addedOver_add_left {places : Nat} (arrow : (E → Int) → K) (history : E → Int) : ∀ (free : List E) (shown : E → Int),
    addedOver places free (fun change => arrow fun f => history f + change f) shown = addedOver places free arrow fun f => history f + shown f
  | [], _ => rfl
  | _ :: free, _ => rsum_congr _ fun _ _ => (addedOver_add_left arrow history free _).trans (congrArg _ (funext fun _ => (Int.add_assoc _ _ _).symm))

omit [Entries E] in
/-- A number that every arrow is multiplied by comes out in front. -/
theorem addedOver_mul {places : Nat} (c : K) (arrow : (E → Int) → K) : ∀ (free : List E) (shown : E → Int),
    addedOver places free (fun history => c * arrow history) shown = c * addedOver places free arrow shown
  | [], _ => rfl
  | _ :: free, _ => (rsum_congr _ fun _ _ => addedOver_mul c arrow free _).trans (rsum_mul _ _ _)

omit [Entries E] in
/-- The sum goes round as each arrow does. -/
theorem addedOver_goesRound {places : Nat} {arrow : (E → Int) → K} (round : GoesRound places arrow) : ∀ free : List E, GoesRound places (addedOver places free arrow)
  | [] => round
  | e :: free => fun shown g => rsum_congr _ fun b _ => by
      rw [show (fun f => shown f + places * unit g f + b * unit e f) = fun f => (shown f + b * unit e f) + places * unit g f from funext fun f => by constructive_ring]
      exact addedOver_goesRound round free _ g

/-- Going round a ring, it makes no difference where one begins. -/
theorem rsum_add_left {places : Nat} {arrow : Int → K} (round : ∀ n, arrow (n + places) = arrow n) (first : Int) :
    rsum (fun b => arrow (first + b)) places = rsum (fun b => arrow b) places := by
  have one_on (c : Int) : rsum (fun b => arrow (c + 1 + b)) places = rsum (fun b => arrow (c + b)) places := by
    have front : rsum (fun b : Nat => arrow (c + b)) (places + 1) = _ := rsum_shift _ places
    have back : rsum (fun b : Nat => arrow (c + b)) (places + 1) = rsum (fun b : Nat => arrow (c + b)) places + arrow (c + places) := rfl
    rw [back, round, show arrow (c + ((0 : Nat) : Int)) = arrow c from congrArg arrow (Int.add_zero c)] at front
    rw [show (fun b : Nat => arrow (c + 1 + b)) = fun b : Nat => arrow (c + ((b + 1 : Nat) : Int)) from funext fun b => congrArg arrow (by rw [Int.natCast_succ]; constructive_ring)]
    rw [show rsum (fun b : Nat => arrow (c + ((b + 1 : Nat) : Int))) places = (arrow c + rsum (fun b : Nat => arrow (c + ((b + 1 : Nat) : Int))) places) - arrow c by constructive_ring, ← front]; constructive_ring
  have nought : rsum (fun b : Nat => arrow (0 + b)) places = rsum (fun b => arrow b) places := rsum_congr _ fun b _ => congrArg arrow (Int.zero_add _)
  have up (n : Nat) : rsum (fun b => arrow ((n : Int) + b)) places = rsum (fun b => arrow b) places := by
    induction n with
    | zero => exact nought
    | succ n ih => rw [Int.natCast_succ, one_on, ih]
  have down (n : Nat) : rsum (fun b => arrow (-(n : Int) + b)) places = rsum (fun b => arrow b) places := by
    induction n with
    | zero => exact nought
    | succ n ih => rw [← one_on, show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by rw [Int.natCast_succ]; constructive_ring, ih]
  cases first with
  | ofNat n => exact up n
  | negSucc n => exact down (n + 1)

/-- Nor does it which way one goes. -/
theorem rsum_neg {places : Nat} {arrow : Int → K} (round : ∀ n, arrow (n + places) = arrow n) : rsum (fun b => arrow (-b)) places = rsum (fun b => arrow b) places := by
  have back : ∀ n : Nat, rsum (fun b : Nat => arrow (-b)) n = rsum (fun b : Nat => arrow (1 - n + b)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show rsum (fun b : Nat => arrow (-b)) n + arrow (-n) = _
      rw [ih, rsum_shift, show arrow (1 - ((n + 1 : Nat) : Int) + ((0 : Nat) : Int)) = arrow (-n) from congrArg arrow (by rw [Int.natCast_succ, Int.natCast_zero]; constructive_ring),
        rsum_congr (f := fun b : Nat => arrow (1 - ((n + 1 : Nat) : Int) + ((b + 1 : Nat) : Int))) n fun b _ => congrArg arrow (show _ = 1 - (n : Int) + b by rw [Int.natCast_succ, Int.natCast_succ]; constructive_ring)]
      constructive_ring
  rw [back, rsum_add_left round]

omit [Entries E] in
/-- **On a ring only the held events matter.** Plain words: two histories that agree at the held events have the same crowd of histories, so their arrows add to the same. -/
theorem addedOver_eq_addedOver_of_goesRound {places : Nat} {arrow : (E → Int) → K} (round : GoesRound places arrow) : ∀ (free : List E) {shown other : E → Int},
    (∀ e, e ∉ free → shown e = other e) → addedOver places free arrow shown = addedOver places free arrow other
  | [], _, _, held => congrArg arrow (funext fun e => held e List.not_mem_nil)
  | e :: free, shown, other, held => by
      let between : E → Int := fun f => if f = e then other e else shown f
      have there : between e = other e := ite_eq_left rfl
      have turned (n : Int) : addedOver places free arrow (fun f => between f + (n + places) * unit e f) = addedOver places free arrow fun f => between f + n * unit e f := by
        rw [show (fun f => between f + (n + places) * unit e f) = fun f => (between f + n * unit e f) + places * unit e f from funext fun f => by constructive_ring]
        exact addedOver_goesRound round free _ e
      have moved := rsum_add_left (arrow := fun n => addedOver places free arrow fun f => between f + n * unit e f) turned (shown e - other e)
      refine Eq.trans (rsum_congr _ fun b _ => congrArg _ (funext fun f => ?_)) (moved.trans (rsum_congr _ fun b _ => addedOver_eq_addedOver_of_goesRound round free fun f out => congrArg (· + b * unit e f) ?_))
      · by_cases same : f = e
        · rw [same, there, show unit e e = 1 from ite_eq_left rfl]; constructive_ring
        · rw [show unit e f = 0 from ite_eq_right same, show between f = shown f from ite_eq_right same]; constructive_ring
      · by_cases same : f = e
        · rw [same, there]
        · rw [show between f = shown f from ite_eq_right same]
          exact held f fun h => (List.mem_cons.1 h).elim same out

omit [Entries E] in
/-- **All histories, seen in a mirror.** -/
theorem addedOver_neg {places : Nat} {arrow : (E → Int) → K} (round : GoesRound places arrow) : ∀ (free : List E) (shown : E → Int),
    addedOver places free (fun history => arrow fun f => -history f) shown = addedOver places free arrow fun f => -shown f
  | [], _ => rfl
  | e :: free, shown => by
      refine Eq.trans (rsum_congr _ fun b _ => (addedOver_neg round free _).trans (congrArg _ (funext fun f => ?_)))
        (rsum_neg (arrow := fun n => addedOver places free arrow fun f => -shown f + n * unit e f) fun n => ?_)
      · constructive_ring
      · show addedOver places free arrow (fun f => -shown f + (n + places) * unit e f) = _
        rw [show (fun f => -shown f + (n + places) * unit e f) = fun f => (-shown f + n * unit e f) + places * unit e f from funext fun f => by constructive_ring]
        exact addedOver_goesRound round free _ e

/-! ## 2. All histories together -/

/-- A whole number of rounds more doesn't turn an arrow. -/
theorem map_add_mul_eq_map {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) (a c : Int) : turn (a + places * c) = turn a := by
  rw [together, turn_home_after_any_number_of_turns together once_round]; constructive_ring

omit [DecidableEq E] in
/-- With every leg counted both ways, n times the change costs n times n as much. -/
theorem legAction_mul_of_symm {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) (n : Int) (change : E → Int) : legAction leg (fun e => n * change e) = n * (n * legAction leg change) := by
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ?_
  rw [two_mul_legAction same_both_ways, show 2 * (n * (n * legAction leg change)) = n * (n * (2 * legAction leg change)) by constructive_ring, two_mul_legAction same_both_ways, ← total_times, ← total_times]
  exact total_congr fun e => by rw [← total_times, ← total_times]; exact total_congr fun f => by constructive_ring

omit [DecidableEq E] in
/-- What a change does to an action with a steady pull at each event: the piece of 3.4.2.2, with what the pull brings. -/
theorem legAction_add_add_total (leg : E → E → Int) (given shown change : E → Int) :
    legAction leg (fun e => shown e + change e) + (total fun e => (shown e + change e) * given e) =
      (legAction leg shown + total fun e => shown e * given e) + legAction leg change + total fun e => change e * (given e - pullOn (bothWays leg) shown e) := by
  rw [action_after_change_equal_own_actions_less_change_times_push, show (total fun e => (shown e + change e) * given e) = (total fun e => shown e * given e) + total fun e => change e * given e from
    (total_congr fun e => Int.add_mul _ _ _).trans (total_add _ _), show (total fun e => change e * (given e - pullOn (bothWays leg) shown e)) =
    (total fun e => change e * given e) + -1 * total fun e => change e * pullOn (bothWays leg) shown e by rw [← total_times, ← total_add]; exact total_congr fun e => by constructive_ring]
  constructive_ring

/-- On a ring, moving an event once round changes the action by whole rounds. -/
theorem goesRound_legAction {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) (given : E → Int) :
    GoesRound places fun shown => turn (legAction leg shown + total fun e => shown e * given e) := fun shown e => by
  show turn _ = turn _
  rw [legAction_add_add_total, legAction_mul_of_symm same_both_ways, show (total fun f => places * unit e f * (given f - pullOn (bothWays leg) shown f)) = places * (given e - pullOn (bothWays leg) shown e) from
    (total_congr fun f => Int.mul_assoc _ _ _).trans ((total_times _ _).trans (congrArg _ (total_unit_mul e _))), map_add_mul_eq_map together once_round, map_add_mul_eq_map together once_round]

/-- **All histories together turn as the balanced one does.** Plain words: hold some events of a net and let the others go round all the places. Give each history an arrow, turned by its action,
and add them all. If the pushes at the free events of one history leave over only what is given there, then the whole sum is that history's own arrow, times one number. The number is
the same sum with nothing shown at the held events and nothing given. So it knows neither the ends nor the history. No turn has to be large, and nothing is left out.
Shape: the crowd of histories is one and the same hill of arrows, set down at the balanced one. Formally: Σ_y turn(A(y)) = turn(A(x))·Σ_h turn(A₀(h)), over all y that agree with x where events
are held, with A(y) = `legAction` y + Σₑ y(e)·given(e) and A₀ the same with nothing given. -/
theorem all_histories_together_turn_as_the_balanced_one {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1)
    {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) {given shown start : E → Int} {free : List E}
    (balanced : ∀ e, e ∈ free → pullOn (bothWays leg) shown e = given e) (held : ∀ e, e ∉ free → start e = shown e) :
    addedOver places free (fun history => turn (legAction leg history + total fun e => history e * given e)) start =
      turn (legAction leg shown + total fun e => shown e * given e) * addedOver places free (fun change => turn (legAction leg change)) fun _ => 0 := by
  rw [addedOver_eq_addedOver_of_goesRound (goesRound_legAction together once_round same_both_ways given) free (other := fun e => shown e + 0) fun e out => (held e out).trans (Int.add_zero _).symm,
    ← addedOver_add_left _ shown free fun _ => 0, ← addedOver_mul]
  refine addedOver_congr free _ fun change zero => ?_
  show turn _ = _
  rw [legAction_add_add_total, show (total fun e => change e * (given e - pullOn (bothWays leg) shown e)) = 0 from (total_congr fun e => by
    by_cases on_list : e ∈ free
    · rw [balanced e on_list]; constructive_ring
    · rw [zero e on_list]; constructive_ring).trans total_zero, Int.add_zero, together]

/-! ## 3. One tick of a crowd -/

/-- **What one tick costs.** Plain words: each clock's step by its square, less what the links between the clocks are stretched, link by link, by strength times gap squared, and twice each clock's
rest times what it shows. The tick of core result 2.11 is where the pushes of two such ticks balance. -/
def tickAction (strength : I → I → Int) (rest now next : I → Int) : Int :=
  (total fun i => (next i - now i) * (next i - now i)) - legAction strength now + 2 * total fun i => now i * rest i

/-- The turning on from place to place that a crowd has when it goes on by `step`: each clock's distance from the middle, times its step, twice. -/
def slant (step change : I → Int) : Int := 2 * total fun i => change i * step i

/-- **A crowd of arrows after a tick.** Plain words: a crowd has an arrow for everything that the clocks could show together. To find its arrow for what they show next, go through all that they could
show now, turn each arrow by what that tick costs, and add. -/
def afterTick (turn : Int → K) (places : Nat) (strength : I → I → Int) (rest : I → Int) (crowd : (I → Int) → K) (next : I → Int) : K :=
  addedOver places Entries.list (fun now => crowd now * turn (tickAction strength rest now next)) fun _ => 0

omit [DecidableEq I] in
/-- **The cost of a tick, near a tick that the clocks keep.** Plain words: let the clocks show something else, now and next. The cost is that of the tick they keep, that of the change by itself
with no rest, and two slants: the step that is made, at the far end, less the step before, at the near end. The balance of pushes is what turns the one step into the other. -/
theorem tickAction_add_add {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) {rest before now next : I → Int} (tick : ClocksTick strength rest before now next) (change after : I → Int) :
    tickAction strength rest (fun i => now i + change i) (fun i => next i + after i) =
      tickAction strength rest now next + tickAction strength (fun _ => 0) change after + slant (fun i => next i - now i) after - slant (fun i => now i - before i) change := by
  unfold tickAction slant
  have pull (i : I) : pullOn (bothWays strength) now i = 2 * pullOn strength now i := by
    unfold pullOn bothWays; rw [← total_times]; exact total_congr fun j => by rw [equal_both_sides j i]; constructive_ring
  have squares : (total fun i => (next i + after i - (now i + change i)) * (next i + after i - (now i + change i))) = (total fun i => (next i - now i) * (next i - now i)) + ((total fun i => (after i - change i) * (after i - change i)) +
      (2 * (total fun i => after i * (next i - now i)) + -2 * total fun i => change i * (next i - now i))) := by
    rw [← total_times, ← total_times, ← total_add, ← total_add, ← total_add]; exact total_congr fun i => by constructive_ring
  have rests : (total fun i => (now i + change i) * rest i) = (total fun i => now i * rest i) + total fun i => change i * rest i := by
    rw [← total_add]; exact total_congr fun i => Int.add_mul _ _ _
  have none : (total fun i => change i * 0) = 0 := (total_congr fun i => Int.mul_zero _).trans total_zero
  have kept : (total fun i => change i * pullOn (bothWays strength) now i) = 2 * (total fun i => change i * (next i - now i)) + (-2 * (total fun i => change i * rest i) + -2 * total fun i => change i * (now i - before i)) := by
    rw [← total_times, ← total_times, ← total_times, ← total_add, ← total_add]; exact total_congr fun i => by rw [pull, tick i]; constructive_ring
  rw [squares, rests, none, action_after_change_equal_own_actions_less_change_times_push, kept]; constructive_ring

omit [DecidableEq I] in
/-- With no rest, a tick seen in a mirror costs the same. -/
theorem tickAction_neg {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (now next : I → Int) :
    tickAction strength (fun _ => 0) (fun i => -now i) (fun i => -next i) = tickAction strength (fun _ => 0) now next := by
  unfold tickAction
  rw [legAction_neg equal_both_sides, show (total fun i => (-next i - -now i) * (-next i - -now i)) = total fun i => (next i - now i) * (next i - now i) from total_congr fun i => by constructive_ring,
    show (total fun i => -now i * 0) = total fun i => now i * 0 from total_congr fun i => by constructive_ring]

omit [DecidableEq I] in
/-- With no rest, changes n times as large cost n times n as much. -/
theorem tickAction_mul_mul {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (n : Int) (now next : I → Int) :
    tickAction strength (fun _ => 0) (fun i => n * now i) (fun i => n * next i) = n * (n * tickAction strength (fun _ => 0) now next) := by
  unfold tickAction
  have none (now : I → Int) : (total fun i => now i * 0) = 0 := (total_congr fun i => Int.mul_zero _).trans total_zero
  rw [legAction_mul_of_symm equal_both_sides, none, none, show (total fun i => (n * next i - n * now i) * (n * next i - n * now i)) = n * (n * total fun i => (next i - now i) * (next i - now i)) by
    rw [← total_times, ← total_times]; exact total_congr fun i => by constructive_ring]
  constructive_ring

omit [DecidableEq I] in
/-- On a ring, whole rounds change no arrow: neither for what is shown now, nor for what is shown next. -/
theorem map_tickAction_add_mul {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {strength : I → I → Int}
    (equal_both_sides : ∀ i j, strength i j = strength j i) (rest now next change after : I → Int) :
    turn (tickAction strength rest (fun i => now i + places * change i) fun i => next i + places * after i) = turn (tickAction strength rest now next) := by
  have slanted (step change : I → Int) : slant step (fun i => places * change i) = places * slant step change := by
    unfold slant; rw [show (total fun i => places * change i * step i) = places * total fun i => change i * step i from (total_congr fun i => Int.mul_assoc _ _ _).trans (total_times _ _)]; constructive_ring
  rw [tickAction_add_add equal_both_sides (before := fun i => 2 * now i - next i + rest i + pullOn strength now i) (fun i => by
    show next i = 2 * now i - (2 * now i - next i + rest i + pullOn strength now i) + rest i + pullOn strength now i; constructive_ring), tickAction_mul_mul equal_both_sides, slanted, slanted,
    show ∀ a b c d : Int, a + places * b + places * c - places * d = a + places * (b + c - d) from fun a b c d => by constructive_ring, map_add_mul_eq_map together once_round]

/-- A crowd goes round after a tick, if it does before. -/
theorem goesRound_afterTick {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {strength : I → I → Int}
    (equal_both_sides : ∀ i j, strength i j = strength j i) (rest : I → Int) (crowd : (I → Int) → K) : GoesRound places (afterTick turn places strength rest crowd) := fun next e =>
  addedOver_congr _ _ fun now _ => congrArg (crowd now * ·) (by
    have h := map_tickAction_add_mul together once_round equal_both_sides rest now next (fun _ => 0) (unit e)
    rw [show (fun i => now i + (places : Int) * 0) = now from funext fun i => by constructive_ring] at h; exact h)

/-- **A crowd that is set off is the crowd at rest, carried along by the tick.** Plain words: take clocks that pull each other equally, and a tick that they keep. Take any crowd of arrows over what
they could show, and set it down with its middle at what they show now, slanted by the step they have just made. After a tick it is what the same crowd becomes when it is left at rest at nought,
set down at what the clocks show next, slanted by the step they make now. One turn is common to all its arrows. It holds for a crowd of any shape, and for a turn of any size: nothing has to be
small, and nothing is left out. Shape: the crowd changes its shape as it would at home, and rides along. -/
theorem crowd_set_off_is_crowd_at_rest_carried_by_tick {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {strength : I → I → Int}
    (equal_both_sides : ∀ i j, strength i j = strength j i) {rest before now next : I → Int} (tick : ClocksTick strength rest before now next) {crowd still : (I → Int) → K} (round : GoesRound places still)
    (set_off : ∀ change, crowd (fun i => now i + change i) = still change * turn (slant (fun i => now i - before i) change)) (after : I → Int) :
    afterTick turn places strength rest crowd (fun i => next i + after i) =
      turn (tickAction strength rest now next) * (afterTick turn places strength (fun _ => 0) still after * turn (slant (fun i => next i - now i) after)) := by
  have near (change : I → Int) : crowd (fun i => now i + change i) * turn (tickAction strength rest (fun i => now i + change i) fun i => next i + after i) =
      turn (tickAction strength rest now next) * turn (slant (fun i => next i - now i) after) * (still change * turn (tickAction strength (fun _ => 0) change after)) := by
    have undone : turn (slant (fun i => now i - before i) change) * turn (-slant (fun i => now i - before i) change) = 1 := by
      rw [← together, Int.add_right_neg, show (0 : Int) = places * 0 from (Int.mul_zero _).symm]; exact turn_home_after_any_number_of_turns together once_round 0
    rw [set_off, tickAction_add_add equal_both_sides tick, Int.sub_eq_add_neg, together, together, together]
    rw [show ∀ a b c d e f : K, a * b * (c * d * e * f) = c * e * (a * d) * (b * f) from fun a b c d e f => by constructive_ring, undone]; constructive_ring
  have from_now (history : I → Int) : (fun i => now i + (history i - now i)) = history := funext fun i => by constructive_ring
  have round_here : GoesRound places fun history => crowd history * turn (tickAction strength rest history fun i => next i + after i) := fun history e => by
    show crowd _ * _ = crowd _ * _
    have h := map_tickAction_add_mul together once_round equal_both_sides (fun _ => 0) (fun i => history i - now i) after (unit e) fun _ => 0
    rw [show (fun i => after i + (places : Int) * 0) = after from funext fun i => by constructive_ring] at h
    have here := near fun i => history i - now i
    have there := near fun i => history i - now i + places * unit e i
    rw [from_now] at here
    rw [show (fun i => now i + (history i - now i + places * unit e i)) = fun i => history i + places * unit e i from funext fun i => by constructive_ring, round, h] at there
    exact there.trans here.symm
  unfold afterTick
  rw [addedOver_eq_addedOver_of_goesRound round_here Entries.list (other := fun i => now i + 0) fun e out => absurd (Entries.all e) out, ← addedOver_add_left _ now _ fun _ => 0,
    show ∀ a b c : K, a * (b * c) = a * c * b from fun a b c => by constructive_ring, ← addedOver_mul]
  exact addedOver_congr _ _ fun change _ => near change

/-! ## 4. The middle -/

/-- **A crowd with a middle.** Plain words: a crowd is even about a place, and goes on by a step, if, once its slant is taken off, it is the same on both sides: an arrow so far one way is the arrow
as far the other way. Shape: a hill seen in a mirror that stands at the middle. It says where the crowd's mirror is. It doesn't say that much of the crowd is there: two hills, one on either side,
have a middle too. Nor that there is one middle only: a crowd that is the same everywhere, or nought everywhere, is even about every place. -/
def IsEvenAbout (turn : Int → K) (places : Nat) (crowd : (I → Int) → K) (middle step : I → Int) : Prop :=
  ∃ still : (I → Int) → K, (∀ change, still (fun i => -change i) = still change) ∧ GoesRound places still ∧ ∀ change, crowd (fun i => middle i + change i) = still change * turn (slant step change)

/-- A crowd at rest that is even about nought stays so. -/
theorem even_crowd_at_rest_stays_even {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {strength : I → I → Int}
    (equal_both_sides : ∀ i j, strength i j = strength j i) {still : (I → Int) → K} (even : ∀ change, still (fun i => -change i) = still change) (round : GoesRound places still) (next : I → Int) :
    afterTick turn places strength (fun _ => 0) still (fun i => -next i) = afterTick turn places strength (fun _ => 0) still next := by
  have round_here : GoesRound places fun now => still now * turn (tickAction strength (fun _ => 0) now next) := fun now e => by
    show still _ * turn _ = _
    have h := map_tickAction_add_mul together once_round equal_both_sides (fun _ => 0) now next (unit e) fun _ => 0
    rw [show (fun i => next i + (places : Int) * 0) = next from funext fun i => by constructive_ring] at h
    rw [round, h]
  refine Eq.trans (addedOver_congr _ _ fun now _ => ?_) (addedOver_neg round_here Entries.list fun _ => 0)
  have h := tickAction_neg equal_both_sides now fun i => -next i
  rw [show (fun i => - -next i) = next from funext fun i => Int.neg_neg _] at h
  show _ = still _ * _
  rw [even, h]

/-- A crowd of arrows after so many ticks. -/
def afterTicks (turn : Int → K) (places : Nat) (strength : I → I → Int) (rest : I → Int) (crowd : (I → Int) → K) : Nat → (I → Int) → K
  | 0 => crowd
  | ticks + 1 => afterTick turn places strength rest (afterTicks turn places strength rest crowd ticks)

/-- **The middle of a crowd of arrows keeps the tick.** Plain words: take any net of clocks that pull each other equally, each with its rest, and let them tick. Take a crowd of arrows that is even
about what they show at the start, and goes on by their first step. After any number of ticks it is even about what the clocks show then, and goes on by the step they have just made. So
nobody has to tell the crowd's middle to leave no push over. It holds for every crowd with a middle, wide or narrow, and for a turn of any size. The turn sets how sharp the crowd is, and not
where its middle goes. On a ring with an even number of places a crowd can vanish in a tick, and then the statement is empty; on an odd one, with a turn that first comes home after all the places, it
can't (by hand, on the page). Formally, with x(t) for the clocks: even about x(1) with step x(1) − x(0) → after t ticks even about x(t + 1) with step x(t + 1) − x(t). -/
theorem middle_of_crowd_keeps_tick {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1) {strength : I → I → Int}
    (equal_both_sides : ∀ i j, strength i j = strength j i) {rest : I → Int} {shown : Nat → I → Int} (kept : ∀ t, ClocksTick strength rest (shown t) (shown (t + 1)) (shown (t + 2))) {crowd : (I → Int) → K}
    (even : IsEvenAbout turn places crowd (shown 1) fun i => shown 1 i - shown 0 i) :
    ∀ ticks, IsEvenAbout turn places (afterTicks turn places strength rest crowd ticks) (shown (ticks + 1)) fun i => shown (ticks + 1) i - shown ticks i
  | 0 => even
  | ticks + 1 => by
      obtain ⟨still, same, round, set_off⟩ := middle_of_crowd_keeps_tick together once_round equal_both_sides kept even ticks
      refine ⟨fun after => turn (tickAction strength rest (shown (ticks + 1)) (shown (ticks + 2))) * afterTick turn places strength (fun _ => 0) still after, fun after => ?_, fun after e => ?_, fun after => ?_⟩
      · exact congrArg _ (even_crowd_at_rest_stays_even together once_round equal_both_sides same round after)
      · exact congrArg _ (goesRound_afterTick together once_round equal_both_sides _ still after e)
      · exact (crowd_set_off_is_crowd_at_rest_carried_by_tick together once_round equal_both_sides (kept ticks) round set_off after).trans (by
          show _ = turn _ * afterTick turn places strength _ still after * _; constructive_ring)

end MiddleOfACrowd
