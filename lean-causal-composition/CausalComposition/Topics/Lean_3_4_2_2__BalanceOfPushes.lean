/-
  3.4.2.2 The tick is a balance of pushes
  =======================================

  Companion: topics/3__quantum/3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Events on a finite net, whole numbers. Each leg of the net joins two events, and its action goes by the gap between what they show.
  1. The piece. `action_after_change_equal_own_actions_less_change_times_push`: change what any number of events show. The action becomes that of the history and that of the
     change by itself, less the change at each event times the push left over there. It is exact, for a change of any size.
  2. So the pushes balance exactly where a change costs what it would cost by itself (`pushes_balance_if_and_only_if_change_costs_only_its_own_action`), and, with every leg seen
     from both its ends, where a change and its opposite cost the same (`pushes_balance_if_and_only_if_opposite_changes_cost_the_same`).
     `balanced_history_least_if_and_only_if_no_change_costs_below_nought`: when balanced is also least.
  3. Clocks. `tick_kept_if_and_only_if_pushes_leave_only_rest`: a clock's tick is a balance of pushes, those of its own ticks before and after and those of its neighbours.
     `tick_kept_if_and_only_if_opposite_changes_cost_the_same` has it for squares, `tick_kept_if_and_only_if_change_costs_only_its_own_action` for the action counted in halves.
  4. `clocks_have_one_action_if_and_only_if_pushes_returned`: there is such an action at all only if each push is returned, equal and opposite.
  5. Arrows. `arrows_times_turn_by_push_less_one_add_to_nought`: add the arrows of one event over all it could show, each turned by the action. Then the turn by the push left over
     is, on the whole sum, no turn. No balance is put in. Along an even surface the arrows cancel unless the
     push left over is a whole turn (`arrows_along_even_surface_cancel_unless_push_is_whole_turn`). The angle of refracted light is read from that, with no push left over, and
     a grating's angles with whole turns.

  Assumed in 5, and not derived: that the action turns the arrow and that arrows add. The angle itself, with its sines and the cost of a step in water, is in checks.py and not here. Known: the balance on whole steps is discrete mechanics, and 5 is the rule behind the
  equations of motion of a sum over paths.
-/
import CausalComposition.Topics.Lean_3_3_3_4_26__TotalOfClocks

namespace BalanceOfPushes

open EvenHere SquaresHere AnyNumberOfSteps TotalOfClocks

variable {E I : Type} [Entries E] [Entries I]

/-! ## 1. The piece: what a change does to the action -/

/-- **The halved action of a gap:** 1 + 2 + … + d, the stairs up to d. Plain words: each step of the gap costs one more than the step before. Shape: a triangle of steps.
Formally: d(d + 1)/2, for gaps below nought too. Both ways round it makes a square: `triangle d + triangle (-d) = d * d`. -/
def triangle (d : Int) : Int := d * (d + 1) / 2

/-- Two such triangles make a rectangle, d by d + 1. -/
theorem two_mul_triangle (d : Int) : 2 * triangle d = d * (d + 1) := by
  unfold triangle
  refine Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ?_)
  rw [Int.mul_emod, Int.add_emod]
  rcases WholeNumberFacts.Int.emod_two_eq d with h | h <;> rw [h] <;> decide

/-- **Two gaps end to end.** Shape: two small triangles and a rectangle, d by g, make the big one. The rectangle is all that the two have to do with each other. -/
theorem triangle_add (d g : Int) : triangle (d + g) = triangle d + triangle g + d * g := by
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ?_
  rw [two_mul_triangle, show 2 * (triangle d + triangle g + d * g) = 2 * triangle d + 2 * triangle g + 2 * (d * g) by constructive_ring, two_mul_triangle, two_mul_triangle]; constructive_ring

/-- **The action of a history on a net.** `leg e f` says how much the leg from e to f counts, nought for no leg. Plain words: go through all the legs, and add up what each one's
gap costs. The gap is what f shows less what e shows. A leg listed in both directions counts its gap squared, once. -/
def legAction (leg : E → E → Int) (shown : E → Int) : Int := total fun e => total fun f => leg e f * triangle (shown f - shown e)

/-- What joins e and f, whichever way the leg runs. It is the same seen from e and from f, so with legs the pushes at the two ends are always equal and opposite. -/
def bothWays (leg : E → E → Int) (e f : E) : Int := leg e f + leg f e

/-- Going leg by leg or event by event: the gaps of a history times the gaps of a change are minus the change at each event times the push left over there. -/
theorem total_total_mul_sub (leg : E → E → Int) (shown change : E → Int) :
    (total fun e => total fun f => leg e f * ((shown f - shown e) * (change f - change e))) = -1 * total fun e => change e * pullOn (bothWays leg) shown e := by
  have there : (total fun e => total fun f => leg e f * ((shown f - shown e) * change f)) = total fun e => total fun f => -1 * (change e * (leg f e * (shown f - shown e))) :=
    (total_swap _).trans (total_congr fun e => total_congr fun f => by constructive_ring)
  have opened : (total fun e => total fun f => leg e f * ((shown f - shown e) * (change f - change e))) =
      (total fun e => total fun f => leg e f * ((shown f - shown e) * change f)) + total fun e => total fun f => -1 * (change e * (leg e f * (shown f - shown e))) := by
    rw [← total_add]; exact total_congr fun e => by rw [← total_add]; exact total_congr fun f => by constructive_ring
  rw [opened, there, ← total_add, ← total_times]
  refine total_congr fun e => ?_
  rw [← total_add]; unfold pullOn bothWays; rw [← total_times, ← total_times]
  exact total_congr fun f => by constructive_ring

/-- **What a change does to the action.** Plain words: let any number of events show something else. What the action becomes has three parts: the action of the history, the action
the change has by itself, and, for each event, the change there times the push left over there. The push left over at an event is what all its legs pull it by, added up
(`pullOn`). Shape: a slope and a bend. The slope is the leftover push, and the bend is the same wherever one stands. Nothing is dropped, so no change has to be small.
Formally: A(x + h) = A(x) + A(h) − Σₑ h(e)·push(e). -/
theorem action_after_change_equal_own_actions_less_change_times_push (leg : E → E → Int) (shown change : E → Int) :
    legAction leg (fun e => shown e + change e) = legAction leg shown + legAction leg change - total fun e => change e * pullOn (bothWays leg) shown e := by
  have opened : legAction leg (fun e => shown e + change e) = (legAction leg shown + legAction leg change) + total fun e => total fun f => leg e f * ((shown f - shown e) * (change f - change e)) := by
    unfold legAction; rw [← total_add, ← total_add]
    refine total_congr fun e => ?_
    rw [← total_add, ← total_add]; refine total_congr fun f => ?_
    rw [show shown f + change f - (shown e + change e) = (shown f - shown e) + (change f - change e) by constructive_ring, triangle_add]; constructive_ring
  rw [opened, total_total_mul_sub]; constructive_ring

/-! ## 2. Balanced, and least -/

/-- **Balanced is where a change costs only its own action.** Plain words: hold some events and leave the others free. The pushes at the free ones come to `given` exactly when any change of
theirs costs what it costs by itself, less the change times what is given. With nothing given: standing on a balanced history is like standing on level ground.
Formally: push(e) = given(e) at every free e ↔ A(x + h) = A(x) + A(h) − Σₑ h(e)·given(e) for every h that leaves the others alone. -/
theorem pushes_balance_if_and_only_if_change_costs_only_its_own_action [DecidableEq E] (leg : E → E → Int) (shown given : E → Int) (free : E → Prop) :
    (∀ e, free e → pullOn (bothWays leg) shown e = given e) ↔
      ∀ change : E → Int, (∀ e, change e ≠ 0 → free e) → legAction leg (fun e => shown e + change e) = legAction leg shown + legAction leg change - total fun e => change e * given e := by
  constructor
  · intro balanced change held
    rw [action_after_change_equal_own_actions_less_change_times_push]
    refine congrArg _ (total_congr fun e => ?_)
    by_cases still : change e = 0
    · rw [still, Int.zero_mul, Int.zero_mul]
    · rw [balanced e (held e still)]
  · intro own e free_here
    have h := own (unit e) fun f moved => by
      by_cases same : f = e
      · rw [same]; exact free_here
      · exact absurd (ite_eq_right same) moved
    rw [action_after_change_equal_own_actions_less_change_times_push, total_unit_mul, total_unit_mul] at h
    constructive_linarith

/-- **When balanced is least.** Plain words: let the pushes balance at the free events. Then no change of theirs makes the action smaller exactly when no change, by itself, costs less than
nought. So least is a matter of how the action bends, and the history doesn't come into it. -/
theorem balanced_history_least_if_and_only_if_no_change_costs_below_nought {leg : E → E → Int} {shown : E → Int} {free : E → Prop} [DecidableEq E] (balanced : ∀ e, free e → pullOn (bothWays leg) shown e = 0) :
    (∀ change : E → Int, (∀ e, change e ≠ 0 → free e) → legAction leg shown ≤ legAction leg fun e => shown e + change e) ↔
      ∀ change : E → Int, (∀ e, change e ≠ 0 → free e) → 0 ≤ legAction leg change := by
  have own (change : E → Int) (held : ∀ e, change e ≠ 0 → free e) : legAction leg (fun e => shown e + change e) = legAction leg shown + legAction leg change := by
    rw [(pushes_balance_if_and_only_if_change_costs_only_its_own_action leg shown (fun _ => 0) free).1 balanced change held, show (total fun e => change e * 0) = 0 from (total_congr fun e => Int.mul_zero _).trans total_zero, Int.sub_zero]
  constructor
  · intro least change held
    have h := least change held
    rw [own change held] at h; constructive_linarith
  · intro costs change held
    rw [own change held]; have h := costs change held; constructive_linarith

/-- With every leg counted the same both ways, a change and its opposite have the same action. -/
theorem legAction_neg {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) (change : E → Int) : legAction leg (fun e => -change e) = legAction leg change := by
  unfold legAction; rw [total_swap]
  exact total_congr fun e => total_congr fun f => by rw [same_both_ways f e, show -change e - -change f = change f - change e by constructive_ring]

/-- **With every leg counted both ways, the action is made of squares.** Formally: twice the action is Σₑ Σ_f leg(e, f)·gap², which has each leg twice. -/
theorem two_mul_legAction {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) (shown : E → Int) :
    2 * legAction leg shown = total fun e => total fun f => leg e f * ((shown f - shown e) * (shown f - shown e)) := by
  have again : legAction leg shown = total fun e => total fun f => leg e f * triangle (-(shown f - shown e)) :=
    (legAction_neg same_both_ways shown).symm.trans (total_congr fun e => total_congr fun f => by rw [show -shown f - -shown e = -(shown f - shown e) by constructive_ring])
  have both : 2 * legAction leg shown = legAction leg shown + total fun e => total fun f => leg e f * triangle (-(shown f - shown e)) := by rw [← again]; constructive_ring
  rw [both]; unfold legAction; rw [← total_add]
  refine total_congr fun e => ?_
  rw [← total_add]; refine total_congr fun f => ?_
  have h := triangle_add (shown f - shown e) (-(shown f - shown e))
  rw [Int.add_right_neg, show triangle 0 = 0 from rfl] at h
  rw [← Int.mul_add]; exact congrArg _ (by constructive_linarith)

/-- **Balanced is the middle of a mirror.** Plain words: with every leg counted both ways, the pushes balance at the free events exactly when any change of theirs and its opposite cost the
same. Shape: the bottom of a bowl, the top of a hill or a saddle, all level at the one point. Formally: push(e) = 0 at every free e ↔ A(x + h) = A(x − h) for every such h. -/
theorem pushes_balance_if_and_only_if_opposite_changes_cost_the_same [DecidableEq E] {leg : E → E → Int} (same_both_ways : ∀ e f, leg e f = leg f e) (shown : E → Int) (free : E → Prop) :
    (∀ e, free e → pullOn (bothWays leg) shown e = 0) ↔
      ∀ change : E → Int, (∀ e, change e ≠ 0 → free e) → legAction leg (fun e => shown e + change e) = legAction leg fun e => shown e - change e := by
  have back (change : E → Int) : (legAction leg fun e => shown e - change e) = legAction leg shown + legAction leg change + total fun e => change e * pullOn (bothWays leg) shown e := by
    have h := action_after_change_equal_own_actions_less_change_times_push leg shown fun e => -change e
    rw [legAction_neg same_both_ways, show (total fun e => -change e * pullOn (bothWays leg) shown e) = -1 * total fun e => change e * pullOn (bothWays leg) shown e from
      (total_congr fun e => by constructive_ring).trans (total_times _ _)] at h
    rw [show (fun e => shown e - change e) = fun e => shown e + -change e from funext fun e => Int.sub_eq_add_neg, h]; constructive_ring
  have nothing (change : E → Int) : (total fun e => change e * 0) = 0 := (total_congr fun e => Int.mul_zero _).trans total_zero
  refine (pushes_balance_if_and_only_if_change_costs_only_its_own_action leg shown (fun _ => 0) free).trans ⟨fun own change held => ?_, fun same change held => ?_⟩
  · have h := own change held
    rw [nothing] at h; rw [back]; rw [action_after_change_equal_own_actions_less_change_times_push] at h ⊢; constructive_linarith
  · have h := same change held
    rw [back] at h; rw [nothing]; rw [action_after_change_equal_own_actions_less_change_times_push] at h ⊢; constructive_linarith

/-! ## 3. Clocks: the tick is such a balance -/

/-- **How two events of a net of clocks hang together.** An event is a clock at a moment. A clock's own readings one moment apart: one. Two clocks at one moment: minus the strength
with which the one pulls the other. All else: nought. The minus is the usual one: motion less stretch. -/
def eventStrength [DecidableEq I] {moments : Nat} (strength : I → I → Int) (e f : Fin moments × I) : Int :=
  (unit (e.1.val + 1) f.1.val + unit (f.1.val + 1) e.1.val) * unit e.2 f.2 - unit e.1.val f.1.val * strength e.2 f.2

/-- **The push left over at an event is what the tick misses there.** Formally: next − 2·now + before − the pull of the other clocks. -/
theorem pullOn_eventStrength [DecidableEq I] {moments : Nat} (strength : I → I → Int) (shown : Nat → I → Int) (t : Nat) (inner : t < moments) (j : I) :
    pullOn (eventStrength (moments := moments + 2) strength) (fun e => shown e.1.val e.2) (⟨t + 1, by exact Nat.succ_lt_succ (Nat.lt_succ_of_lt inner)⟩, j) =
      shown (t + 2) j - 2 * shown (t + 1) j + shown t j - pullOn strength (shown (t + 1)) j := by
  have at_moment (s : Fin (moments + 2)) (w : Fin (moments + 2) → Int) : (total fun r => w r * unit s.val r.val) = w s :=
    (total_congr fun r => by rw [show unit s.val r.val = unit s r from by unfold unit; simp only [Fin.ext_iff]]).trans (total_unit w s)
  let next : Fin (moments + 2) := ⟨t + 2, Nat.succ_lt_succ (Nat.succ_lt_succ inner)⟩
  let now : Fin (moments + 2) := ⟨t + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt inner)⟩
  let before : Fin (moments + 2) := ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt inner)⟩
  have row (r : Fin (moments + 2)) : (total fun i => eventStrength strength (now, j) (r, i) * (shown r.val i - shown (t + 1) j)) =
      (shown r.val j - shown (t + 1) j) * unit next.val r.val + ((shown r.val j - shown (t + 1) j) * unit before.val r.val + -1 * (total fun i => strength j i * (shown r.val i - shown (t + 1) j)) * unit now.val r.val) := by
    have h : (total fun i => (unit (t + 2) r.val + unit (r.val + 1) (t + 1)) * (shown r.val i - shown (t + 1) j) * unit j i) = _ := total_unit _ j
    have split : (total fun i => eventStrength strength (now, j) (r, i) * (shown r.val i - shown (t + 1) j)) =
        (total fun i => (unit (t + 2) r.val + unit (r.val + 1) (t + 1)) * (shown r.val i - shown (t + 1) j) * unit j i) + -1 * unit now.val r.val * total fun i => strength j i * (shown r.val i - shown (t + 1) j) := by
      rw [← total_times, ← total_add]; exact total_congr fun i => by unfold eventStrength; constructive_ring
    rw [split, h, show unit (r.val + 1) (t + 1) = unit t r.val from by unfold unit; simp only [Nat.add_right_cancel_iff, eq_comm]]; constructive_ring
  show (total fun e : Fin (moments + 2) × I => eventStrength strength (now, j) e * (shown e.1.val e.2 - shown (t + 1) j)) = _
  rw [total_pair, total_congr row, total_add, total_add, at_moment, at_moment, at_moment]
  show shown (t + 2) j - shown (t + 1) j + (shown t j - shown (t + 1) j + -1 * pullOn strength (shown (t + 1)) j) = _
  constructive_ring

omit [Entries I] in
/-- Seen from either event the same, where the clocks pull each other equally. -/
theorem eventStrength_comm [DecidableEq I] {moments : Nat} {strength : I → I → Int} {e f : Fin moments × I} (equal_both_sides : strength e.2 f.2 = strength f.2 e.2) : eventStrength strength e f = eventStrength strength f e := by
  unfold eventStrength; rw [equal_both_sides, unit_comm f.2, unit_comm f.1.val e.1.val]; constructive_ring

/-- Events that are neither at the first moment nor at the last. -/
def IsInner {moments : Nat} (e : Fin (moments + 2) × I) : Prop := 0 < e.1.val ∧ e.1.val < moments + 1

/-- **The tick is a balance of pushes.** Plain words: at every event a clock is pushed by its own reading before, by its own reading after, and by the clocks it is linked to. Every clock keeps its
tick at every inner moment exactly when these pushes leave nothing over but its rest. So the rest is a push that nobody returns, and without a rest the pushes balance.
The weight is how many times a clock's pushes are counted: one if each leg is counted one way, two if both ways, and a clock may have a mass of its own.
Formally: next = 2·now − before + rest + pull at every inner event ↔ push(e) = weight·rest there, for legs with leg(e, f) + leg(f, e) = weight(e)·`eventStrength` e f. -/
theorem tick_kept_if_and_only_if_pushes_leave_only_rest [DecidableEq I] {moments : Nat} {strength : I → I → Int} {weight : I → Int} (nonzero : ∀ j, weight j ≠ 0)
    {leg : Fin (moments + 2) × I → Fin (moments + 2) × I → Int} (fits : ∀ e f, bothWays leg e f = weight e.2 * eventStrength strength e f) (rest : I → Int) (shown : Nat → I → Int) :
    (∀ t < moments, ClocksTick strength rest (shown t) (shown (t + 1)) (shown (t + 2))) ↔ ∀ e, IsInner e → pullOn (bothWays leg) (fun e => shown e.1.val e.2) e = weight e.2 * rest e.2 := by
  have pulled (e : Fin (moments + 2) × I) : pullOn (bothWays leg) (fun e => shown e.1.val e.2) e = weight e.2 * pullOn (eventStrength strength) (fun e => shown e.1.val e.2) e := by
    unfold pullOn; rw [← total_times]; exact total_congr fun f => by rw [fits, Int.mul_assoc]
  constructor
  · intro tick e inner
    obtain ⟨⟨r, small⟩, j⟩ := e
    cases r with
    | zero => exact absurd inner.1 (Nat.lt_irrefl 0)
    | succ t =>
      have early : t < moments := Nat.lt_of_succ_lt_succ inner.2
      rw [pulled, pullOn_eventStrength strength shown t early j, tick t early j]
      exact congrArg _ (by constructive_ring)
  · intro balanced t early j
    have h := balanced (⟨t + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt early)⟩, j) ⟨Nat.succ_pos t, Nat.succ_lt_succ early⟩
    rw [pulled, pullOn_eventStrength strength shown t early j] at h
    have h := Int.eq_of_mul_eq_mul_left (nonzero j) h
    constructive_linarith

/-- **For squares: the tick is kept exactly where a change and its opposite cost the same.** Plain words: take clocks without a rest, that pull each other equally. Count each step in time
by its square, and each stretch between two clocks by minus its strength times its square. The clocks keep their ticks exactly when any change of the inner moments, of any size and
at any number of clocks at once, costs as much as the opposite change. -/
theorem tick_kept_if_and_only_if_opposite_changes_cost_the_same [DecidableEq I] {moments : Nat} {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (shown : Nat → I → Int) :
    (∀ t < moments, ClocksTick strength (fun _ => 0) (shown t) (shown (t + 1)) (shown (t + 2))) ↔
      ∀ change : Fin (moments + 2) × I → Int, (∀ e, change e ≠ 0 → IsInner e) →
        legAction (eventStrength strength) (fun e => shown e.1.val e.2 + change e) = legAction (eventStrength strength) fun e => shown e.1.val e.2 - change e := by
  have returned (e f : Fin (moments + 2) × I) : eventStrength strength e f = eventStrength strength f e := eventStrength_comm (equal_both_sides e.2 f.2)
  refine Iff.trans ?_ (pushes_balance_if_and_only_if_opposite_changes_cost_the_same returned (fun e => shown e.1.val e.2) IsInner)
  exact (tick_kept_if_and_only_if_pushes_leave_only_rest (weight := fun _ => 2) (fun _ => by decide) (fun e f => by show _ + _ = _; rw [returned f e]; constructive_ring) _ shown).trans
    ⟨fun h e inner => (h e inner).trans (Int.mul_zero _), fun h e inner => (h e inner).trans (Int.mul_zero _).symm⟩

/-- Each leg counted once: a clock's step from one moment to the next, and each link the way it is listed. -/
def forwardLeg [DecidableEq I] {moments : Nat} (link : I → I → Int) (e f : Fin moments × I) : Int := unit (e.1.val + 1) f.1.val * unit e.2 f.2 - unit e.1.val f.1.val * link e.2 f.2

/-- **The action counted in halves does it too.** Plain words: list each link once, in either direction, and count each step and each stretch by the triangle of its gap, half of what the squares count.
The clocks, pulled by each link at both its ends, keep their ticks exactly when any change of the inner moments costs what it costs by itself. The direction shows only in what
the change costs by itself, so it does no harm. -/
theorem tick_kept_if_and_only_if_change_costs_only_its_own_action [DecidableEq I] {moments : Nat} (link : I → I → Int) (shown : Nat → I → Int) :
    (∀ t < moments, ClocksTick (bothWays link) (fun _ => 0) (shown t) (shown (t + 1)) (shown (t + 2))) ↔
      ∀ change : Fin (moments + 2) × I → Int, (∀ e, change e ≠ 0 → IsInner e) →
        legAction (forwardLeg link) (fun e => shown e.1.val e.2 + change e) = legAction (forwardLeg link) (fun e : Fin (moments + 2) × I => shown e.1.val e.2) + legAction (forwardLeg link) change := by
  refine (tick_kept_if_and_only_if_pushes_leave_only_rest (leg := forwardLeg link) (weight := fun _ => 1) (fun _ => by decide) (fun e f => by
    show forwardLeg link e f + forwardLeg link f e = 1 * ((_ + _) * _ - _ * (link e.2 f.2 + link f.2 e.2)); unfold forwardLeg; rw [unit_comm f.2, unit_comm f.1.val e.1.val]; constructive_ring) _ shown).trans
    ((pushes_balance_if_and_only_if_change_costs_only_its_own_action (forwardLeg link) (fun e => shown e.1.val e.2) (fun _ => 1 * 0) IsInner).trans ?_)
  have nothing (change : Fin (moments + 2) × I → Int) : (total fun e => change e * (1 * 0)) = 0 := (total_congr fun e => Int.mul_zero _).trans total_zero
  simp only [nothing, Int.sub_zero]

/-! ## 4. An action only for pushes that are returned -/

/-- **One action answers both ends alike.** Plain words: let one number go with every history, and let moving e or f by a step change it by the push there, up to an amount that is always the same.
Move e and look at f, or move f and look at e: it is the same corner of the same square. So what the one feels of the other is the same both ways. -/
theorem one_action_same_at_both_ends [DecidableEq E] {strength : E → E → Int} {mass own : E → Int} {action : (E → Int) → Int} {e f : E}
    (push_here : ∀ shown, action (fun g => shown g + unit e g) = action shown + own e - mass e * pullOn strength shown e)
    (push_there : ∀ shown, action (fun g => shown g + unit f g) = action shown + own f - mass f * pullOn strength shown f) : mass e * strength e f = mass f * strength f e := by
  by_cases same : e = f
  · rw [same]
  · have pulled (e f : E) (apart : e ≠ f) : pullOn strength (unit f) e = strength e f := by
      refine (total_congr fun g => ?_).trans (total_unit (strength e) f)
      rw [show unit f e = 0 from ite_eq_right apart, Int.sub_zero]
    have still (e : E) : pullOn strength (fun _ => 0) e = 0 := (total_congr fun g => by rw [Int.sub_self, Int.mul_zero]).trans total_zero
    have first {e : E} (push : ∀ shown, action (fun g => shown g + unit e g) = action shown + own e - mass e * pullOn strength shown e) : action (unit e) = action (fun _ => 0) + own e := by
      have h := push fun _ => 0
      rw [still, Int.mul_zero, Int.sub_zero] at h; rw [← h]; exact congrArg action (funext fun g => (Int.zero_add _).symm)
    have one := push_here (unit f); have other := push_there (unit e)
    rw [pulled e f same, first push_there] at one; rw [pulled f e (Ne.symm same), first push_here] at other
    rw [show (fun g => unit f g + unit e g) = fun g => unit e g + unit f g from funext fun g => Int.add_comm _ _, other] at one
    constructive_linarith

/-- **There is one action exactly when every push is returned.** Plain words: say how strongly each clock is pulled by each other one, and give each a mass, so that its push is its mass times what the tick
misses. Is there one number for every history whose change, when a clock moves by a step at an inner moment, is that push? Exactly when mass times pull is equal at both ends of every link.
With a pull that isn't returned the clocks still tick, but no action stands behind them. Shape: a hill has one height at each place only if going round a little square brings one back level.
Formally, with `own` for what a step costs by itself: (∃ A own, A(x + step at e) = A(x) + own(e) − 2·mass·push(e) at every inner e) ↔ mass i · strength i j = mass j · strength j i. -/
theorem clocks_have_one_action_if_and_only_if_pushes_returned [DecidableEq I] {moments : Nat} (some_inner : 0 < moments) (strength : I → I → Int) (mass : I → Int) :
    (∃ (action : (Fin (moments + 2) × I → Int) → Int) (own : Fin (moments + 2) × I → Int),
      ∀ shown e, IsInner e → action (fun f => shown f + unit e f) = action shown + own e - 2 * mass e.2 * pullOn (eventStrength strength) shown e) ↔
      ∀ i j, mass i * strength i j = mass j * strength j i := by
  constructor
  · rintro ⟨action, own, pushes⟩ i j
    let now : Fin (moments + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    have inner (i : I) : IsInner (now, i) := ⟨Nat.one_pos, Nat.succ_lt_succ some_inner⟩
    have h := one_action_same_at_both_ends (mass := fun e => 2 * mass e.2) (fun shown => pushes shown (now, i) (inner i)) fun shown => pushes shown (now, j) (inner j)
    have at_once (i j : I) : eventStrength strength (now, i) (now, j) = -strength i j := by
      show (unit 2 1 + unit 2 1) * unit i j - unit 1 1 * strength i j = _
      rw [show (unit 2 1 : Int) = 0 from rfl, show (unit 1 1 : Int) = 1 from rfl]; constructive_ring
    rw [at_once, at_once] at h
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) (by constructive_linarith)
  · intro returned
    let leg (e f : Fin (moments + 2) × I) : Int := mass e.2 * eventStrength strength e f
    refine ⟨legAction leg, fun e => legAction leg (unit e), fun shown e _ => ?_⟩
    rw [action_after_change_equal_own_actions_less_change_times_push, total_unit_mul]
    refine congrArg _ ?_
    unfold pullOn bothWays; rw [← total_times]
    refine total_congr fun f => ?_
    have back : leg f e = leg e f := by
      show mass f.2 * eventStrength strength f e = mass e.2 * eventStrength strength e f
      by_cases same : e.2 = f.2
      · rw [same, eventStrength_comm (by rw [same])]
      · unfold eventStrength
        rw [show unit e.2 f.2 = 0 from ite_eq_right fun h => same h.symm, show unit f.2 e.2 = 0 from ite_eq_right same, unit_comm f.1.val]
        rw [show mass f.2 * ((unit (f.1.val + 1) e.1.val + unit (e.1.val + 1) f.1.val) * 0 - unit e.1.val f.1.val * strength f.2 e.2) = -(unit e.1.val f.1.val * (mass f.2 * strength f.2 e.2)) by constructive_ring, ← returned e.2 f.2]
        constructive_ring
    rw [back]; show (mass e.2 * _ + mass e.2 * _) * _ = _; constructive_ring

/-! ## 5. Arrows: the same push, on the whole sum -/

open CircleOp.E in
/-- **On the whole sum, the push left over is no turn.** Plain words: one event may be at any of a round of places, and an arrow goes with each, turned by the action there. Counting from the next place on
changes nothing, since every place is counted. So take each arrow, and turn it on by the push that is left over there: the sum is the same as before. No balance is put in, and it holds
for any action. Shape: a closed walk of arrows, each step the difference of two neighbours. Formally: Σ_b turn(A(b))·(turn(A(b + 1) − A(b)) − 1) = 0, if the round closes. -/
theorem any_arrows_times_turn_by_push_less_one_add_to_nought {K : Type} [Lean.Grind.CommRing K] {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) (action : Nat → Int) {places : Nat} (home : turn (action places) = turn (action 0)) :
    rsum (fun b => turn (action b) * (turn (action (b + 1) - action b) - 1)) places = 0 := by
  rw [show (fun b => turn (action b) * (turn (action (b + 1) - action b) - 1)) = fun b => turn (action (b + 1)) - turn (action b) from funext fun b => by
    have h : turn (action (b + 1)) = turn (action b) * turn (action (b + 1) - action b) := by rw [← together]; exact congrArg turn (by constructive_ring)
    rw [h]; constructive_ring]
  rw [rsum_telescope fun b => turn (action b), home]; constructive_ring

open CircleOp.E in
/-- **A steady push.** Plain words: on a surface that is the same all along, the push along it leaves the same bit over at each place of a round. Turn the sum of all the arrows on by that bit:
it is the same sum as before. Shape: equal arrows, each turned on by the same angle, close a ring. Formally: (turn(p) − 1)·Σ_b turn(p·b) = 0, in any number system. -/
theorem arrows_along_even_surface_times_turn_by_push_less_one_add_to_nought {K : Type} [Lean.Grind.CommRing K] {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) (push : Int) {places : Nat}
    (home : turn (push * places) = turn 0) : (turn push - 1) * rsum (fun b => turn (push * b)) places = 0 := by
  have h := any_arrows_times_turn_by_push_less_one_add_to_nought together (fun b => push * b) (places := places) (home.trans (congrArg turn (Int.mul_zero _).symm))
  rw [show (fun b : Nat => turn (push * b) * (turn (push * ((b + 1 : Nat) : Int) - push * b) - 1)) = fun b : Nat => turn (push * b) * (turn push - 1) from
    funext fun b => by rw [show push * ((b + 1 : Nat) : Int) - push * b = push by rw [Int.natCast_succ]; constructive_ring], rsum_mul_right] at h
  rw [← h]; constructive_ring

open CircleOp.E in
/-- **A surface that is the same all along lets arrows through only where the pushes along it match.** Plain words: light may cross at any place of a round, and the push along the surface leaves the same bit over
at each. Then either that bit is a whole turn, nought included, or all the arrows together come to nothing. It needs arrows in numbers where a product is nought only if one of its parts is,
as the usual arrows are. In pairs of numbers it can fail. With no push left over this is read as the angle of refracted light, and with whole turns for each place as the angles of a grating.
Formally: turn(p) = 1 or Σ_b turn(p·b) = 0. -/
theorem arrows_along_even_surface_cancel_unless_push_is_whole_turn {K : Type} [Lean.Grind.CommRing K] (product_nought : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b)
    (push : Int) {places : Nat} (home : turn (push * places) = turn 0) : turn push = 1 ∨ rsum (fun b => turn (push * b)) places = 0 :=
  (product_nought _ _ (arrows_along_even_surface_times_turn_by_push_less_one_add_to_nought together push home)).imp_left fun h => by
    rw [show turn push = (turn push - 1) + 1 by constructive_ring, h]; constructive_ring

/-- If a turns an arrow all the way round, so does any whole number of a. -/
theorem turn_home_after_any_number_of_turns {K : Type} [Lean.Grind.CommRing K] {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {a : Int} (home : turn a = 1) (c : Int) : turn (a * c) = 1 := by
  have still : turn 0 = 1 := by have h := together 0 a; rw [home, Int.zero_add, home] at h; rw [h]; constructive_ring
  have forward (n : Nat) : turn (a * n) = 1 := by
    induction n with
    | zero => rw [Int.natCast_zero, Int.mul_zero, still]
    | succ n ih => rw [Int.natCast_succ, Int.mul_add, Int.mul_one, together, ih, home]; constructive_ring
  have whole : ∀ c : Int, turn (a * c) = 1 := fun c => by
    cases c with
    | ofNat n => exact forward n
    | negSucc n =>
      have h := together (a * Int.negSucc n) (a * (n + 1 : Nat))
      rw [← Int.mul_add, forward, show Int.negSucc n + ((n + 1 : Nat) : Int) = 0 from Int.add_left_neg ((n + 1 : Nat) : Int), Int.mul_zero, still] at h
      rw [h]; constructive_ring
  exact whole c

/-- n times as long a gap. -/
theorem triangle_mul (n d : Int) : triangle (n * d) = triangle n * (d * d) + n * -triangle (-d) := by
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ?_
  rw [two_mul_triangle, show 2 * (triangle n * (d * d) + n * -triangle (-d)) = 2 * triangle n * (d * d) + n * -(2 * triangle (-d)) by constructive_ring, two_mul_triangle, two_mul_triangle]; constructive_ring

/-- A change by n at a time: its action is so many triangles of n, and so many n. -/
theorem legAction_mul (leg : E → E → Int) (n : Int) (change : E → Int) : legAction leg (fun e => n * change e) =
    triangle n * (total fun e => total fun f => leg e f * ((change f - change e) * (change f - change e))) + n * total fun e => total fun f => leg e f * -triangle (-(change f - change e)) := by
  unfold legAction; rw [← total_times, ← total_times, ← total_add]
  refine total_congr fun e => ?_
  rw [← total_times, ← total_times, ← total_add]
  exact total_congr fun f => by rw [← Int.mul_sub, triangle_mul]; constructive_ring

open CircleOp.E in
/-- **The arrows of one event see the same balance as the clocks.** Plain words: take a history on any net of legs, and let one event show anything on a round of places. Each history gets an arrow, turned by the
very action whose balance is the clocks' tick. Then the turn by the push left over at that event, less one, comes to nought on the whole sum. So where clocks have the balance itself,
arrows have it on the whole. (`at_place b` is the history with the event b places on, and the step itself costs the same everywhere.) Formally, with p(b) the push left over at place b:
Σ_b turn(A(x + b))·(turn(A(one step) − p(b)) − 1) = 0, for a turn that takes sums to products and comes home after all the places, and after a triangle of them. -/
theorem arrows_times_turn_by_push_less_one_add_to_nought {K : Type} [Lean.Grind.CommRing K] [DecidableEq E] {turn : Int → K} (together : ∀ a b, turn (a + b) = turn a * turn b) {places : Nat} (once_round : turn places = 1)
    (triangle_round : turn (triangle places) = 1) (leg : E → E → Int) (shown : E → Int) (e : E) :
    let at_place (b : Nat) (f : E) : Int := shown f + b * unit e f
    rsum (fun b => turn (legAction leg (at_place b)) * (turn (legAction leg (unit e) - pullOn (bothWays leg) (at_place b) e) - 1)) places = 0 := by
  intro at_place
  have step (b : Nat) : legAction leg (at_place (b + 1)) - legAction leg (at_place b) = legAction leg (unit e) - pullOn (bothWays leg) (at_place b) e := by
    have h := action_after_change_equal_own_actions_less_change_times_push leg (at_place b) (unit e)
    rw [total_unit_mul, show (fun f => at_place b f + unit e f) = at_place (b + 1) from funext fun f => by show shown f + b * unit e f + unit e f = shown f + ((b + 1 : Nat) : Int) * unit e f; rw [Int.natCast_succ]; constructive_ring] at h
    rw [h]; constructive_ring
  have home : turn (legAction leg (at_place places)) = turn (legAction leg (at_place 0)) := by
    have h : legAction leg (at_place places) = _ := action_after_change_equal_own_actions_less_change_times_push leg shown fun f => places * unit e f
    rw [legAction_mul, show (total fun f => places * unit e f * pullOn (bothWays leg) shown f) = places * pullOn (bothWays leg) shown e from
      (total_congr fun f => Int.mul_assoc _ _ _).trans ((total_times _ _).trans (congrArg _ (total_unit_mul e _)))] at h
    rw [show at_place 0 = shown from funext fun f => by show shown f + ((0 : Nat) : Int) * unit e f = _; rw [Int.natCast_zero, Int.zero_mul, Int.add_zero], h, Int.sub_eq_add_neg, ← Int.mul_neg,
      together, together, together, turn_home_after_any_number_of_turns together triangle_round, turn_home_after_any_number_of_turns together once_round, turn_home_after_any_number_of_turns together once_round]
    constructive_ring
  rw [show (fun b => turn (legAction leg (at_place b)) * (turn (legAction leg (unit e) - pullOn (bothWays leg) (at_place b) e) - 1)) =
    fun b => turn (legAction leg (at_place b)) * (turn (legAction leg (at_place (b + 1)) - legAction leg (at_place b)) - 1) from funext fun b => by rw [step]]
  exact any_arrows_times_turn_by_push_less_one_add_to_nought together (fun b => legAction leg (at_place b)) home

end BalanceOfPushes
