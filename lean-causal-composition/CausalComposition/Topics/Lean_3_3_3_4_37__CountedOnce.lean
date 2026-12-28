/-
  3.3.3.4.37 Each event counted once, and the tick on every page
  ==============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_37__counted-once/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Fix one far reading. What each reading here holds together with it is a *page*.
  1. The piece. `step_of_each_event_holds_on_every_page`: let a step hold, up to something left over, for how each single event reaches a reading. Then it holds for the
     total over the events, whatever each event brings to the page.
  2. Clocks. `action_behind_next_reading_on_every_page`: let a reading be the total of the actions behind it, each event once. In any log, on every page: next = left + right
     − before + the new event's own action − the actions of the events that stand behind both neighbours and not behind the reading before.
     `action_behind_next_reading_on_a_line`: on a line nothing is left over. `clock_on_a_line_ticks_on_every_page`: that is a clock's tick, with a straight pull of strength one.
  3. Arrows. `step_of_pair_arrow_on_every_page`: a pair's arrow is a total over the events where it was born, so a step of one side holds on every page of the other.
     `jointAction_equal_own_actions_minus_pairTable`: what two clocks share is a table of the same form.

  Assumed in 2, and not derived: that a reading is the total of the actions behind it, each event counted once. Nothing here uses a pull, a hidden order, ensemble
  additivity or core result 2.11.
-/
import CausalComposition.Topics.Lean_3_3_3_4_36__OneSharedAction
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace CountedOnce

open HiddenOrderGivesThePull OwnZeroTick LogOfEvents CircleOp Moves

variable {E ι κ : Type}

/-! ## 1. A step that holds for each event holds on every page -/

/-- **A step that holds for each single event holds on every page.** Plain words: take one event and ask how it reaches the readings. Say that how it reaches the next reading
is so much of how it reaches each of some earlier readings, and something left over. Let every event bring its own amount to a page, any amount at all. Then the page's
total at the next reading is the same mix of its totals at the earlier ones, and the total of what was left over. Shape: a table with a row for each event; what holds in
each row holds for the column sums, however the rows are weighted. Formally: if reach(e, next) = Σₛ cₛ·reach(e, s) + rest(e) for every e, then
Σₑ page(e)·reach(e, next) = Σₛ cₛ·Σₑ page(e)·reach(e, s) + Σₑ page(e)·rest(e). -/
theorem step_of_each_event_holds_on_every_page {K : Type} [Lean.Grind.CommRing K] {reach : E → ι → K} {next : ι} {step : List (K × ι)} {rest : E → K}
    (single : ∀ e, reach e next = sumL (step.map fun s => s.1 * reach e s.2) + rest e) (page : E → K) (events : List E) :
    sumL (events.map fun e => page e * reach e next) = sumL (step.map fun s => s.1 * sumL (events.map fun e => page e * reach e s.2)) + sumL (events.map fun e => page e * rest e) := by
  have row (e : E) : page e * reach e next = sumL (step.map fun s => s.1 * (page e * reach e s.2)) + page e * rest e := by
    rw [single, Lean.Grind.Semiring.left_distrib, ← sumL_map_mul]
    congr 2; exact List.map_congr_left fun s _ => by constructive_ring
  simp only [row, sumL_map_add, ← sumL_map_mul]
  rw [sumL_swap]

/-! ## 2. Clocks: each event counted once -/

/-- What a page of the far reading j counts: the events that aren't already behind j. -/
theorem jointAction_equal_own_action_there_add_rest {K : Type} [Lean.Grind.CommRing K] (action : E → K) (here : E → ι → Bool) (there : E → κ → Bool) (i : ι) (j : κ) (events : List E) :
    jointAction events action here there i j = actionOf events action (there · j) + sumL (events.map fun e => action e * countIf (!there e j) * countIf (here e i)) := by
  rw [jointAction, actionOf, sum_eq_sumL, sum_eq_sumL, ← sumL_map_add]
  refine congrArg sumL (List.map_congr_left fun e _ => ?_)
  cases here e i <;> cases there e j <;> (simp only [countIf, circK, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)

/-- **What stands behind the next reading, on every page, in any log.** Plain words: a new event has two parents, so behind it stands what is behind either, and itself. Count each
event once. Left and right together count twice what is behind both, so take off what is behind the reading before, which is behind both. What may be left over are the
events behind both that the reading before didn't have, and they come off as well. All this holds as it stands on the page of any far reading, where the events that the far
one already has are left out. Shape: two triangles that overlap, less the overlap. Formally: with T(i, j) the action behind either of i and j,
T(next, j) = T(left, j) + T(right, j) − T(before, j) + (new, if not behind j) − (behind left and right, not before, not j). -/
theorem action_behind_next_reading_on_every_page {K : Type} [Lean.Grind.CommRing K] [DecidableEq E] {here : E → ι → Bool} {new : E} {before left right next : ι} (grown : ∀ e, here e next = (decide (e = new) || (here e left || here e right)))
    (fresh_left : here new left = false) (fresh_right : here new right = false) (past_of_before_in_left : ∀ e, here e before = true → here e left = true) (past_of_before_in_right : ∀ e, here e before = true → here e right = true)
    (events : List E) (action : E → K) (there : E → κ → Bool) (j : κ) :
    jointAction events action here there next j = jointAction events action here there left j + jointAction events action here there right j - jointAction events action here there before j
      + actionOf events action (fun e => decide (e = new) && !there e j) - actionOf events action (fun e => here e left && here e right && !here e before && !there e j) := by
  have single (e : E) : countIf (here e next) = sumL ([(1, left), (1, right), (-1, before)].map fun s : K × ι => s.1 * countIf (here e s.2))
      + (countIf (decide (e = new)) - countIf (here e left && here e right && !here e before)) := by
    show _ = 1 * _ + (1 * _ + (-1 * _ + 0)) + _
    rw [grown]
    by_cases is_new : e = new
    · have old : here e before = false := by
        cases was : here e before with
        | false => rfl
        | true => have h := past_of_before_in_left e was; rw [is_new, fresh_left] at h; exact h.symm
      rw [old, is_new, fresh_left, fresh_right, decide_eq_true rfl]
      simp only [countIf, Bool.or_true, Bool.true_or, Bool.or_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring
    · rw [decide_eq_false is_new]
      have from_left := past_of_before_in_left e; have from_right := past_of_before_in_right e
      cases was : here e before with
      | true =>
        rw [from_left was, from_right was]
        simp only [countIf, Bool.or_true, Bool.true_or, Bool.or_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring
      | false =>
        cases here e left <;> cases here e right <;>
          (simp only [countIf, Bool.or_true, Bool.true_or, Bool.or_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)
  have page := step_of_each_event_holds_on_every_page (reach := fun e i => countIf (here e i)) single (fun e => action e * countIf (!there e j)) events
  have rest : sumL (events.map fun e => action e * countIf (!there e j) * (countIf (decide (e = new)) - countIf (here e left && here e right && !here e before)))
      = actionOf events action (fun e => decide (e = new) && !there e j) + -1 * actionOf events action (fun e => here e left && here e right && !here e before && !there e j) := by
    rw [actionOf, actionOf, sum_eq_sumL, sum_eq_sumL, ← sumL_map_mul, ← sumL_map_add]
    refine congrArg sumL (List.map_congr_left fun e _ => ?_)
    cases decide (e = new) <;> cases (here e left && here e right && !here e before) <;> cases there e j <;>
      (simp only [countIf, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)
  simp only [jointAction_equal_own_action_there_add_rest]
  rw [page, rest]
  show _ + (1 * _ + (1 * _ + (-1 * _ + 0)) + _) = _
  constructive_ring

/-- What stands behind an event on a line, read by the two directions of light: nothing that is later either way. An event also counts as behind itself. -/
def behindOnLine (e reading : Int × Int) : Bool := decide (e.1 ≤ reading.1) && decide (e.2 ≤ reading.2)

/-- **On a line nothing is left over.** Plain words: read each place and time on a line by its two light directions. A new event at (u + 1, v + 1) has its neighbours at (u, v + 1)
and (u + 1, v), and the reading before at (u, v). What is behind both neighbours is exactly what is behind the reading before. So on every page the next reading is left plus
right, less before, and the new event's own action. Shape: the overlap of two triangles side by side is the triangle just below. Formally: the leftover of
`action_behind_next_reading_on_every_page` is nought for `behindOnLine`. -/
theorem action_behind_next_reading_on_a_line {K : Type} [Lean.Grind.CommRing K] (u v : Int) (events : List (Int × Int)) (action : Int × Int → K) (there : Int × Int → κ → Bool) (j : κ) :
    let T := fun reading => jointAction events action behindOnLine there reading j
    T (u + 1, v + 1) = T (u, v + 1) + T (u + 1, v) - T (u, v) + actionOf events action (fun e => decide (e = (u + 1, v + 1)) && !there e j) := by
  intro T
  have up (a b : Int) : a ≤ b + 1 ↔ a = b + 1 ∨ a ≤ b := by
    refine ⟨fun h => ?_, fun h => h.elim Int.le_of_eq fun h => Int.le_trans h (Int.le_of_lt (Int.lt_add_one_of_le (Int.le_refl b)))⟩
    by_cases top : a = b + 1
    · exact .inl top
    · exact .inr (Int.le_of_lt_add_one (Int.lt_iff_le_and_ne.mpr ⟨h, top⟩))
  have not_up (a : Int) : ¬ a + 1 ≤ a := Int.not_le.mpr (Int.lt_add_one_of_le (Int.le_refl a))
  have any := action_behind_next_reading_on_every_page (here := behindOnLine) (new := (u + 1, v + 1)) (before := (u, v)) (left := (u, v + 1)) (right := (u + 1, v)) (next := (u + 1, v + 1))
    (fun e => by
      obtain ⟨a, b⟩ := e
      rw [Bool.eq_iff_iff]
      simp only [behindOnLine, up, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | ha, rfl | hb⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr ⟨.inl rfl, hb⟩)
        · exact .inr (.inl ⟨ha, .inl rfl⟩)
        · exact .inr (.inl ⟨ha, .inr hb⟩)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨.inl ha, .inl hb⟩
        · exact ⟨.inr ha, hb⟩
        · exact ⟨ha, .inr hb⟩)
    (by simp only [behindOnLine, not_up, decide_false, Bool.false_and]) (by simp only [behindOnLine, not_up, decide_false, Bool.and_false])
    (fun e h => by simp only [behindOnLine, up, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨h.1, .inr h.2⟩)
    (fun e h => by simp only [behindOnLine, up, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨.inr h.1, h.2⟩) events action there j
  have none : (fun e : Int × Int => behindOnLine e (u, v + 1) && behindOnLine e (u + 1, v) && !behindOnLine e (u, v) && !there e j) = fun _ => false := funext fun e => by
    have both : (behindOnLine e (u, v + 1) && behindOnLine e (u + 1, v)) = true → behindOnLine e (u, v) = true := by
      simp only [behindOnLine, Bool.and_eq_true, decide_eq_true_eq]; exact fun h => ⟨h.1.1, h.2.2⟩
    cases left : (behindOnLine e (u, v + 1) && behindOnLine e (u + 1, v)) with
    | false => rfl
    | true => rw [both left]; rfl
  have nought : actionOf events action (fun _ => false) = 0 := by
    rw [actionOf, sum_eq_sumL]
    exact (congrArg sumL (List.map_congr_left fun e _ => Lean.Grind.Semiring.mul_zero (action e))).trans (sumL_map_zero events)
  rw [none, nought] at any
  exact any.trans (by constructive_ring)

/-- A straight pull of strength one to each side, and a rest. -/
def unitPull (rest : Int) (now left right : Int) : Int := (left - now) + (right - now) + rest

/-- **A clock on a line ticks on every page.** Plain words: let a clock's reading be the total of the actions behind it, each event once. Take any far reading that doesn't have
the new event behind it. On its page the clock goes on as it went and is pulled straight, by one for each step of gap to either side, with the new event's own action on top. That is a
clock's tick, and it is the same on every such page. It wasn't put in: it is how things that overlap are counted. (The reading now drops out at strength one, so any number
may stand there.) Formally: with T the action behind either reading, T(next, j) = `tick` of `unitPull a` on T(·, j), a the new event's action. -/
theorem clock_on_a_line_ticks_on_every_page (u v now : Int) (events : List (Int × Int)) (action : Int × Int → Int) (there : Int × Int → κ → Bool) {j : κ} (apart : there (u + 1, v + 1) j = false) :
    let T := fun reading => jointAction events action behindOnLine there reading j
    T (u + 1, v + 1) = tick intSteps (unitPull (actionOf events action (fun e => decide (e = (u + 1, v + 1))))) fun near => match near with
      | .before => T (u, v) | .now => now | .left => T (u, v + 1) | .right => T (u + 1, v) := by
  intro T
  have own : actionOf events action (fun e => decide (e = (u + 1, v + 1)) && !there e j) = actionOf events action (fun e => decide (e = (u + 1, v + 1))) := by
    refine congrArg (actionOf events action) (funext fun e => ?_)
    by_cases is_new : e = (u + 1, v + 1)
    · rw [is_new, apart]; exact Bool.and_true _
    · rw [decide_eq_false is_new]; rfl
  refine (action_behind_next_reading_on_a_line u v events action there j).trans ?_
  rw [own]
  show _ = now + (now + -T (u, v)) + ((T (u, v + 1) - now) + (T (u + 1, v) - now) + _)
  constructive_ring

/-! ## 3. Arrows: the same piece -/

/-- **A pair's table.** Each event brings its own amount, and reaches the reading here and the reading there in its own way. For arrows: the arrow with which a pair is born, turned by
the ways that lead here and the ways that lead there. -/
def pairTable {K : Type} [Lean.Grind.CommRing K] (events : List E) (born : E → K) (here : E → ι → K) (there : E → κ → K) (i : ι) (j : κ) : K :=
  sumL (events.map fun e => born e * there e j * here e i)

/-- **One side's step on a pair of arrows holds on every page of the other.** Plain words: pairs are born at events, and each half goes its own way. Every way to the next place
comes through one of the places before. So a step here changes only the ways to here, and does it on each page of the far side alike. Nobody has to say that it does.
Shape: rows of a table that are all mixed by one recipe. Formally: if ways(e, next) = Σₛ cₛ·ways(e, s) for every e, then ψ(next, j) = Σₛ cₛ·ψ(s, j) for every j. -/
theorem step_of_pair_arrow_on_every_page {K : Type} [Lean.Grind.CommRing K] {ways : E → ι → K} {next : ι} {step : List (K × ι)} (through : ∀ e, ways e next = sumL (step.map fun s => s.1 * ways e s.2))
    (events : List E) (born : E → K) (there : E → κ → K) (j : κ) : pairTable events born ways there next j = sumL (step.map fun s => s.1 * pairTable events born ways there s.2 j) := by
  have page := step_of_each_event_holds_on_every_page (rest := fun _ => (0 : K)) (fun e => (through e).trans (by constructive_ring)) (fun e => born e * there e j) events
  refine page.trans ?_
  rw [show (fun e => born e * there e j * (0 : K)) = fun _ => (0 : K) from funext fun e => by constructive_ring, sumL_map_zero]
  exact Lean.Grind.Semiring.add_zero _

/-- **What two clocks share is such a table too.** Plain words: for a clock an event counts one if it is behind the reading, and nought if not. The action behind either of two
readings is each one's own, less a table of the same form as the arrows'. Formally: `jointAction` = own here + own there − `pairTable` of the actions with one and nought. -/
theorem jointAction_equal_own_actions_minus_pairTable {K : Type} [Lean.Grind.CommRing K] (events : List E) (action : E → K) (here : E → ι → Bool) (there : E → κ → Bool) (i : ι) (j : κ) :
    jointAction events action here there i j = actionOf events action (here · i) + actionOf events action (there · j) - pairTable events action (fun e i => countIf (here e i)) (fun e j => countIf (there e j)) i j := by
  rw [jointAction_equal_own_add_own_minus_action_behind_both, show actionOf events action (fun e => here e i && there e j) = sumL _ from sum_eq_sumL _]
  refine congrArg (_ - ·) (congrArg sumL (List.map_congr_left fun e _ => ?_))
  show action e * countIf (here e i && there e j) = action e * countIf (there e j) * countIf (here e i)
  cases here e i <;> cases there e j <;> (simp only [countIf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)

end CountedOnce
