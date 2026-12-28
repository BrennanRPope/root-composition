/-
  3.3.3.4.39 An update that keeps the squares pulls straight
  ==========================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_39__kept-squares/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Any finite number of clocks, whole numbers. An update writes a clock's next value from its own value before and from what all the clocks show now. It reads no other clock's value before.
  1. `kept_total_moves_by_what_next_misses_of_tick`: how the kept total moves in one update, for any update whatever.
  2. `update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps`: an update that keeps its own zero and motion keeps the squares exactly when it goes on as it went and is pulled by its rest and so much
     for each gap, equally from both ends of every link.
  3. `every_clock_hides_order_if_and_only_if_rest_and_gaps`: the hidden order of 3.3.3.4.21, for a clock with any number of neighbours. It allows a rest, and links that pull their ends unequally.
  4. `squares_kept_if_and_only_if_order_hidden_and_pushes_returned`: the squares are kept, with no rest, exactly when three things hold: every clock hides its order, every pull is made of
     pushes by the gap, each returned, and nothing is pulled when all clocks agree.

  Nothing here uses ensemble additivity or an average. Known: the quantity a leapfrog step keeps, and that it is what makes the step's force linear, is textbook-like; see the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_4_2_2__BalanceOfPushes
import CausalComposition.Topics.Lean_3_3_3_4_24__FarStepAndRest

namespace KeptSquares

open EvenHere SquaresHere AnyNumberOfSteps TotalOfClocks BalanceOfPushes HiddenOrderGivesThePull FarStepAndRest

variable {I : Type} [Entries I]

/-! ## 1. The total that is kept -/

/-- **The kept squares,** counted from both ends of every link, so twice. Plain words: how far each clock moved, squared; and for each link its strength times its stretch now times its stretch before; less each
clock's rest times what it shows now and before. Every clock counts the same. Formally: 2·Σⱼ (nowⱼ − beforeⱼ)² + Σⱼ Σᵢ strength j i · (nowᵢ − nowⱼ)·(beforeᵢ − beforeⱼ) − 2·Σⱼ restⱼ·(nowⱼ + beforeⱼ). -/
def keptSquares (strength : I → I → Int) (rest now before : I → Int) : Int :=
  2 * (total fun j => (now j - before j) * (now j - before j)) + (total fun j => total fun i => strength j i * ((now i - now j) * (before i - before j)))
    - 2 * total fun j => rest j * (now j + before j)

/-- With links that pull both ends equally, the push counted from both ends is twice the push. -/
theorem pullOn_bothWays {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (shown : I → Int) (j : I) : pullOn (bothWays strength) shown j = 2 * pullOn strength shown j := by
  unfold pullOn bothWays; rw [← total_times]; exact total_congr fun i => by rw [equal_both_sides i j]; constructive_ring

/-- **How the kept total moves in one update.** Plain words: whatever the clocks do next, the total changes by this: for each clock, how far next is from before, times what the tick misses there. No rule is assumed.
Formally: K(next, now) − K(now, before) = 2·Σⱼ (nextⱼ − beforeⱼ)·(nextⱼ + beforeⱼ − 2·nowⱼ − restⱼ − pullⱼ). -/
theorem kept_total_moves_by_what_next_misses_of_tick {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (rest before now next : I → Int) :
    keptSquares strength rest next now - keptSquares strength rest now before =
      2 * total fun j => (next j - before j) * (next j + before j - 2 * now j - rest j - pullOn strength now j) := by
  have after : (total fun j => total fun i => strength j i * ((next i - next j) * (now i - now j))) = -2 * total fun j => next j * pullOn strength now j := by
    rw [show (fun j => total fun i => strength j i * ((next i - next j) * (now i - now j))) = fun j => total fun i => strength j i * ((now i - now j) * (next i - next j)) from
      funext fun j => total_congr fun i => by constructive_ring, total_total_mul_sub, ← total_times, ← total_times]
    exact total_congr fun j => by rw [pullOn_bothWays equal_both_sides]; constructive_ring
  have earlier : (total fun j => total fun i => strength j i * ((now i - now j) * (before i - before j))) = -2 * total fun j => before j * pullOn strength now j := by
    rw [total_total_mul_sub, ← total_times, ← total_times]
    exact total_congr fun j => by rw [pullOn_bothWays equal_both_sides]; constructive_ring
  unfold keptSquares
  rw [after, earlier]
  have opened : (total fun j => (next j - before j) * (next j + before j - 2 * now j - rest j - pullOn strength now j)) =
      (total fun j => (next j - now j) * (next j - now j)) + (-1 * (total fun j => (now j - before j) * (now j - before j)) + (-1 * (total fun j => next j * pullOn strength now j) +
        ((total fun j => before j * pullOn strength now j) + (-1 * (total fun j => rest j * (next j + now j)) + total fun j => rest j * (now j + before j))))) := by
    rw [← total_times, ← total_times, ← total_times, ← total_add, ← total_add, ← total_add, ← total_add, ← total_add]
    exact total_congr fun j => by constructive_ring
  rw [opened]; constructive_ring

/-! ## 2. Updates that keep it -/

/-- **Own zero and own motion, on a net** (axioms 2b and 2c). Plain words: move every zero by c, and let everything drift by v a tick, and the update says the same thing. An update takes a clock's own value before
and what all the clocks show now. -/
def KeepsZeroAndMotionOnNet (update : Int → (I → Int) → I → Int) : Prop :=
  ∀ c v before now j, update (c - v + before) (fun i => c + now i) j = c + v + update before now j

/-- What an update does besides letting the clock go on as it went: next, for a clock that stood still. -/
def pullOf (update : Int → (I → Int) → I → Int) (now : I → Int) (j : I) : Int := update (now j) now j - now j

omit [Entries I] in
/-- With its own zero and motion, an update lets the clock go on as it went and adds a pull read from what the clocks show now. -/
theorem update_goes_on_and_adds_pull {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) (before : Int) (now : I → Int) (j : I) :
    update before now j = 2 * now j - before + pullOf update now j := by
  have h := keeps 0 (now j - before) (now j) now j
  rw [show 0 - (now j - before) + now j = before by constructive_ring, show (fun i => 0 + now i) = now from funext fun i => Int.zero_add _] at h
  rw [h]; unfold pullOf; constructive_ring

omit [Entries I] in
/-- The pull reads only gaps. -/
theorem pull_of_update_unchanged_by_common_shift {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) (c : Int) (now : I → Int) (j : I) : pullOf update (fun i => c + now i) j = pullOf update now j := by
  have h := keeps c 0 (now j) now j
  rw [show c - 0 + now j = c + now j by constructive_ring] at h
  show update (c + now j) (fun i => c + now i) j - (c + now j) = update (now j) now j - now j
  rw [h]; constructive_ring

/-- **The squares are kept:** after the update the total is what it was, from every start. -/
def KeepsSquares (strength : I → I → Int) (rest : I → Int) (update : Int → (I → Int) → I → Int) : Prop :=
  ∀ before now : I → Int, keptSquares strength rest (fun j => update (before j) now j) now = keptSquares strength rest now before

/-- **An update keeps the squares exactly when its pull is a rest and so much for each gap.** Plain words: take any number of clocks and any links, each pulling its two ends equally. Let an update keep each clock's
own zero and motion, and read no other clock's value before. Then it leaves the squares as they were, from every start, exactly when each clock goes on as it went and is pulled by its rest and by strength times gap
for every link. Shape: going on as it went sends every value before straight through one centre to the far side. The kept total has one such centre, and the pull has to put it there.
Formally: K(next, now) = K(now, before) for all before, now ↔ next = 2·now − before + rest + Σᵢ strength·(nowᵢ − now). -/
theorem update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps [DecidableEq I] {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (rest : I → Int)
    {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) :
    KeepsSquares strength rest update ↔ ∀ before now j, update before now j = 2 * now j - before + rest j + pullOn strength now j := by
  constructor
  · intro kept before now j
    -- the change of the total, for a start with these values before
    have change (earlier : I → Int) : (total fun k => (pullOf update now k + 2 * (now k - earlier k)) * (pullOf update now k - rest k - pullOn strength now k)) = 0 := by
      have h := kept_total_moves_by_what_next_misses_of_tick equal_both_sides rest earlier now fun k => update (earlier k) now k
      rw [kept earlier now, Int.sub_self] at h
      have h := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ((Int.mul_zero 2).trans h)
      rw [← h.symm]; exact total_congr fun k => by rw [update_goes_on_and_adds_pull keeps]; constructive_ring
    -- two starts that differ by one step of clock j
    have moved := change fun k => now k - unit j k
    have still := change now
    have split : (total fun k => (pullOf update now k + 2 * (now k - (now k - unit j k))) * (pullOf update now k - rest k - pullOn strength now k)) =
        (total fun k => (pullOf update now k + 2 * (now k - now k)) * (pullOf update now k - rest k - pullOn strength now k)) + 2 * total fun k => unit j k * (pullOf update now k - rest k - pullOn strength now k) := by
      rw [← total_times, ← total_add]; exact total_congr fun k => by constructive_ring
    rw [split, still, Int.zero_add, total_unit_mul] at moved
    have none := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) (moved.trans (Int.mul_zero 2).symm)
    rw [update_goes_on_and_adds_pull keeps]; constructive_linarith
  · intro straight before now
    have h := kept_total_moves_by_what_next_misses_of_tick equal_both_sides rest before now fun j => update (before j) now j
    rw [show (total fun j => (update (before j) now j - before j) * (update (before j) now j + before j - 2 * now j - rest j - pullOn strength now j)) = 0 from
      (total_congr fun j => by
        have at_rest : update (before j) now j + before j - 2 * now j - rest j - pullOn strength now j = 0 := by rw [straight]; constructive_ring
        rw [at_rest, Int.mul_zero]).trans total_zero, Int.mul_zero] at h
    exact Int.eq_of_sub_eq_zero h

/-! ## 3. The hidden order, for any number of neighbours -/

/-- An update of one clock as a rule on what it reads: its own value before (`none`), and what each clock shows now. -/
def readsOf (update : Int → (I → Int) → I → Int) (j : I) (reads : Option I → Int) : Int := update (reads none) (fun i => reads (some i)) j

omit [Entries I] in
/-- The far clock coasts, and carries the pull here over from u and z to 2z − u. -/
theorem pull_of_update_trades_with_coasting_when_order_hidden {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) {j : I} (hidden : HidesItsOrder (readsOf update j)) :
    TradesWithFarRow coastingWeights fun now => pullOf update now j := by
  intro T
  have level (c : Int) : pullOf update (fun _ => c) j = pullOf update (fun _ => 0) j := by
    have h := pull_of_update_unchanged_by_common_shift keeps c (fun _ => 0) j; rwa [show (fun _ : I => c + 0) = fun _ => c from funext fun _ => Int.add_zero c] at h
  have h := hidden fun near far => match near, far with
    | none, _ => 0
    | some i, none => T true i
    | some i, some _ => T false i
  simp only [readsOf, update_goes_on_and_adds_pull keeps, level] at h
  have back : pullOf update (fun i => 2 * T false i - T true i + pullOf update (fun _ => 0) j) j = pullOf update (fun i => 2 * T false i - T true i) j := by
    have h := pull_of_update_unchanged_by_common_shift keeps (pullOf update (fun _ => 0) j) (fun i => 2 * T false i - T true i) j
    rw [← h]; exact congrArg (fun now => pullOf update now j) (funext fun i => Int.add_comm _ _)
  rw [back] at h
  simp only [total_two, coastingWeights]
  rw [show (fun i => 2 * T false i + -1 * T true i) = fun i => 2 * T false i - T true i from funext fun i => by constructive_ring]
  constructive_linarith

/-- How much one step of the clock i adds to the pull on the clock j, from where all agree. -/
def stepAdds [DecidableEq I] (update : Int → (I → Int) → I → Int) (j i : I) : Int := pullOf update (unit i) j - pullOf update (fun _ => 0) j

/-- A clock whose order is hidden is pulled by a rest and by fixed strengths times the gaps. -/
theorem pull_of_update_is_rest_and_gaps_when_order_hidden [DecidableEq I] {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) {j : I} (hidden : HidesItsOrder (readsOf update j)) (now : I → Int) :
    pullOf update now j = pullOf update (fun _ => 0) j + pullOn (stepAdds update) now j := by
  have line := ((trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) (by decide) (by decide) _).1 (pull_of_update_trades_with_coasting_when_order_hidden keeps hidden)).2 fun i => -now j + now i
  rw [pull_of_update_unchanged_by_common_shift keeps] at line
  rw [line]; exact congrArg _ (total_congr fun i => by unfold stepAdds; constructive_ring)

/-- **Every clock hides its order exactly when its pull is a rest and so much for each gap.** Plain words: use a clock's update here and far away, on one shared table. Nobody can tell which end ticked first, for every
clock of the net, exactly when each clock is pulled by its rest and by strength times gap. A link may pull its two ends unequally. For two neighbours, and on every dial, this is
`HiddenOrderGivesThePull.tick_hides_order_if_and_only_if_pull_built_from_gaps`. -/
theorem every_clock_hides_order_if_and_only_if_rest_and_gaps [DecidableEq I] {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) :
    (∀ j, HidesItsOrder (readsOf update j)) ↔ ∃ (strength : I → I → Int) (rest : I → Int), ∀ before now j, update before now j = 2 * now j - before + rest j + pullOn strength now j := by
  constructor
  · intro hidden
    refine ⟨stepAdds update, fun j => pullOf update (fun _ => 0) j, fun before now j => ?_⟩
    rw [update_goes_on_and_adds_pull keeps, pull_of_update_is_rest_and_gaps_when_order_hidden keeps (hidden j)]; constructive_ring
  · rintro ⟨strength, rest, straight⟩ j T
    -- one row of shares: the clock itself is read by every link, and twice by going on as it went
    let share (i : I) : Int := strength j i + (2 - total (strength j)) * unit j i
    have reads (w : Option I → Int) : readsOf update j w = rest j + ((total fun i => share i * w (some i)) - w none) := by
      have row : (total fun i => share i * w (some i)) = (total fun i => strength j i * w (some i)) + (2 - total (strength j)) * w (some j) := by
        rw [← total_unit_mul j fun i => w (some i), ← total_times, ← total_add]
        exact total_congr fun i => by show (strength j i + (2 - total (strength j)) * unit j i) * _ = _; constructive_ring
      have pulled : pullOn strength (fun i => w (some i)) j = (total fun i => strength j i * w (some i)) + -1 * w (some j) * total (strength j) := by
        rw [← total_times, ← total_add]; exact total_congr fun i => by constructive_ring
      rw [row]; show update (w none) (fun i => w (some i)) j = _
      rw [straight, pulled]; constructive_ring
    have twice (S : Option I → Option I → Int) : (total fun k => share k * (rest j + ((total fun i => share i * S (some i) (some k)) - S none (some k)))) =
        rest j * total share + ((total fun k => total fun i => share k * (share i * S (some i) (some k))) + -1 * total fun k => share k * S none (some k)) := by
      rw [← total_times, ← total_times, ← total_add, ← total_add]
      exact total_congr fun k => by rw [total_times]; constructive_ring
    rw [reads, reads]; simp only [reads]
    rw [twice T, twice fun near far => T far near, total_swap fun k i => share k * (share i * T (some i) (some k)),
      show (total fun i => total fun k => share k * (share i * T (some i) (some k))) = total fun i => total fun k => share i * (share k * T (some i) (some k)) from
        total_congr fun i => total_congr fun k => by constructive_ring]
    constructive_ring

/-! ## 4. The two put together -/

/-- **The pull is made of pushes.** Plain words: a clock goes on as it went and gets one push for each other clock, and each push goes by the gap between the two.
Formally: next = 2·now − before + Σᵢ push j i (nowᵢ − nowⱼ). -/
def PullMadeOfPushes (push : I → I → Int → Int) (update : Int → (I → Int) → I → Int) : Prop := ∀ before now j, update before now j = 2 * now j - before + total fun i => push j i (now i - now j)

/-- **Every push is returned.** Plain words: what the one clock gives, the other gives back, equal and opposite. It is the pull itself that is returned, and not a mass times the pull as in
`BalanceOfPushes.clocks_have_one_action_if_and_only_if_pushes_returned`. Formally: push i j (−gap) = −push j i gap. -/
def EveryPushReturned (push : I → I → Int → Int) : Prop := ∀ j i gap, push i j (-gap) = -push j i gap

/-- **Nothing is pulled when all clocks agree.** Plain words: no clock has a rest. -/
def NoPullWhenAllAgree (update : Int → (I → Int) → I → Int) : Prop := ∀ j, pullOf update (fun _ => 0) j = 0

/-- **Kept squares are a hidden order, returned pushes and no rest, together.** Plain words: let an update keep each clock's own zero and motion. It keeps the squares, for some strengths equal from both ends of every
link and with no rest, exactly when three things hold: no clock shows which of two far ends ticked first, every push is returned, and nothing is pulled when all clocks agree. The hidden order makes the pull straight.
The returned pushes make what is straight equal from both ends.
Formally: (∃ equal strengths, K(next, now) = K(now, before) from every start) ↔ (∀ j, `HidesItsOrder`) ∧ (∃ push, `PullMadeOfPushes` ∧ `EveryPushReturned`) ∧ `NoPullWhenAllAgree`. -/
theorem squares_kept_if_and_only_if_order_hidden_and_pushes_returned [DecidableEq I] {update : Int → (I → Int) → I → Int} (keeps : KeepsZeroAndMotionOnNet update) :
    (∃ strength : I → I → Int, (∀ i j, strength i j = strength j i) ∧ KeepsSquares strength (fun _ => 0) update) ↔
      (∀ j, HidesItsOrder (readsOf update j)) ∧ (∃ push, PullMadeOfPushes push update ∧ EveryPushReturned push) ∧ NoPullWhenAllAgree update := by
  constructor
  · rintro ⟨strength, equal_both_sides, kept⟩
    have straight := (update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps equal_both_sides _ keeps).1 kept
    refine ⟨(every_clock_hides_order_if_and_only_if_rest_and_gaps keeps).2 ⟨strength, _, straight⟩, ⟨fun j i gap => strength j i * gap, fun before now j => ?_, fun j i gap => ?_⟩, fun j => ?_⟩
    · rw [straight, Int.add_zero]; rfl
    · show strength i j * -gap = -(strength j i * gap); rw [equal_both_sides i j]; constructive_ring
    · have level : pullOn strength (fun _ => 0) j = 0 := (total_congr fun i => by rw [Int.sub_self, Int.mul_zero]).trans total_zero
      unfold pullOf; rw [straight, level]; rfl
  · rintro ⟨hidden, ⟨push, made, returned⟩, quiet⟩
    have pulled (now : I → Int) (j : I) : pullOf update now j = total fun i => push j i (now i - now j) := by unfold pullOf; rw [made]; constructive_ring
    have straight (now : I → Int) (j : I) : pullOf update now j = pullOn (stepAdds update) now j := by rw [pull_of_update_is_rest_and_gaps_when_order_hidden keeps (hidden j), quiet j, Int.zero_add]
    -- a step of `size` by the clock i alone, felt at j: the pushes say what it is, and the straight pull says what it is
    have felt {i j : I} (apart : i ≠ j) (size : Int) : push j i size = stepAdds update j i * size + push j i 0 := by
      have away : unit i j = 0 := ite_eq_right (Ne.symm apart)
      have others : (total fun k => push j k 0) = 0 := (show (total fun i => push j i (0 - 0)) = 0 from (pulled (fun _ => 0) j).symm.trans (quiet j))
      have by_pushes : pullOf update (fun k => size * unit i k) j = push j i size - push j i 0 := by
        rw [pulled, away, Int.mul_zero]
        have row : (total fun k => push j k (size * unit i k - 0)) = (total fun k => (push j k size - push j k 0) * unit i k) + total fun k => push j k 0 := by
          rw [← total_add]; refine total_congr fun k => ?_
          by_cases same : k = i
          · rw [same, show unit i i = 1 from ite_eq_left rfl, Int.mul_one, Int.sub_zero]; constructive_ring
          · rw [show unit i k = 0 from ite_eq_right same, Int.mul_zero, Int.sub_zero]; constructive_ring
        rw [row, total_unit, others, Int.add_zero]
      have by_gaps : pullOn (stepAdds update) (fun k => size * unit i k) j = stepAdds update j i * size := by
        refine (total_congr fun k => ?_).trans (total_unit (fun k => stepAdds update j k * size) i)
        show stepAdds update j k * (size * unit i k - size * unit i j) = _
        rw [away]; constructive_ring
      rw [straight, by_gaps] at by_pushes; constructive_linarith
    have equal_both_sides (i j : I) : stepAdds update i j = stepAdds update j i := by
      by_cases same : i = j
      · rw [same]
      · have one := returned j i 1
        have none := returned j i 0
        rw [felt same, felt (Ne.symm same)] at one; rw [Int.neg_zero] at none; constructive_linarith
    refine ⟨stepAdds update, equal_both_sides, (update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps equal_both_sides _ keeps).2 fun before now j => ?_⟩
    rw [update_goes_on_and_adds_pull keeps, straight, Int.add_zero]

end KeptSquares
