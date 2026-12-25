/-
  3.3.3.4 Swap the reads: does the order of two far-apart readings change what is written?
  ========================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The picture. One log, one entangled pair, a reading at place A and a reading at place B, too far apart for either to
  hear of the other. The log is append-only and deterministic: a value is worked out from what is already written plus
  the setting chosen at that place at that moment. Run it twice from the same earlier log: once writing A's reading
  first, once writing B's first. Are the same values written?

  What the model assumes, all of it visible in the types:
    * one value per reading, fixed by the log so far (`Writer` is a function: no chance, no second result);
    * a setting enters the log only with its own reading (`Writer` gets the earlier log, the readings written since,
      and the setting at this place, and nothing about a setting still to come);
    * the earlier log is the same whichever settings are picked later (each count below holds the start fixed while
      the four setting pairs vary);
    * the writer may read the whole log, near or far. Nothing local is assumed.

  A. `order_free_values_are_local`: if the swap changes no value, each value depends only on the earlier log and its own
     place's setting. `order_free_run_is_two`: so the run's CHSH sum is 2 or −2.
  B. `sum_le_two_add_twice_changes`: in general the sum passes 2 by at most twice the number of setting pairs where the
     second reader's value changes under the swap. `changes_needed`: over any list of runs with average sum at least
     p/q, the changes number at least (p/q − 2)/2 a run, a share (p/q − 2)/8 of the four setting pairs.
  C. `forty_runs_*`: the count is exact. Forty runs reach 14/5 (just under 2√2) with one value in ten changed, the
     same table of answers in both orders and no signal either way.
  D. Ways out, closed or priced. `seen_values_kept_by_a_meeting_stay_within_two`: a value settled when the two records
     meet doesn't help if each side saw a value first and the meeting keeps it. `above_two_reads_the_far_setting`: in a
     run past 2 the second reader's value moves with the far setting, so whoever could read the earlier log in full
     could send a signal. `chosen_at_the_meeting_is_order_free`: with no value seen before the meeting, the swap changes
     nothing and the sum can be anything up to 4.

  Known: A is Gisin's argument (2010), after Hardy (1992), here for a writer of a log. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3__Entanglement

namespace SwapTheReads

open Entanglement

/-- The two places. -/
inductive Place where
  | A
  | B
  deriving DecidableEq

/-- A reading, as the log keeps it: where, with which setting, and the value written. -/
structure Reading where
  place : Place
  setting : Bool
  value : Bool
  deriving DecidableEq

/-- **Writer**: the rule that writes the next value of an append-only log.
Plain words: look at everything written so far and at the setting just chosen here, and write one value.
Formal: a function of the earlier log (of any type σ), the readings written since, newest first, the place and its
setting. Physics: a deterministic hidden-variable model, σ the hidden state, with no locality assumed. -/
abbrev Writer (σ : Type) := σ → List Reading → Place → Bool → Bool

variable {σ : Type}

/-- The value written at a place when its reading goes first. It can use nothing about the far setting: that is not in
the log yet. -/
def first (w : Writer σ) (start : σ) (p : Place) (x : Bool) : Bool := w start [] p x

/-- The value written at place p, setting y, right after place q was read with setting x. -/
def second (w : Writer σ) (start : σ) (q : Place) (x : Bool) (p : Place) (y : Bool) : Bool :=
  w start [⟨q, x, first w start q x⟩] p y

/-- The two values (A's, B's) when A's reading is written first. -/
def writeAThenB (w : Writer σ) (start : σ) (a b : Bool) : Bool × Bool :=
  (first w start .A a, second w start .A a .B b)

/-- The two values (A's, B's) when B's reading is written first. -/
def writeBThenA (w : Writer σ) (start : σ) (a b : Bool) : Bool × Bool :=
  (second w start .B b .A a, first w start .B b)

/-- **Order free**: from this earlier log, writing the two readings in either order writes the same two values, for
every choice of settings. Relativity: the run is the same for observers who disagree about which reading came first. -/
def OrderFree (w : Writer σ) (start : σ) : Prop :=
  ∀ a b, writeAThenB w start a b = writeBThenA w start a b

/-! ## A. If the swap changes nothing, each value is local -/

/-- **Order-free values are local.**
Plain words: if it never matters who writes first, then each value is the one its place would have written on its own,
from the earlier log and its own setting.
Formal: `OrderFree w start` gives `writeAThenB w start a b = (first w start A a, first w start B b)`. -/
theorem order_free_values_are_local {w : Writer σ} {start : σ} (h : OrderFree w start) (a b : Bool) :
    writeAThenB w start a b = (first w start .A a, first w start .B b) :=
  have hB : (writeAThenB w start a b).2 = first w start .B b := congrArg Prod.snd (h a b)
  Prod.ext rfl hB

/-- The CHSH sum of one run's four possible setting pairs, for any rule giving the two values. -/
def chshOf (values : Bool → Bool → Bool × Bool) : Int :=
  let e a b := val (values a b).1 * val (values a b).2
  e false false + e false true + e true false - e true true

/-- **An order-free run stops at 2.** Its sum is 2 or −2. -/
theorem order_free_run_is_two {w : Writer σ} {start : σ} (h : OrderFree w start) :
    chshOf (writeAThenB w start) = 2 ∨ chshOf (writeAThenB w start) = -2 := by
  have e : chshOf (writeAThenB w start) =
      chshFixed (first w start .A false, first w start .A true, first w start .B false, first w start .B true) := by
    simp only [chshOf, order_free_values_are_local h, chshFixed]
  rw [e]
  exact chshFixed_pm _

/-! ## B. How many values must change -/

/-- 1 where two values differ, 0 where they agree. -/
def changed (x y : Bool) : Int := if x = y then 0 else 1

/-- Over the four setting pairs, how many times B's value changes when the two readings are swapped. -/
def changesAtB (w : Writer σ) (start : σ) : Int :=
  let c a b := changed (writeAThenB w start a b).2 (writeBThenA w start a b).2
  c false false + c false true + c true false + c true true

/-- Over the four setting pairs, how many times A's value changes when the two readings are swapped. -/
def changesAtA (w : Writer σ) (start : σ) : Int :=
  let c a b := changed (writeAThenB w start a b).1 (writeBThenA w start a b).1
  c false false + c false true + c true false + c true true

/-- One product moves by at most 2, and only where the value moved. -/
theorem product_moves_with_value (x y z : Bool) :
    val x * val y ≤ val x * val z + 2 * changed y z ∧ val x * val z ≤ val x * val y + 2 * changed y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- **The sum passes 2 by at most twice the changes.**
Plain words: compare the run with the one where each place writes on its own, which stops at 2. The two differ only
where B's value depended on going second, and each such setting pair can add at most 2.
Formal: |S| ≤ 2 + 2·(number of the four setting pairs where B's value changes under the swap). -/
theorem sum_le_two_add_twice_changes (w : Writer σ) (start : σ) :
    chshOf (writeAThenB w start) ≤ 2 + 2 * changesAtB w start ∧
    -chshOf (writeAThenB w start) ≤ 2 + 2 * changesAtB w start := by
  have h := chshFixed_pm
    (first w start .A false, first w start .A true, first w start .B false, first w start .B true)
  have h00 := product_moves_with_value (first w start .A false) (second w start .A false .B false) (first w start .B false)
  have h01 := product_moves_with_value (first w start .A false) (second w start .A false .B true) (first w start .B true)
  have h10 := product_moves_with_value (first w start .A true) (second w start .A true .B false) (first w start .B false)
  have h11 := product_moves_with_value (first w start .A true) (second w start .A true .B true) (first w start .B true)
  simp only [chshFixed] at h
  simp only [chshOf, changesAtB, writeAThenB, writeBThenA]
  rcases h with h | h <;> constructor <;> constructive_linarith_cases

/-- The mirror statement: with B written first, the sum passes 2 by at most twice the changes at A. -/
theorem sum_le_two_add_twice_changes_mirror (w : Writer σ) (start : σ) :
    chshOf (writeBThenA w start) ≤ 2 + 2 * changesAtA w start ∧
    -chshOf (writeBThenA w start) ≤ 2 + 2 * changesAtA w start := by
  have h := chshFixed_pm
    (first w start .A false, first w start .A true, first w start .B false, first w start .B true)
  have h00 := product_moves_with_value (first w start .B false) (first w start .A false) (second w start .B false .A false)
  have h01 := product_moves_with_value (first w start .B true) (first w start .A false) (second w start .B true .A false)
  have h10 := product_moves_with_value (first w start .B false) (first w start .A true) (second w start .B false .A true)
  have h11 := product_moves_with_value (first w start .B true) (first w start .A true) (second w start .B true .A true)
  simp only [chshFixed] at h
  simp only [chshOf, changesAtA, writeAThenB, writeBThenA]
  rcases h with h | h <;> constructor <;> constructive_linarith_cases

/-- The total sum of a list of runs, one earlier log each. -/
def totalSum (w : Writer σ) (runs : List σ) : Int := (runs.map fun s => chshOf (writeAThenB w s)).sum

/-- The total changes at B over a list of runs, four setting pairs each. -/
def totalChanges (w : Writer σ) (runs : List σ) : Int := (runs.map (changesAtB w)).sum

theorem total_sum_le (w : Writer σ) (runs : List σ) :
    totalSum w runs ≤ 2 * (runs.length : Int) + 2 * totalChanges w runs := by
  unfold totalSum totalChanges
  induction runs with
  | nil => simp
  | cons s t ih =>
    have h := (sum_le_two_add_twice_changes w s).1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    constructive_linarith_cases

/-- **The changes a score needs.**
Plain words: take any runs of any deterministic log whose average sum is at least p/q. Averaged over the four setting
pairs, at least a share (p/q − 2)/8 of B's values change when the two readings are swapped. At 14/5, just under 2√2,
that is one in ten.
Formal: if p·n ≤ q·(total sum) over n runs, with q ≥ 0, then (p − 2q)·n ≤ 2q·(total changes); there are 4n
(run, setting pair) cases, so the share of changes is at least (p/q − 2)/8. -/
theorem changes_needed (w : Writer σ) (runs : List σ) (p q : Int) (hq : 0 ≤ q)
    (h : p * (runs.length : Int) ≤ q * totalSum w runs) :
    (p - 2 * q) * (runs.length : Int) ≤ 2 * q * totalChanges w runs := by
  have h1 := Int.mul_le_mul_of_nonneg_left (total_sum_le w runs) hq
  have e1 : q * (2 * (runs.length : Int) + 2 * totalChanges w runs) =
      2 * q * (runs.length : Int) + 2 * q * totalChanges w runs := by constructive_ring
  have e2 : (p - 2 * q) * (runs.length : Int) = p * (runs.length : Int) - 2 * q * (runs.length : Int) := by
    constructive_ring
  rw [e1] at h1
  rw [e2]
  generalize p * (runs.length : Int) = u at *
  generalize q * totalSum w runs = v at *
  generalize 2 * q * (runs.length : Int) = x at *
  generalize 2 * q * totalChanges w runs = y at *
  constructive_linarith_cases

/-- **Past 2, some run must change.** If the runs' total sum passes 2 a run, the log is not order free in all of
them. -/
theorem past_two_some_run_changes (w : Writer σ) (runs : List σ)
    (h : 2 * (runs.length : Int) < totalSum w runs) : ¬ ∀ s ∈ runs, OrderFree w s := by
  intro hf
  have h0 : totalSum w runs ≤ 2 * (runs.length : Int) := by
    clear h
    unfold totalSum
    induction runs with
    | nil => simp
    | cons s t ih =>
      have ht := ih fun r hr => hf r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rcases order_free_run_is_two (hf s List.mem_cons_self) with e | e <;> rw [e] <;> constructive_linarith_cases
  exact Int.lt_irrefl _ (Int.lt_of_lt_of_le h h0)

/-! ## C. The count is exact: forty runs at 14/5 with one value in ten changed -/

/-- An earlier log for the forty runs: the setting pair (a₀, b₀) that is special in this run, an overall sign, and
whether the second reader makes up for the special pair. -/
structure Start where
  a₀ : Bool
  b₀ : Bool
  sign : Bool
  makesUp : Bool

/-- On their own, A and B win three of the four setting pairs and lose the special one. -/
def alone (s : Start) : Place → Bool → Bool
  | .A, x => s.sign ^^ (x && !s.b₀)
  | .B, y => s.sign ^^ (y && !s.a₀) ^^ (!s.a₀ && !s.b₀)

/-- Is this the run's special setting pair? Asked by the second reader, with its own setting and the far one. -/
def special (s : Start) : Place → Bool → Bool → Bool
  | .A, a, b => (a == s.a₀) && (b == s.b₀)
  | .B, b, a => (a == s.a₀) && (b == s.b₀)

/-- The writer of the forty runs: write as if alone, except that a second reader who finds the special setting pair
flips its value when this run makes up for it. -/
def fortyWriter : Writer Start := fun s log p x =>
  match log with
  | [] => alone s p x
  | r :: _ => alone s p x ^^ (s.makesUp && special s p x r.setting)

/-- Sixteen runs that make up for the special pair, and twenty-four that don't. -/
def fortyRuns : List Start :=
  let bools := [false, true]
  let starts (m : Bool) := bools.flatMap fun a => bools.flatMap fun b => bools.map fun s => Start.mk a b s m
  starts true ++ starts true ++ starts false ++ starts false ++ starts false

/-- How many of the runs write the pair of values (x, y) at settings (a, b). -/
def tally (values : Start → Bool → Bool → Bool × Bool) (a b x y : Bool) : Nat :=
  fortyRuns.countP fun s => values s a b == (x, y)

/-- The forty runs average 112/40 = 14/5. -/
theorem forty_runs_reach : fortyRuns.length = 40 ∧ totalSum fortyWriter fortyRuns = 112 := by decide

/-- Sixteen of the 160 values change: one in ten, exactly what `changes_needed` asks at 14/5. -/
theorem forty_runs_changes : totalChanges fortyWriter fortyRuns = 16 := by decide

/-- The order can't be read from the answers: each setting pair gives the same table of answers in both orders. -/
theorem forty_runs_same_table : ∀ a b x y,
    tally (writeAThenB fortyWriter) a b x y = tally (writeBThenA fortyWriter) a b x y := by decide

/-- No signal: at every setting pair, in either order, each place writes each value in 20 of the 40 runs. -/
theorem forty_runs_no_signal : ∀ a b x,
    tally (writeAThenB fortyWriter) a b x false + tally (writeAThenB fortyWriter) a b x true = 20 ∧
    tally (writeAThenB fortyWriter) a b false x + tally (writeAThenB fortyWriter) a b true x = 20 := by decide

/-! ## D. The ways out, closed or priced -/

/-- **A meeting that keeps what was seen doesn't help.**
Plain words: suppose the pair's values are settled only when the two records meet, but each side saw a value of its own
before that, and the meeting keeps both. Then the values are the ones each side saw on its own, and the runs stop at 2.
Formal: if `meet s a b = (seenA s a, seenB s b)` for all runs and settings, the total of n runs lies within ±2n. -/
theorem seen_values_kept_by_a_meeting_stay_within_two (seenA seenB : σ → Bool → Bool)
    (meet : σ → Bool → Bool → Bool × Bool) (keeps : ∀ s a b, meet s a b = (seenA s a, seenB s b)) (runs : List σ) :
    -2 * (runs.length : Int) ≤ (runs.map fun s => chshOf (meet s)).sum ∧
    (runs.map fun s => chshOf (meet s)).sum ≤ 2 * (runs.length : Int) := by
  have h := chsh_mix (runs.map fun s => (seenA s false, seenA s true, seenB s false, seenB s true))
  rw [List.length_map, List.map_map] at h
  have e : (runs.map fun s => chshOf (meet s)) =
      runs.map (chshFixed ∘ fun s => (seenA s false, seenA s true, seenB s false, seenB s true)) := by
    refine List.map_congr_left fun s _ => ?_
    simp only [chshOf, keeps, chshFixed, Function.comp]
  rw [e]
  exact h

/-- **Chosen at the meeting is order free, with no cap.** If neither side has a value before the records meet, one rule
for the pair can write both values from the two settings. The order of the settings plays no part, and the sum can
reach 4. So this way out needs a "no value yet" on each side, and 2√2 must come from the rule.
What the statement proves is that some rule for the pair scores 4; that no order enters is in its type, which has none. -/
theorem chosen_at_the_meeting_is_order_free :
    ∃ meet : Bool → Bool → Bool × Bool, chshOf meet = 4 :=
  ⟨fun a b => (false, a && b), by decide⟩

/-- **Past 2, the second value moves with the far setting.**
Plain words: if B's value, written second, were the same for both of A's settings, the run would stop at 2. So in any
run past 2, someone at B who knew the earlier log in full could tell which setting A picked.
Formal: if `second w start A false B b = second w start A true B b` for both b, the sum is 2 or −2. -/
theorem above_two_reads_the_far_setting (w : Writer σ) (start : σ)
    (h : ∀ b, second w start .A false .B b = second w start .A true .B b) :
    chshOf (writeAThenB w start) = 2 ∨ chshOf (writeAThenB w start) = -2 := by
  have e : chshOf (writeAThenB w start) =
      chshFixed (first w start .A false, first w start .A true,
        second w start .A true .B false, second w start .A true .B true) := by
    simp only [chshOf, writeAThenB, h, chshFixed]
  rw [e]
  exact chshFixed_pm _

/-- Values drawn beforehand at each place (births) don't help on their own: a birth value for A's reading and one for B's are
more of what the run starts from, so the count above holds for them too. One joint draw for both readings, made when they are
read, is not covered. -/
theorem births_at_each_place_change_nothing {β : Type} (w : Writer (σ × β × β)) (runs : List (σ × β × β)) (p q : Int)
    (hq : 0 ≤ q) (h : p * (runs.length : Int) ≤ q * totalSum w runs) :
    (p - 2 * q) * (runs.length : Int) ≤ 2 * q * totalChanges w runs :=
  changes_needed w runs p q hq h

end SwapTheReads
