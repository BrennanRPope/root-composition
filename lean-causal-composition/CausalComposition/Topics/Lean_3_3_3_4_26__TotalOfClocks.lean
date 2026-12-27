/-
  3.3.3.4.26 The total of the clocks: what a pull never touches
  =============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_26__total-of-clocks/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Any finite number of clocks, any links between them, whole numbers. A pull reads only gaps: the strength of a link, times how far the other clock is ahead.

  1. `total_pull_zero_if_and_only_if_balanced`: the pulls total nought, whatever the clocks show, exactly when each clock pulls as hard as it is pulled. Strengths equal on both sides of every link are enough.
  2. `total_moved_only_by_rest`: so the total coasts, and only a rest can push it. `clock_is_total_and_gaps`: the total and the gaps together are all there is.
  3. `no_pull_if_and_only_if_linked_clocks_agree`: a pull is quiet only where linked clocks agree. `PullByPosition.connected_only_common` has it for four clocks in a ring, over any ordered field.
  4. `total_of_strands_ticks_as_one_clock`: strands, each with a clock in every cell. Their total ticks by the cells' pull, and nothing the strands do to each other shows in it. `total_is_a_clock_if_and_only_if_strands_pulled_alike`: this needs every strand to be pulled alike, and nothing more.
-/
import CausalComposition.Topics.Lean_3_3_3_4_8__SquaresHere

namespace TotalOfClocks

open EvenHere SquaresHere AnyNumberOfSteps

variable {I S : Type} [Entries I] [Entries S]

/-- The pull on the clock j: for each other clock i, the link's strength times how far i is ahead of j. -/
def pullOn (strength : I → I → Int) (shown : I → Int) (j : I) : Int := total fun i => strength j i * (shown i - shown j)

theorem total_zero : (total fun _ : I => (0 : Int)) = 0 := (total_times 0 fun _ => 0).trans (Int.zero_mul _)

/-- Only gaps are read: every clock moved alike changes no pull. -/
theorem pull_unchanged_by_common_shift (strength : I → I → Int) (shown : I → Int) (shift : Int) (j : I) : pullOn strength (fun i => shift + shown i) j = pullOn strength shown j :=
  total_congr fun i => by show strength j i * (shift + shown i - (shift + shown j)) = _; constructive_ring

/-! ## 1. The pulls total nought -/

/-- What all the pulls come to: each clock's value, times how much harder it pulls than it is pulled. -/
theorem total_pullOn (strength : I → I → Int) (shown : I → Int) : total (pullOn strength shown) = total fun i => ((total fun j => strength j i) - total fun j => strength i j) * shown i := by
  have ahead : (total fun j => total fun i => strength j i * shown i) = total fun i => (total fun j => strength j i) * shown i := by
    rw [total_swap]; exact total_congr fun i => (total_congr fun j => Int.mul_comm _ _).trans ((total_times _ _).trans (Int.mul_comm _ _))
  have behind : (total fun j => total fun i => strength j i * shown j) = total fun j => (total fun i => strength j i) * shown j :=
    total_congr fun j => (total_congr fun i => Int.mul_comm _ _).trans ((total_times _ _).trans (Int.mul_comm _ _))
  have split : total (pullOn strength shown) = (total fun j => total fun i => strength j i * shown i) + -1 * total fun j => total fun i => strength j i * shown j := by
    rw [← total_times, ← total_add]; refine total_congr fun j => ?_
    show (total fun i => _) = _; rw [← total_times, ← total_add]; exact total_congr fun i => by constructive_ring
  rw [split, ahead, behind, ← total_times, ← total_add]; exact total_congr fun i => by constructive_ring

/-- **When the pulls total nought.** Plain words: whatever the clocks show, all the pulls together come to nothing. That holds exactly when each clock pulls the others as hard as they pull it.
Shape: tug of war on a net of ropes. Every rope pulls both its ends, so the whole net stays where it is.
Formally: Σⱼ pull j = 0 for all values ↔ Σᵢ strength i j = Σᵢ strength j i for every j. -/
theorem total_pull_zero_if_and_only_if_balanced [DecidableEq I] (strength : I → I → Int) : (∀ shown, total (pullOn strength shown) = 0) ↔ ∀ j, (total fun i => strength i j) = total fun i => strength j i := by
  constructor
  · intro none j
    have h := (total_pullOn strength (unit j)).symm.trans (none (unit j))
    exact Int.eq_of_sub_eq_zero ((total_unit (fun i => (total fun j => strength j i) - total fun j => strength i j) j).symm.trans h)
  · intro balanced shown
    refine (total_pullOn strength shown).trans ((total_congr fun i => ?_).trans total_zero)
    rw [balanced i, Int.sub_self, Int.zero_mul]

/-- With strengths equal on both sides of every link, the pulls total nought. -/
theorem total_pullOn_eq_zero {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (shown : I → Int) : total (pullOn strength shown) = 0 := by
  refine (total_pullOn strength shown).trans ((total_congr fun i => ?_).trans total_zero)
  rw [show (fun j => strength j i) = fun j => strength i j from funext fun j => equal_both_sides j i, Int.sub_self, Int.zero_mul]

/-! ## 2. The total coasts -/

/-- One tick of every clock: it goes on as it went, with its rest and the pull added. This is core result 2.11's form, on any links. -/
def ClocksTick (strength : I → I → Int) (rest before now next : I → Int) : Prop := ∀ j, next j = 2 * now j - before j + rest j + pullOn strength now j

/-- **Only a rest moves the total.** Plain words: add up all the clocks. The total goes on as it went. No pull between them speeds it up or slows it down. Only their rests do.
Formally: Σ next = 2·Σ now − Σ before + Σ rest. -/
theorem total_moved_only_by_rest {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) {rest before now next : I → Int} (tick : ClocksTick strength rest before now next) :
    total next = 2 * total now - total before + total rest := by
  have opened : total next = 2 * total now + (-1 * total before + (total rest + total (pullOn strength now))) := by
    rw [← total_times, ← total_times, ← total_add, ← total_add, ← total_add]; exact total_congr fun j => by rw [tick j]; constructive_ring
  rw [opened, total_pullOn_eq_zero equal_both_sides]; constructive_ring

/-- **The total and the gaps are all there is.** Plain words: as many times as there are clocks, a clock's value is the total and its gaps to all the others. The pull works on the gaps and leaves the total alone. -/
theorem clock_is_total_and_gaps (shown : I → Int) (j : I) : (total fun _ : I => (1 : Int)) * shown j = total shown + total fun i => shown j - shown i := by
  rw [← total_add, Int.mul_comm, ← total_times]; exact total_congr fun i => by constructive_ring

/-! ## 3. Where a pull is quiet -/

omit [Entries S] in
theorem total_nonneg {w : I → Int} (at_least : ∀ i, 0 ≤ w i) : 0 ≤ total w := by
  unfold total; induction (Entries.list : List I) with
  | nil => exact Int.le_refl 0
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; exact Int.add_nonneg (at_least i) ih

/-- If nothing is below nought and the total is nought, everything is nought. -/
theorem eq_zero_of_total_eq_zero [DecidableEq I] {w : I → Int} (at_least : ∀ i, 0 ≤ w i) (total_eq_zero : total w = 0) (i : I) : w i = 0 := by
  -- split the total into this one and the others
  have others : 0 ≤ total fun k => w k * (1 - unit i k) := total_nonneg fun k => Int.mul_nonneg (at_least k) (by unfold unit; by_cases e : k = i <;> simp only [e, ite_true, ite_false] <;> decide)
  have split : total w = (total fun k => w k * (1 - unit i k)) + total fun k => w k * unit i k := by rw [← total_add]; exact total_congr fun k => by constructive_ring
  rw [total_unit, total_eq_zero] at split
  exact Int.le_antisymm (by rw [split]; exact Int.le_add_of_nonneg_left others) (at_least i)

/-- Twice the values weighed by their pulls: every gap squared, with a minus. -/
theorem total_mul_pullOn {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (shown : I → Int) :
    2 * (total fun j => shown j * pullOn strength shown j) = -1 * total fun j => total fun i => strength j i * ((shown i - shown j) * (shown i - shown j)) := by
  have one : (total fun j => shown j * pullOn strength shown j) = total fun j => total fun i => strength j i * (shown j * (shown i - shown j)) :=
    total_congr fun j => (total_times _ _).symm.trans (total_congr fun i => by constructive_ring)
  have other : (total fun j => shown j * pullOn strength shown j) = total fun j => total fun i => strength j i * (shown i * (shown j - shown i)) := by
    rw [one, total_swap]; exact total_congr fun j => total_congr fun i => by rw [equal_both_sides i j]
  have both : 2 * (total fun j => shown j * pullOn strength shown j) = (total fun j => total fun i => strength j i * (shown j * (shown i - shown j))) + total fun j => total fun i => strength j i * (shown i * (shown j - shown i)) := by
    rw [← one, ← other]; constructive_ring
  rw [both, ← total_add, ← total_times]
  refine total_congr fun j => ?_
  rw [← total_add, ← total_times]; exact total_congr fun i => by constructive_ring

/-- If the values, weighed by their own pulls, total nought, then every two linked clocks show the same. -/
theorem eq_of_total_mul_pullOn_eq_zero [DecidableEq I] {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (together : ∀ i j, 0 ≤ strength i j) {shown : I → Int}
    (total_eq_zero : (total fun j => shown j * pullOn strength shown j) = 0) (j i : I) (linked : strength j i ≠ 0) : shown i = shown j := by
  have least : ∀ j i, 0 ≤ strength j i * ((shown i - shown j) * (shown i - shown j)) := fun j i => Int.mul_nonneg (together j i) (OrderedFieldFacts.mul_self_nonneg _)
  have squares : (total fun j => total fun i => strength j i * ((shown i - shown j) * (shown i - shown j))) = 0 := by
    have h := total_mul_pullOn equal_both_sides shown
    rw [total_eq_zero] at h; constructive_linarith
  have here := eq_zero_of_total_eq_zero (least j) (eq_zero_of_total_eq_zero (fun j => total_nonneg (least j)) squares j) i
  exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.1 ((Int.mul_eq_zero.1 here).resolve_left linked)).elim id id)

/-- **A pull is quiet only where linked clocks agree.** Plain words: let every link pull its ends together or not at all, equally on both sides. No clock is pulled exactly when every two linked clocks show the same. So in a cluster, where one can walk from any clock to any other along links, the one thing no pull touches is a value shared by all.
Formally: with 0 ≤ strength i j = strength j i, pull = 0 everywhere ↔ strength j i ≠ 0 forces shown i = shown j. -/
theorem no_pull_if_and_only_if_linked_clocks_agree [DecidableEq I] {strength : I → I → Int} (equal_both_sides : ∀ i j, strength i j = strength j i) (together : ∀ i j, 0 ≤ strength i j) (shown : I → Int) :
    (∀ j, pullOn strength shown j = 0) ↔ ∀ j i, strength j i ≠ 0 → shown i = shown j := by
  constructor
  · exact fun quiet => eq_of_total_mul_pullOn_eq_zero equal_both_sides together ((total_congr fun j => by rw [quiet, Int.mul_zero]).trans total_zero)
  · intro agree j
    refine (total_congr fun i => ?_).trans total_zero
    show strength j i * (shown i - shown j) = 0
    by_cases linked : strength j i = 0
    · rw [linked, Int.zero_mul]
    · rw [agree j i linked, Int.sub_self, Int.mul_zero]

/-! ## 4. Strands, and the clock that is their total -/

/-- **The total of the strands is one clock.** Plain words: every strand has a clock in every cell. Cells pull on each other, alike for every strand. The strands may pull on each other too, in each cell as they like, equally on both sides. Add the strands up in every cell. The totals tick by the cells' pull, and nothing the strands do to each other shows in them.
Formally: for x with x″ₛⱼ = 2x′ₛⱼ − xₛⱼ + restₛⱼ + (cells' pull) + (strands' pull at j), the totals Xⱼ = Σₛ xₛⱼ have X″ = 2X′ − X + Σₛ rest + cells' pull on X′. -/
theorem total_of_strands_ticks_as_one_clock (cells : I → I → Int) {strands : I → S → S → Int} (equal_both_sides : ∀ j s t, strands j s t = strands j t s) {rest before now next : S → I → Int}
    (tick : ∀ s j, next s j = 2 * now s j - before s j + rest s j + pullOn cells (now s) j + pullOn (strands j) (fun t => now t j) s) :
    ClocksTick cells (fun j => total fun s => rest s j) (fun j => total fun s => before s j) (fun j => total fun s => now s j) fun j => total fun s => next s j := fun j => by
  have pulled : (total fun s => pullOn cells (now s) j) = pullOn cells (fun i => total fun s => now s i) j := by
    refine (total_swap _).trans (total_congr fun i => ?_)
    rw [total_times]; refine congrArg (cells j i * ·) ?_
    have h := total_add (fun s => now s i) fun s => -1 * now s j
    rw [total_times] at h
    exact (total_congr fun s => by constructive_ring).trans (h.trans (by constructive_ring))
  show (total fun s => next s j) = 2 * (total fun s => now s j) - (total fun s => before s j) + (total fun s => rest s j) + _
  have opened : (total fun s => next s j) = 2 * (total fun s => now s j) + (-1 * (total fun s => before s j) + ((total fun s => rest s j) + ((total fun s => pullOn cells (now s) j) + total fun s => pullOn (strands j) (fun t => now t j) s))) := by
    rw [← total_times, ← total_times, ← total_add, ← total_add, ← total_add, ← total_add]; exact total_congr fun s => by rw [tick s j]; constructive_ring
  rw [opened, pulled, show (total fun s => pullOn (strands j) (fun t => now t j) s) = 0 from total_pullOn_eq_zero (equal_both_sides j) _]; constructive_ring

/-- **It needs every strand pulled alike, and nothing more.** Plain words: say each strand feels the cells in its own strength. If the totals are to be a clock of their own, so that equal totals are always pulled equally, then every link must pull every strand alike. And that is enough. -/
theorem total_is_a_clock_if_and_only_if_strands_pulled_alike [DecidableEq I] [DecidableEq S] (cells : S → I → I → Int) :
    (∀ x y : S → I → Int, (∀ j, (total fun s => x s j) = total fun s => y s j) → ∀ j, (total fun s => pullOn (cells s) (x s) j) = total fun s => pullOn (cells s) (y s) j) ↔ ∀ s t j i, i ≠ j → cells s j i = cells t j i := by
  have lone : ∀ s i j, i ≠ j → (total fun r => pullOn (cells r) (fun k => unit s r * unit i k) j) = cells s j i := fun s i j away => by
    refine (total_congr fun r => ?_).trans (total_unit (fun r => cells r j i) s)
    refine (total_congr fun k => ?_).trans (total_unit (fun _ => cells r j i * unit s r) i)
    show cells r j k * (unit s r * unit i k - unit s r * unit i j) = cells r j i * unit s r * unit i k
    rw [show unit i j = 0 from ite_eq_right fun e => away e.symm, Int.mul_zero, Int.sub_zero]
    unfold unit; by_cases e : k = i
    · rw [e]; constructive_ring
    · rw [ite_eq_right e, Int.mul_zero, Int.mul_zero, Int.mul_zero]
  constructor
  · intro clock s t j i away
    have same := clock (fun r k => unit s r * unit i k) (fun r k => unit t r * unit i k) (fun k => by
      have one : ∀ s : S, (total fun r => unit s r * unit i k) = unit i k := fun s => (total_congr fun r => Int.mul_comm _ _).trans (total_unit (fun _ => unit i k) s)
      rw [one, one]) j
    rwa [lone s i j away, lone t i j away] at same
  · intro alike x y totals j
    have gathered : ∀ x : S → I → Int, (total fun s => pullOn (cells s) (x s) j) = total fun s => total fun i => (if i = j then 0 else cells s j i) * (x s i - x s j) := fun x => total_congr fun s => total_congr fun i => by
      by_cases e : i = j
      · rw [e, Int.sub_self, Int.mul_zero, Int.mul_zero]
      · rw [ite_eq_right e]
    rw [gathered, gathered, total_swap, total_swap (fun s i => _ * (y s i - y s j))]
    refine total_congr fun i => ?_
    by_cases e : i = j
    · simp only [ite_eq_left e, Int.zero_mul]
    · simp only [ite_eq_right e]
      have gaps : ∀ z : S → I → Int, (total fun s => z s i - z s j) = (total fun s => z s i) + -1 * total fun s => z s j := fun z => by
        rw [← total_times, ← total_add]; exact total_congr fun s => by constructive_ring
      -- one strength for all
      have one : ∀ z : S → I → Int, ∀ t, (total fun s => cells s j i * (z s i - z s j)) = cells t j i * ((total fun s => z s i) + -1 * total fun s => z s j) := fun z t => by
        rw [← gaps, ← total_times]; exact total_congr fun s => by rw [alike s t j i e]
      cases h : (Entries.list : List S) with
      | nil => unfold total; rw [h]; rfl
      | cons t _ => rw [one x t, one y t, totals i, totals j]

end TotalOfClocks
