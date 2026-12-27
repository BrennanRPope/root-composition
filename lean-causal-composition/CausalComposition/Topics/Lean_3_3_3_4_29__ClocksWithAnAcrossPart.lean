/-
  3.3.3.4.29 Can a clock keep its hand if it is given an across part?
  ===================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_29__clocks-with-an-across-part/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Give each clock's hand an across part and let it tick as a strand does. Three questions, three answers.

  1. The length: no. `one_cell_at_most_is_read_when_order_hidden_and_length_held`: a step that writes one cell's arrow, of any finite number of parts, two or more, hides its order from a far step that adds weighted pages, and holds the arrow's length whatever the cells show, reads one cell at most. More parts make no more room, since every cell read has as many.
  2. The sine: yes. `turning_changes_by_sines_tick_after_tick`: in any number of directions, how far a hand turns in a tick, counted by the area it sweeps, changes at every tick by the strengths times the sideways parts of the neighbours' hands.
  3. Turning on: no. `tick_of_cells_alike_stands_still`: with no gap a strand's tick leaves every part as it was. `no_step_goes_on_turning_when_order_hidden_from_adding`: no step that hides its order from such a far step and reads the hands before and now takes a hand on at every steady rate, not even these four: at rest, a quarter turn either way and a half turn.
-/
import CausalComposition.Topics.Lean_3_3_3_4_20__TwoMirrors
import CausalComposition.Topics.Lean_3_3_3_4_28__SineFromWholeSteps

namespace ClocksWithAnAcrossPart

open FarStepAndRest AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine HiddenOrderForcesAdding TotalOfClocks HeldLength SineFromWholeSteps

variable {ι Δ C : Type}

/-! ## 1. More parts make no more room -/

section Square
variable [Entries Δ] [DecidableEq Δ]

/-- **In a square table, columns at right angles and equally long make such rows too.** Plain words: as many columns as rows. If the columns all have squared length q and stand at right angles, so do the rows.

*Shape:* add up the squares of all that the rows miss by. The total comes out as nought, whatever the number of rows, so none misses. -/
theorem columns_at_right_angles_make_rows_at_right_angles {M : Tab Δ Δ} {q : Int} (columns : times (transpose M) M = scaled q still) : times M (transpose M) = scaled q still := by
  let P : Tab Δ Δ := times M (transpose M)
  -- the diagonal's total is the same for both products, and the product with itself is q times itself
  have diagonal : (total fun a => P a a) = q * total fun _ : Δ => 1 := by
    show (total fun a => total fun b => M a b * M a b) = _
    rw [total_swap, ← total_times]
    exact total_congr fun b => (congrFun (congrFun columns b) b).trans (by show q * still b b = q * 1; rw [show (still b b : Int) = 1 from ite_eq_left rfl])
  have again : times P P = scaled q P := by
    show times (times M (transpose M)) (times M (transpose M)) = _
    rw [times_assoc, ← times_assoc (transpose M), columns, times_scaled, still_times]
    exact funext fun _ => funext fun _ => (total_congr fun _ => by unfold scaled; constructive_ring).trans (total_times ..)
  have even : ∀ a b, P a b = P b a := fun a b => total_congr fun c => Int.mul_comm ..
  have squares : (total fun a => total fun b => (P a b - scaled q still a b) * (P a b - scaled q still a b)) = 0 := by
    have row : ∀ a, (total fun b => (P a b - scaled q still a b) * (P a b - scaled q still a b)) = -q * P a a + q * q := fun a => by
      have own : (total fun b => P a b * P a b) = q * P a a := (total_congr fun b => congrArg (P a b * ·) (even a b)).trans (congrFun (congrFun again a) a)
      rw [show (fun b => (P a b - scaled q still a b) * (P a b - scaled q still a b)) = fun b => P a b * P a b + (-2 * q * P a b + q * q) * unit a b from funext fun b => by
        show (P a b - q * still a b) * (P a b - q * still a b) = _
        by_cases e : b = a
        · rw [show (still a b : Int) = 1 from ite_eq_left e.symm, show (unit a b : Int) = 1 from ite_eq_left e]; constructive_ring
        · rw [show (still a b : Int) = 0 from ite_eq_right fun h => e h.symm, show (unit a b : Int) = 0 from ite_eq_right e]; constructive_ring, total_add, own, total_unit (fun b => -2 * q * P a b + q * q) a]
      constructive_ring
    rw [total_congr row, total_add, total_times, diagonal, show (fun _ : Δ => q * q) = fun _ => q * q * 1 from funext fun _ => (Int.mul_one _).symm, total_times]
    constructive_ring
  refine funext fun a => funext fun b => ?_
  have in_row := eq_zero_of_total_eq_zero (fun a => total_nonneg fun b => OrderedFieldFacts.mul_self_nonneg _) squares a
  have entry := eq_zero_of_total_eq_zero (fun b => OrderedFieldFacts.mul_self_nonneg _) in_row b
  exact Int.sub_eq_zero.1 ((Int.mul_eq_zero.1 entry).elim id id)

/-- What stands at right angles to every column of such a table is nought. -/
theorem eq_zero_of_dot_eq_zero_of_transpose_times {M : Tab Δ Δ} {q : Int} (some : q ≠ 0) (columns : times (transpose M) M = scaled q still) {v : Δ → Int} (angles : ∀ a, dot v (fun k => M k a) = 0) (part : Δ) : v part = 0 := by
  have grown : q * v part = 0 := by
    have h : (total fun k => times M (transpose M) part k * v k) = q * v part := by
      rw [columns_at_right_angles_make_rows_at_right_angles columns, show (fun k => scaled q still part k * v k) = fun k => q * v k * unit part k from funext fun k => by
        show q * still part k * v k = _
        by_cases e : k = part
        · rw [show (still part k : Int) = 1 from ite_eq_left e.symm, show (unit part k : Int) = 1 from ite_eq_left e]; constructive_ring
        · rw [show (still part k : Int) = 0 from ite_eq_right fun h => e h.symm, show (unit part k : Int) = 0 from ite_eq_right e]; constructive_ring, total_unit]
    rw [← h]
    show (total fun k => (total fun a => M part a * M k a) * v k) = 0
    rw [show (fun k => (total fun a => M part a * M k a) * v k) = fun k => total fun a => M part a * (v k * M k a) from funext fun k => (Int.mul_comm _ _).trans ((total_times _ _).symm.trans (total_congr fun a => by constructive_ring)), total_swap]
    exact (total_congr fun a => (total_times _ _).trans (by rw [show (total fun k => v k * M k a) = 0 from angles a, Int.mul_zero])).trans total_zero
  exact (Int.mul_eq_zero.1 grown).resolve_left some

end Square

/-- Every cell's arrow, of any number of parts, has length five. -/
def CellsHeld [Entries Δ] (w : ι × Δ → Int) : Prop := ∀ i, (total fun part => w (i, part) * w (i, part)) = 25

/-- The square of what the step writes is the same whatever the cells show. -/
def WritesOneLength [Entries Δ] (f : (ι × Δ → Int) → Δ → Int) : Prop := ∀ w w', CellsHeld w → CellsHeld w' → dot (f w) (f w) = dot (f w') (f w')

/-- Cell i isn't read: what stands there makes no difference. -/
def CellNotRead (f : (ι × Δ → Int) → Δ → Int) (i : ι) : Prop := ∀ w w', (∀ x : ι × Δ, x.1 ≠ i → w x = w' x) → f w = f w'

/-- Cell i is read and no other: what stands elsewhere makes no difference. -/
def OnlyCellRead (f : (ι × Δ → Int) → Δ → Int) (i : ι) : Prop := ∀ w w', (∀ part, w (i, part) = w' (i, part)) → f w = f w'

section Room
variable [Entries ι] [DecidableEq ι] [Entries Δ] [DecidableEq Δ]

/-- Hands laid into two chosen parts of every cell. -/
def layInto (plane : ι → Bool → Δ) (w : ι × Bool → Int) : ι × Δ → Int := fun x => total fun b => w (x.1, b) * unit (plane x.1 b) x.2

omit [Entries ι] [DecidableEq ι] in
theorem cellsHeld_layInto {plane : ι → Bool → Δ} (two : ∀ i, plane i false ≠ plane i true) {w : ι × Bool → Int} (face : OnFace w) : CellsHeld (layInto plane w) := fun i => by
  have each : ∀ part, layInto plane w (i, part) * layInto plane w (i, part) = w (i, false) * w (i, false) * unit (plane i false) part + w (i, true) * w (i, true) * unit (plane i true) part := fun part => by
    rw [show layInto plane w (i, part) = w (i, false) * unit (plane i false) part + w (i, true) * unit (plane i true) part from total_two _]
    by_cases a : part = plane i false
    · rw [show (unit (plane i false) part : Int) = 1 from ite_eq_left a, show (unit (plane i true) part : Int) = 0 from ite_eq_right fun h => two i (a.symm.trans h)]; constructive_ring
    · rw [show (unit (plane i false) part : Int) = 0 from ite_eq_right a]
      by_cases b : part = plane i true
      · rw [show (unit (plane i true) part : Int) = 1 from ite_eq_left b]; constructive_ring
      · rw [show (unit (plane i true) part : Int) = 0 from ite_eq_right b]; constructive_ring
  rw [total_congr each, total_add, total_unit (fun _ => w (i, false) * w (i, false)), total_unit (fun _ => w (i, true) * w (i, true))]; exact face i

/-- Read only two parts of every cell, and the hands' result applies. -/
theorem dot_eq_zero_and_dot_eq_of_writesOneLength {rest : Δ → Int} {share : Δ → ι × Δ → Int} (held : WritesOneLength fun w k => rest k + total fun x => share k x * w x) {plane : ι → Bool → Δ} (two : ∀ i, plane i false ≠ plane i true) :
    (∀ x : ι × Bool, dot rest (fun k => share k (x.1, plane x.1 x.2)) = 0) ∧ (∀ x y : ι × Bool, x ≠ y → dot (fun k => share k (x.1, plane x.1 x.2)) (fun k => share k (y.1, plane y.1 y.2)) = 0) ∧
      ∀ i, dot (fun k => share k (i, plane i false)) (fun k => share k (i, plane i false)) = dot (fun k => share k (i, plane i true)) fun k => share k (i, plane i true) := by
  have same : ∀ w, (fun k => rest k + total fun x => share k x * layInto plane w x) = restAndShares rest (fun k x => share k (x.1, plane x.1 x.2)) w := fun w => funext fun k => congrArg (rest k + ·) (by
    rw [total_pair, total_pair]
    refine total_congr fun i => ?_
    rw [show (fun part => share k (i, part) * layInto plane w (i, part)) = fun part => total fun b => w (i, b) * (share k (i, part) * unit (plane i b) part) from funext fun part => ((total_times _ _).symm.trans (total_congr fun b => by constructive_ring)), total_swap]
    exact total_congr fun b => (total_times _ _).trans (by rw [total_unit (fun part => share k (i, part))]; exact Int.mul_comm ..))
  exact (length_held_if_and_only_if_columns_at_right_angles rest fun k x => share k (x.1, plane x.1 x.2)).1 fun w w' face face' => by
    rw [← same, ← same]; exact held _ _ (cellsHeld_layInto two face) (cellsHeld_layInto two face')

/-- **More parts make no more room.** Plain words: let every cell hold an arrow with any number of parts, two or more: a hand, a hand with an across part, or more. Write one cell's new arrow by a step that nobody can put before or after a far step that adds weighted pages. If the new arrow has one length whatever the cells show, then for each cell the step either takes no notice of it, or takes notice of nothing else. So a cell that feels a neighbour as well as itself can't keep its own length, however many parts it is given.

*Shape:* the parts of one cell, turned every way, already fill all the directions that the new arrow has. A second cell comes with as many parts again, and there is no direction left for the first of them. -/
theorem one_cell_at_most_is_read_when_order_hidden_and_length_held {p r : Δ} (two_parts : p ≠ r) {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) {f : (ι × Δ → Int) → Δ → Int}
    (hidden : ∀ part, TradesWithFarRow weight fun w => f w part) (held : WritesOneLength f) (i : ι) : CellNotRead f i ∨ OnlyCellRead f i := by
  let share : Δ → ι × Δ → Int := fun k x => f (unit x) k - f (fun _ => 0) k
  have line : f = fun w k => f (fun _ => 0) k + total fun x => share k x * w x := funext fun w => funext fun k => ((trades_with_far_row_if_and_only_if_rest_and_shares apart first_counts second_counts _).1 (hidden k)).2 w
  have same_shares : ∀ w w', (∀ x, (∀ part, share part x = 0) ∨ w x = w' x) → f w = f w' := fun w w' same => by
    rw [line]; refine funext fun k => congrArg (f (fun _ => 0) k + ·) (total_congr fun x => ?_)
    show share k x * w x = share k x * w' x
    rcases same x with none | e
    · rw [none, Int.zero_mul, Int.zero_mul]
    · rw [e]
  -- another part than the one given
  let other : Δ → Δ := fun c => if c = p then r else p
  have differs : ∀ c, c ≠ other c := fun c h => by
    by_cases e : c = p
    · exact two_parts (e.symm.trans (h.trans (ite_eq_left e)))
    · exact e (h.trans (ite_eq_right e))
  have planes := fun plane two => dot_eq_zero_and_dot_eq_of_writesOneLength (plane := plane) (line ▸ held) two
  -- two parts of one cell
  have inside : ∀ c d, c ≠ d → dot (fun k => share k (i, c)) (fun k => share k (i, d)) = 0 ∧ dot (fun k => share k (i, c)) (fun k => share k (i, c)) = dot (fun k => share k (i, d)) fun k => share k (i, d) := fun c d e =>
    have h := planes (fun _ part => if part then d else c) fun _ => e
    ⟨h.2.1 (i, false) (i, true) fun h => Bool.noConfusion (congrArg Prod.snd h), h.2.2 i⟩
  -- parts of two cells
  have between : ∀ j, j ≠ i → ∀ c d, dot (fun k => share k (j, d)) (fun k => share k (i, c)) = 0 := fun j e c d => by
    have h := (planes (fun l part => if l = i then (if part then other c else c) else if part then other d else d) fun l => by
      by_cases s : l = i
      · rw [ite_eq_left s, ite_eq_left s]; exact differs c
      · rw [ite_eq_right s, ite_eq_right s]; exact differs d).2.1 (j, false) (i, false) fun h => e (congrArg Prod.fst h)
    dsimp only at h
    rw [ite_eq_right e, ite_eq_left rfl] at h; exact h
  let q := dot (fun k => share k (i, p)) fun k => share k (i, p)
  have columns : times (transpose fun k c => share k (i, c)) (fun k c => share k (i, c)) = scaled q still := funext fun c => funext fun d => by
    show dot (fun k => share k (i, c)) (fun k => share k (i, d)) = q * still c d
    by_cases e : c = d
    · subst e
      rw [show (still c c : Int) = 1 from ite_eq_left rfl, Int.mul_one]
      by_cases s : c = p
      · rw [s]
      · exact (inside c p s).2
    · rw [show (still c d : Int) = 0 from ite_eq_right fun h => e h, Int.mul_zero]; exact (inside c d e).1
  by_cases none : q = 0
  · -- nothing of cell i is read
    refine .inl fun w w' same => same_shares w w' fun (j, c) => ?_
    by_cases e : j = i
    · have own : dot (fun k => share k (i, c)) (fun k => share k (i, c)) = 0 := (congrFun (congrFun columns c) c).trans (by show q * _ = 0; rw [none, Int.zero_mul])
      exact .inl fun part => by rw [e]; exact (Int.mul_eq_zero.1 (eq_zero_of_total_eq_zero (fun k => OrderedFieldFacts.mul_self_nonneg _) own part)).elim id id
    · exact .inr (same (j, c) e)
  · refine .inr fun w w' same => same_shares w w' fun (j, c) => ?_
    by_cases e : j = i
    · exact .inr (by rw [e]; exact same c)
    · exact .inl fun part => eq_zero_of_dot_eq_zero_of_transpose_times none columns (fun d => between j e d c) part

end Room

/-! ## 2. The sine is felt, tick after tick -/

section Sine
variable {K : Type} [Lean.Grind.CommRing K]
open TwoMirrors

/-- How far each neighbour's hand stands to the side of this one, along all the first n directions, each with its weight squared. For hands of one length these are the sines of the gaps. -/
def sines (s : Nat → K) (o : Nat → Row C) : Nat → (C → K) → (C → K) → C → K
  | 0, _, _ => fun _ => 0
  | n + 1, f, g => fun j => sines s o n f g j + s n * s n * ((f j * g ((o n).back j) - g j * f ((o n).back j)) + (f j * g ((o n).next j) - g j * f ((o n).next j)))

theorem mul_pulls_sub_mul_pulls (s : Nat → K) (o : Nat → Row C) (f g : C → K) (j : C) : ∀ n, f j * pulls s o n g j - g j * pulls s o n f j = sines s o n f g j
  | 0 => by simp only [pulls, sines]; constructive_ring
  | n + 1 => by simp only [pulls, sines]; rw [← mul_pulls_sub_mul_pulls s o f g j n]; constructive_ring

/-- **The sine is felt, tick after tick.** Plain words: give each of a hand's two parts across parts of its own, and tick each as a strand ticks, in any number of directions. How far the hand turns in a tick is counted by the area it sweeps: its value now against its value next. At every tick that area is what it was before, plus the strengths times how far each neighbour's hand stands to the side. For hands of one length that is the sine of each gap. (Every tick grows both parts by the whole, so the area by its square.)

*Shape:* a planet's hand sweeps equal areas when nothing pulls sideways. Here each neighbour pulls sideways by the sine of its gap, and the swept area changes by just that. -/
theorem turning_changes_by_sines_tick_after_tick (c : K) (s : Nat → K) (o : Nat → Row C) (n : Nat) (any_order : Space o n) (first second : Corner n → C → K) (p : Corner n) (j : C) :
    let next := tick c s o n
    next first p j * next (next second) p j - next second p j * next (next first) p j = whole c s n * whole c s n * (first p j * next second p j - second p j * next first p j) + sines s o n (next first p) (next second p) j := by
  intro next
  rw [show next (next second) p j = _ from two_mirrors_tick c s o n any_order second p j, show next (next first) p j = _ from two_mirrors_tick c s o n any_order first p j, ← mul_pulls_sub_mul_pulls]
  constructive_ring

/-! ## 3. Arrows that add don't go on turning -/

/-- Where all cells show the same, it makes no difference to a mirror whether it reads the next cell or its own. -/
theorem mirror_eq_mirror_stay (c : K) (s : Nat → K) (o : Nat → Row C) : ∀ n (ψ : Corner n → C → K), (∀ p j k, ψ p j = ψ p k) → mirror c s o n ψ = mirror c s (stay C) n ψ
  | 0, _, _ => rfl
  | n + 1, ψ, alike => funext fun (b, p) => funext fun j => by
    cases b
    · show mirror c s o n (fun q => ψ (false, q)) p j + s n * ψ (true, p) ((o n).back j) = mirror c s (stay C) n (fun q => ψ (false, q)) p j + s n * ψ (true, p) j
      rw [mirror_eq_mirror_stay c s o n _ fun q => alike (false, q), alike (true, p) _ j]
    · show s n * ψ (false, p) ((o n).next j) - mirror c s o n (fun q => ψ (true, q)) p j = s n * ψ (false, p) j - mirror c s (stay C) n (fun q => ψ (true, q)) p j
      rw [mirror_eq_mirror_stay c s o n _ fun q => alike (true, q), alike (false, p) _ j]

/-- **With no gap a strand's hand stands still.** Plain words: let all cells show the same, whatever stands in their across parts. One tick of a strand, in any number of directions, then leaves every part as it was, but for the common growth. So an across part gives a hand no turn of its own. -/
theorem tick_of_cells_alike_stands_still (c : K) (s : Nat → K) (o : Nat → Row C) (n : Nat) (ψ : Corner n → C → K) (alike : ∀ p j k, ψ p j = ψ p k) (p : Corner n) (j : C) : tick c s o n ψ p j = whole c s n * ψ p j := by
  have still : Space (stay C) n := fun _ _ => ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have inside : ∀ n (ψ : Corner n → C → K), (∀ p j k, ψ p j = ψ p k) → ∀ p j k, mirror c s (stay C) n ψ p j = mirror c s (stay C) n ψ p k := fun n => by
    induction n with
    | zero => exact fun ψ alike p j k => congrArg (c * ·) (alike p j k)
    | succ n before =>
      intro ψ alike (b, p) j k
      cases b
      · show mirror c s (stay C) n (fun q => ψ (false, q)) p j + s n * ψ (true, p) j = mirror c s (stay C) n (fun q => ψ (false, q)) p k + s n * ψ (true, p) k
        rw [before _ (fun q => alike (false, q)) p j k, alike (true, p) j k]
      · show s n * ψ (false, p) j - mirror c s (stay C) n (fun q => ψ (true, q)) p j = s n * ψ (false, p) k - mirror c s (stay C) n (fun q => ψ (true, q)) p k
        rw [before _ (fun q => alike (true, q)) p j k, alike (false, p) j k]
  show mirror c s o n (mirror c s (stay C) n ψ) p j = _
  rw [mirror_eq_mirror_stay c s o n _ (inside n ψ alike), mirror_twice c s (stay C) n still]

end Sine

/-- A page where a clock showed one hand before, and it and all its neighbours show another now: no gap. -/
def noGap (before now : Bool → Int) : SinePullOnArrows.Reading ι × Bool → Int
  | (.before, part) => before part
  | (.now, part) => now part
  | (.beside _, part) => now part

/-- **Arrows that add don't go on turning.** Plain words: a clock with no gap to its neighbours should go on at the rate it had: at rest it stays, after a quarter turn it takes another. No step that reads the hands before and now, and hides its order from a far step that adds weighted pages, does that for every rate. Four rates are enough to show it: at rest, a quarter turn to either side, and a half turn.

*Shape:* all four start from one hand, pointing right. Half of *at rest* and half of the *half turn* add up to a page that says right before and nothing now. So do the two quarter turns, half and half. It is one page, so an adding step writes one answer. But the first two go on to point right, and the last two to point left. -/
theorem no_step_goes_on_turning_when_order_hidden_from_adding [Entries ι] [DecidableEq ι] {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) {f : (SinePullOnArrows.Reading ι × Bool → Int) → Bool → Int}
    (hidden : ∀ part, TradesWithFarRow weight fun w => f w part) :
    ¬ ∀ rate ∈ [handAlong false, handAlong true, undone (handAlong true), fun part => -1 * handAlong false part], f (noGap (fun part => 25 * handAlong false part) fun part => 5 * turned (handAlong false) rate part) = turned (turned (handAlong false) rate) rate := fun goes_on => by
  have line := fun w => ((trades_with_far_row_if_and_only_if_rest_and_shares apart first_counts second_counts _).1 (hidden false)).2 w
  have middle : ∀ u v x y : SinePullOnArrows.Reading ι × Bool → Int, (∀ i, u i + v i = x i + y i) → f u false + f v false = f x false + f y false := fun u v x y same => by
    have adds : ∀ u v, f u false + f v false = 2 * f (fun _ => 0) false + total fun i => (f (unit i) false - f (fun _ => 0) false) * (u i + v i) := fun u v => by
      rw [show (fun i => (f (unit i) false - f (fun _ => 0) false) * (u i + v i)) = fun i => (f (unit i) false - f (fun _ => 0) false) * u i + (f (unit i) false - f (fun _ => 0) false) * v i from funext fun i => Int.mul_add .., total_add, line u, line v]; constructive_ring
    rw [adds, adds, total_congr fun i => congrArg _ (same i)]
  have h := middle _ _ _ _ (fun (i, part) => show noGap (fun part => 25 * handAlong false part) (fun part => 5 * turned (handAlong false) (handAlong false) part) (i, part) + noGap (fun part => 25 * handAlong false part) (fun part => 5 * turned (handAlong false) (fun part => -1 * handAlong false part) part) (i, part) =
      noGap (fun part => 25 * handAlong false part) (fun part => 5 * turned (handAlong false) (handAlong true) part) (i, part) + noGap (fun part => 25 * handAlong false part) (fun part => 5 * turned (handAlong false) (undone (handAlong true)) part) (i, part) by
    cases i <;> cases part <;> rfl)
  rw [congrFun (goes_on _ (.head _)) false, congrFun (goes_on _ (.tail _ (.tail _ (.tail _ (.head _))))) false, congrFun (goes_on _ (.tail _ (.head _))) false, congrFun (goes_on _ (.tail _ (.tail _ (.head _)))) false] at h
  exact absurd h (by decide)

end ClocksWithAnAcrossPart
