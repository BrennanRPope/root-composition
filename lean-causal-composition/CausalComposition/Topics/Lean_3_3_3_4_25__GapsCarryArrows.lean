/-
  3.3.3.4.25 Gaps carry arrows: the link from clock readings to arrows, through a look
  ===================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_25__gaps-carry-arrows/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  1. What breaks. `gaps_of_one_table_total_zero`: gaps between the values of one table total nought round a ring. `look_leaves_arrow_of_no_table`: so no table of values gives the arrow that a look leaves in one cell. `ring_of_clocks_agrees_if_and_only_if_total_gap_zero`: the same number says whether a ring of clocks can be set to one time.
  2. No cleverer recipe. There are recipes from values (`recipeFromUndoneTick`), and `recipe_from_values_makes_proportional_totals`: any adding recipe from values now and before, however far it reaches, in any number of directions. `no_recipe_from_values_makes_both_looks`.
  3. What carries it. `every_arrow_is_one_motion_and_one_gap`; `arrow_of_ticked_readings`; `readings_carry_arrow_through_every_history`: a clock's motion and its gap to the neighbour, through any ticks and looks.
  4. The two halves. `trades_with_far_gap_if_and_only_if_rest_and_shares`: a far gap that ticks is a far step of 3.3.3.4.24 with weights 1, 1 and −1, so it leaves fixed shares and any rest. A far look asks one plain thing of a rule here, that it writes nought on a blank page. `adds_if_and_only_if_trades_with_far_row_and_look`: so the result of 3.3.3.4.24 with the rest set to nought is adding. `adds_if_and_only_if_trades_with_far_gap_and_look` is the case of the far gap.

  Two readings are put in here, and neither is adopted: a gap is a reading of its own (`Readings`), and each path has its own set of these clocks, which only looks reach (`lookReadings`).
-/
import CausalComposition.Topics.Lean_3_3_3_4_24__FarStepAndRest
import CausalComposition.Topics.Lean_3_3_3_4_26__TotalOfClocks
import FusedAlgebra.Topics.Lean_0_3_1__E

namespace GapsCarryArrows

open HiddenOrderForcesAdding AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine
open TwoMirrors hiding tick ticked
open FarStepAndRest TotalOfClocks
open CircleOp.E (rsum)

variable {C : Type}

/-! ## 1. What breaks at a look -/

/-- How far each cell's value is ahead of the one before it. -/
def gapOf (o : Row C) (value : C → Int) (j : C) : Int := value j - value (o.back j)

section Finite
variable [Entries C] [DecidableEq C]

/-- Moving every cell along by one changes no total. -/
theorem total_comp {f g : C → C} (undone : ∀ j, g (f j) = j) (moved_back : ∀ j, f (g j) = j) (w : C → Int) : (total fun j => w (f j)) = total w := by
  have column : ∀ i, (total fun j => unit (f j) i) = 1 := fun i => by
    refine (total_congr fun j => ?_).trans (total_unit (fun _ => (1 : Int)) (g i))
    show unit (f j) i = 1 * unit (g i) j
    rw [Int.one_mul]; unfold unit
    by_cases e : i = f j
    · rw [ite_eq_left e, ite_eq_left (by rw [e, undone])]
    · rw [ite_eq_right e, ite_eq_right fun same => e (by rw [same, moved_back])]
  calc (total fun j => w (f j)) = total fun j => total fun i => w i * unit (f j) i := total_congr fun j => (total_unit w (f j)).symm
    _ = total fun i => total fun j => w i * unit (f j) i := total_swap _
    _ = total w := total_congr fun i => by rw [total_times, column, Int.mul_one]

/-- **Gaps of one table total nought.** Plain words: go once round a ring of clocks and add up how far each is ahead of the one before. If every clock has one value, you come back to where you began. -/
theorem gaps_of_one_table_total_zero (o : Row C) (value : C → Int) : total (gapOf o value) = 0 := by
  have moved := total_comp o.home o.there value
  have split := total_add value fun j => -1 * value (o.back j)
  rw [total_times, moved] at split
  refine (total_congr fun j => ?_).trans (split.trans (by constructive_ring))
  show value j - value (o.back j) = _; constructive_ring

/-- **What no choice of zeros can remove.** Plain words: let every clock move its own zero. Each gap changes, and the total round the ring doesn't. -/
theorem total_gap_unchanged_by_own_zeros (o : Row C) (gap zero : C → Int) : (total fun j => gap j + gapOf o zero j) = total gap := by
  rw [total_add, gaps_of_one_table_total_zero, Int.add_zero]

/-- **A look leaves an arrow of no table.** Plain words: someone looks, and the thing that follows the path is here. Its arrow stays in this one cell. If it points across at all, no value for each clock gives it, whatever the values and however big the ring.
Shape: a staircase that closes on itself can't have just one step. -/
theorem look_leaves_arrow_of_no_table (o : Row C) {across : Int} (points : across ≠ 0) (here : C) : ¬ ∃ (scale : Int) (value : C → Int), ∀ j, off scale (value j) (value (o.back j)) = across * unit here j := fun ⟨scale, value, made⟩ => points <| by
  have left : (total fun j => scale * gapOf o value j) = 0 := by rw [total_times, gaps_of_one_table_total_zero, Int.mul_zero]
  have right : (total fun j => across * unit here j) = across := total_unit (fun _ => across) here
  exact right.symm.trans ((total_congr fun j => (made j).symm).trans left)

end Finite

/-! ### The same number for a ring of clocks -/

/-- A ring of n + 1 clocks. -/
def ring (n : Nat) : Row (Fin (n + 1)) where
  next i := if e : i.val < n then ⟨i.val + 1, Nat.succ_lt_succ e⟩ else ⟨0, Nat.succ_pos n⟩
  back i := if i.val = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  there i := Fin.ext (by
    by_cases e : i.val < n
    · simp only [dite_eq_left e]; rw [ite_eq_right (Nat.succ_ne_zero _)]; rfl
    · simp only [dite_eq_right e, ite_true]; exact Nat.le_antisymm (Nat.not_lt.1 e) (Nat.le_of_lt_succ i.isLt))
  home i := Fin.ext (by
    by_cases e : i.val = 0
    · simp only [ite_eq_left e, dite_eq_right (Nat.lt_irrefl n)]; exact e.symm
    · have pos := Nat.pos_of_ne_zero e
      simp only [ite_eq_right e]
      rw [dite_eq_left (show i.val - 1 < n from Nat.lt_of_lt_of_le (Nat.sub_lt pos (by decide)) (Nat.le_of_lt_succ i.isLt))]
      exact Nat.sub_add_cancel pos)

/-- A total over the first n cells, in the library's own running sum. -/
theorem total_eq_rsum (n : Nat) (gap : Nat → Int) : (total fun i : Fin n => gap i.val) = rsum gap n := by
  have below : ∀ m, m ≤ n → (total fun i : Fin n => if i.val < m then gap i.val else 0) = rsum gap m := fun m => by
    induction m with
    | zero => exact fun _ => (total_congr fun i => (ite_eq_right (Nat.not_lt_zero _)).trans (Int.zero_mul 0).symm).trans ((total_times 0 fun _ => 0).trans (Int.zero_mul _))
    | succ m ih =>
      intro within
      show _ = rsum gap m + gap m
      rw [← ih (Nat.le_of_succ_le within), ← total_unit (fun i : Fin n => gap i.val) ⟨m, within⟩, ← total_add]
      refine total_congr fun i => ?_
      show _ = _ + gap i.val * unit ⟨m, within⟩ i
      by_cases same : i = ⟨m, within⟩
      · rw [same, ite_eq_left (Nat.lt_succ_self m), ite_eq_right (Nat.lt_irrefl m), show unit _ _ = 1 from ite_eq_left rfl, Int.zero_add, Int.mul_one]
      · rw [show unit _ i = 0 from ite_eq_right same, Int.mul_zero, Int.add_zero]
        have differs : i.val ≠ m := fun e => same (Fin.ext e)
        by_cases less : i.val < m
        · rw [ite_eq_left less, ite_eq_left (Nat.lt_succ_of_lt less)]
        · rw [ite_eq_right less, ite_eq_right fun small => less (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) differs)]
  exact (total_congr fun i => (ite_eq_left i.isLt).symm).trans (below n (Nat.le_refl n))

/-- **When a ring of clocks can be set to one time.** Plain words: each clock says how far it is ahead of the one before it. There are times for all of them that fit exactly when those gaps total nought round the ring.
Shape: a staircase round a tower. It closes only if it doesn't climb. -/
theorem ring_of_clocks_agrees_if_and_only_if_total_gap_zero (n : Nat) (gap : Fin (n + 1) → Int) : (∃ value, ∀ j, gap j = gapOf (ring n) value j) ↔ total gap = 0 := by
  constructor
  · exact fun ⟨value, fits⟩ => (total_congr fits).trans (gaps_of_one_table_total_zero _ value)
  · intro closes
    let step : Nat → Int := fun i => if e : i < n + 1 then gap ⟨i, e⟩ else 0
    have closed : rsum step (n + 1) = 0 := by
      rw [← total_eq_rsum, ← closes]
      exact total_congr fun i => dite_eq_left i.isLt
    refine ⟨fun j => rsum step (j.val + 1), fun j => ?_⟩
    have here : step j.val = gap j := dite_eq_left j.isLt
    have climb : rsum step (j.val + 1) = rsum step j.val + gap j := congrArg (rsum step j.val + ·) here
    show _ = rsum step (j.val + 1) - rsum step ((if j.val = 0 then _ else _ : Fin (n + 1)).val + 1)
    by_cases e : j.val = 0
    · rw [ite_eq_left e, climb]
      show _ = rsum step j.val + gap j - rsum step (n + 1)
      rw [closed, e]; show _ = 0 + gap j - 0; constructive_ring
    · rw [ite_eq_right e, climb]
      show _ = rsum step j.val + gap j - rsum step (j.val - 1 + 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero e)]; constructive_ring

/-! ## 2. No cleverer recipe -/

section NoRecipe
variable [Entries C] [DecidableEq C]

/-- The links of a space, as strengths between any two cells: along each of the first n directions, the direction's weight squared to the cell before and to the cell after. -/
def strengthAlong (s : Nat → Int) (o : Nat → Row C) : Nat → C → C → Int
  | 0 => fun _ _ => 0
  | n + 1 => fun j i => strengthAlong s o n j i + s n * s n * (unit ((o n).back j) i + unit ((o n).next j) i)

/-- The pull along directions is the pull on those links. -/
theorem pulls_eq_pullOn (s : Nat → Int) (o : Nat → Row C) (w : C → Int) (j : C) : ∀ n, pulls s o n w j = pullOn (strengthAlong s o n) w j
  | 0 => ((total_congr fun _ => Int.zero_mul _).trans total_zero).symm
  | n + 1 => by
    have reads : ∀ k, (total fun i => unit k i * (w i - w j)) = w k - w j := fun k => (total_congr fun i => Int.mul_comm _ _).trans (total_unit (fun i => w i - w j) k)
    show pulls s o n w j + s n * s n * ((w ((o n).back j) - w j) + (w ((o n).next j) - w j)) = total fun i => (strengthAlong s o n j i + s n * s n * (unit ((o n).back j) i + unit ((o n).next j) i)) * (w i - w j)
    rw [pulls_eq_pullOn s o w j n, ← reads, ← reads ((o n).next j), ← total_add, ← total_times]
    show total _ + total _ = _
    rw [← total_add]; exact total_congr fun i => by constructive_ring

omit [Entries C] in
theorem strengthAlong_nonneg (s : Nat → Int) (o : Nat → Row C) (j i : C) : ∀ n, 0 ≤ strengthAlong s o n j i
  | 0 => Int.le_refl 0
  | n + 1 => by
    have one : ∀ k : C, 0 ≤ unit k i := fun k => by unfold unit; by_cases e : i = k <;> simp only [e, ite_true, ite_false] <;> decide
    exact Int.add_nonneg (strengthAlong_nonneg s o j i n) (Int.mul_nonneg (OrderedFieldFacts.mul_self_nonneg _) (Int.add_nonneg (one _) (one _)))

omit [Entries C] in
/-- A link pulls both its ends alike: next door this way is next door back. -/
theorem strengthAlong_comm (s : Nat → Int) (o : Nat → Row C) (j i : C) : ∀ n, strengthAlong s o n j i = strengthAlong s o n i j
  | 0 => rfl
  | n + 1 => by
    have turned : ∀ j i, unit ((o n).back j) i = unit ((o n).next i) j := fun j i => by
      unfold unit
      by_cases e : i = (o n).back j
      · rw [ite_eq_left e, ite_eq_left (by rw [e, (o n).home])]
      · rw [ite_eq_right e, ite_eq_right fun same => e (by rw [same, (o n).there])]
    show strengthAlong s o n j i + _ = strengthAlong s o n i j + _
    rw [strengthAlong_comm s o j i n, turned j i, turned i j, Int.add_comm (unit _ _)]

omit [Entries C] in
/-- Along a direction that pulls, a cell is linked to the next one. -/
theorem strengthAlong_next_pos (s : Nat → Int) (o : Nat → Row C) (j : C) : ∀ n i, i < n → s i ≠ 0 → 0 < strengthAlong s o n j ((o i).next j)
  | 0, _, small, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, i, small, pulling => by
    have one : ∀ k l : C, 0 ≤ unit k l := fun k l => by unfold unit; by_cases e : l = k <;> simp only [e, ite_true, ite_false] <;> decide
    by_cases e : i = n
    · subst e
      have square : 0 < s i * s i := Int.lt_iff_le_and_ne.2 ⟨OrderedFieldFacts.mul_self_nonneg _, fun h => pulling ((Int.mul_eq_zero.1 h.symm).elim id id)⟩
      refine Int.add_pos_of_nonneg_of_pos (strengthAlong_nonneg s o j _ i) (Int.mul_pos square (Int.add_pos_of_nonneg_of_pos (one _ _) ?_))
      rw [show unit ((o i).next j) ((o i).next j) = 1 from ite_eq_left rfl]; decide
    · exact Int.add_pos_of_pos_of_nonneg (strengthAlong_next_pos s o j n i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) e) pulling) (Int.mul_nonneg (OrderedFieldFacts.mul_self_nonneg _) (Int.add_nonneg (one _ _) (one _ _)))

/-- A mirror passes over to the totals. -/
theorem total_mirror (c : Int) (s : Nat → Int) (o : Nat → Row C) : ∀ n (ψ : Corner n → C → Int) p, total (mirror c s o n ψ p) = mirror c s (stay Unit) n (fun q _ => total (ψ q)) p ()
  | 0, ψ, p => total_times c (ψ p)
  | n + 1, ψ, (false, p) => by
    show (total fun j => mirror c s o n (fun q => ψ (false, q)) p j + s n * ψ (true, p) ((o n).back j)) = mirror c s (stay Unit) n (fun q _ => total (ψ (false, q))) p () + s n * total (ψ (true, p))
    rw [total_add, total_times, total_comp (o n).home (o n).there, total_mirror c s o n]
  | n + 1, ψ, (true, p) => by
    show (total fun j => s n * ψ (false, p) ((o n).next j) - mirror c s o n (fun q => ψ (true, q)) p j) = s n * total (ψ (false, p)) - mirror c s (stay Unit) n (fun q _ => total (ψ (true, q))) p ()
    rw [← total_mirror c s o n, ← total_comp (o n).there (o n).home (ψ (false, p)), ← total_times]
    refine Eq.trans (total_congr fun j => ?_) ((total_add (fun j => s n * ψ (false, p) ((o n).next j)) fun j => -1 * mirror c s o n (fun q => ψ (true, q)) p j).trans (by rw [total_times (-1)]; show _ + -1 * total (mirror c s o n (fun q => ψ (true, q)) p) = _; constructive_ring))
    show _ - _ = _ + -1 * _; constructive_ring

/-- **A tick keeps the total of every part of the arrows,** up to the scale that everything grows by. -/
theorem total_tick (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (ψ : Corner n → C → Int) (p : Corner n) : total (TwoMirrors.tick c s o n ψ p) = TwoMirrors.whole c s n * total (ψ p) := by
  show total (mirror c s o n (mirror c s (stay C) n ψ) p) = _
  rw [total_mirror, show (fun q (_ : Unit) => total (mirror c s (stay C) n ψ q)) = mirror c s (stay Unit) n (fun q _ => total (ψ q)) from funext fun q => funext fun _ => total_mirror c s (stay C) n ψ q]
  exact mirror_twice c s (stay Unit) n (still_space n) _ p ()

/-- One tick of a clock in every cell, by core result 2.11's pull along the first n directions (`two_mirrors_tick` for the strengths). -/
def ValuesTick (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (before now next : C → Int) : Prop :=
  ∀ j, TwoMirrors.whole c s n * next j = TwoMirrors.whole c s n * (2 * now j - before j) + pulls s o n now j

/-- A recipe that makes arrows from every clock's value before and now. It may read as far as it likes. It adds: two sets of readings together make the two arrows together. And it keeps step: ticking the clocks and then using it is using it and then turning the arrows. -/
structure RecipeFromValues (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) where
  makes : (C → Int) → (C → Int) → Corner n → C → Int
  adds : ∀ before now before' now' p j, makes (fun i => before i + before' i) (fun i => now i + now' i) p j = makes before now p j + makes before' now' p j
  in_step : ∀ before now next, ValuesTick c s o n before now next → ∀ p j, TwoMirrors.whole c s n * makes now next p j = TwoMirrors.tick c s o n (makes before now) p j

/-- One can walk from any cell to any other along directions that pull: what never changes on the way is the same everywhere. -/
def Joined (s : Nat → Int) (o : Nat → Row C) (n : Nat) : Prop := ∀ w : C → Int, (∀ i, i < n → s i ≠ 0 → ∀ j, w ((o i).next j) = w j) → ∀ j k, w j = w k

omit [Entries C] [DecidableEq C] in
theorem pulls_mul {K : Type} [Lean.Grind.CommRing K] (s : Nat → K) (o : Nat → Row C) (q : K) (w : C → K) (j : C) : ∀ n, pulls s o n (fun i => q * w i) j = q * pulls s o n w j
  | 0 => (Lean.Grind.Semiring.mul_zero q).symm
  | n + 1 => by simp only [pulls]; rw [pulls_mul s o q w j n]; constructive_ring

/-- One value per cell, put at the part p. -/
def atPart {n : Nat} (p : Corner n) (value : C → Int) : Corner n → C → Int := fun q i => unit p q * value i

omit [Entries C] [DecidableEq C] in
/-- **There are such recipes,** in any number of directions: the values now, less the values before with the tick undone. -/
def recipeFromUndoneTick (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (space : Space o n) (p : Corner n) : RecipeFromValues c s o n where
  makes before now := fun q j => TwoMirrors.whole c s n * atPart p now q j + -1 * mirror c s (stay C) n (mirror c s o n (atPart p before)) q j
  adds before now before' now' q j := by
    have split : ∀ v w : C → Int, atPart p (fun i => v i + w i) = fun r i => 1 * atPart p v r i + 1 * atPart p w r i := fun v w => funext fun r => funext fun i => by simp only [atPart]; constructive_ring
    rw [split, split, show mirror c s o n (fun r i => 1 * atPart p before r i + 1 * atPart p before' r i) = _ from funext fun r => funext fun i => mirror_adds c s o 1 1 n _ _ r i, mirror_adds]
    simp only [Int.one_mul]; constructive_ring
  in_step before now next tick q j := by
    let N := TwoMirrors.whole c s n
    have undone : mirror c s o n (mirror c s (stay C) n (mirror c s (stay C) n (mirror c s o n (atPart p before)))) q j = N * (N * atPart p before q j) := by
      rw [show mirror c s (stay C) n (mirror c s (stay C) n (mirror c s o n (atPart p before))) = fun r i => N * mirror c s o n (atPart p before) r i + 0 * mirror c s o n (atPart p before) r i from funext fun r => funext fun i => (mirror_twice c s (stay C) n (still_space n) _ r i).trans (by constructive_ring), mirror_adds, mirror_twice c s o n space]
      constructive_ring
    have meet := mirrors_meet c s o n (atPart p now) q j
    rw [spread_is_pull] at meet
    have pulled : pulls s o n (atPart p now q) j = unit p q * pulls s o n now j := pulls_mul s o (unit p q) now j n
    rw [pulled] at meet
    have right : TwoMirrors.tick c s o n (fun r i => N * atPart p now r i + -1 * mirror c s (stay C) n (mirror c s o n (atPart p before)) r i) q j = N * mirror c s o n (mirror c s (stay C) n (atPart p now)) q j - N * (N * atPart p before q j) := by
      show mirror c s o n (mirror c s (stay C) n _) q j = _
      rw [show mirror c s (stay C) n (fun r i => N * atPart p now r i + -1 * mirror c s (stay C) n (mirror c s o n (atPart p before)) r i) = _ from funext fun r => funext fun i => mirror_adds c s (stay C) N (-1) n _ _ r i, mirror_adds, undone]
      constructive_ring
    rw [right]
    have left := tick j
    show N * (N * (unit p q * next j) + -1 * mirror c s (stay C) n (mirror c s o n (atPart p now)) q j) = N * mirror c s o n (mirror c s (stay C) n (atPart p now)) q j - N * (N * (unit p q * before j))
    have both : mirror c s (stay C) n (mirror c s o n (atPart p now)) q j = 2 * N * (unit p q * now j) + unit p q * pulls s o n now j - mirror c s o n (mirror c s (stay C) n (atPart p now)) q j := by
      rw [show 2 * N * (unit p q * now j) + unit p q * pulls s o n now j = _ from meet.symm]; constructive_ring
    rw [both, show N * (unit p q * next j) = unit p q * (N * next j) by constructive_ring, left]
    constructive_ring

omit [Entries C] [DecidableEq C] in
/-- A ring of any size can be walked all the way round. -/
theorem ring_joined (n : Nat) {s : Nat → Int} (weight_nonzero : s 0 ≠ 0) : Joined s (fun _ => ring n) 1 := fun w same => by
  have from_start : ∀ i (small : i < n + 1), w ⟨i, small⟩ = w ⟨0, Nat.succ_pos n⟩ := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro small
      have step := same 0 (by decide) weight_nonzero ⟨i, Nat.lt_of_succ_lt small⟩
      rw [← ih (Nat.lt_of_succ_lt small), ← step]
      exact congrArg w (Fin.ext (by show _ = (if e : i < n then _ else _ : Fin (n + 1)).val; rw [dite_eq_left (Nat.lt_of_succ_lt_succ small)]))
  exact fun j k => (from_start j.val j.isLt).trans (from_start k.val k.isLt).symm

/-- **What every recipe is bound by.** Plain words: add up each part of the arrows over all cells. Whatever the recipe, these totals are fixed multiples of one number, how much all the clocks moved together. So all arrows made from values point, in total, along one line.
Shape: a tick keeps the arrows' totals. The only thing about the clocks' values that a tick keeps, and that adds, is their common motion.
Formally: there is one α(p) for each part with Σⱼ F(before, now)(p, j) = α(p)·Σⱼ(now j − before j). -/
theorem recipe_from_values_makes_proportional_totals {c : Int} {s : Nat → Int} {o : Nat → Row C} {n : Nat} (counts : 0 < TwoMirrors.whole c s n) (joined : Joined s o n) (start : C) (recipe : RecipeFromValues c s o n) :
    ∃ α : Corner n → Int, ∀ before now p, total (recipe.makes before now p) = α p * total fun j => now j - before j := by
  let N := TwoMirrors.whole c s n
  let seenTotal := fun before now p => total (recipe.makes before now p)
  have adding : ∀ b a b' a' p, seenTotal (fun i => b i + b' i) (fun i => a i + a' i) p = seenTotal b a p + seenTotal b' a' p := fun b a b' a' p =>
    (total_congr fun j => recipe.adds b a b' a' p j).trans (total_add _ _)
  have kept : ∀ before now next p, ValuesTick c s o n before now next → seenTotal now next p = seenTotal before now p := fun before now next p tick =>
    Int.eq_of_mul_eq_mul_left (Int.ne_of_gt counts) ((total_times _ _).symm.trans ((total_congr fun j => recipe.in_step before now next tick p j).trans (total_tick c s o n _ p)))
  -- the value now alone
  let alone := fun (p : Corner n) (w : C → Int) => seenTotal (fun _ => 0) w p
  have alone_adds : ∀ p, Adds fun (w : C → Int) (_ : Unit) => alone p w := fun p u v => funext fun _ => by
    have h := adding (fun _ => 0) u (fun _ => 0) v p
    simp only [Int.add_zero] at h; exact h
  have still_pull : ∀ j, pulls s o n (fun _ => 0) j = 0 := fun j => by
    have h := pulls_mul s o 0 (fun _ => 0) j n
    simp only [Int.zero_mul] at h; exact h
  have flipped : ∀ w p, seenTotal w (fun _ => 0) p = alone p fun i => -w i := fun w p =>
    (kept w (fun _ => 0) (fun i => -w i) p fun j => by rw [still_pull]; show _ * -w j = _ * (2 * 0 - w j) + 0; constructive_ring).symm
  have parted : ∀ b a p, seenTotal b a p = alone p a + alone p fun i => -b i := fun b a p => by
    rw [← flipped, Int.add_comm, ← adding]; simp only [Int.add_zero, Int.zero_add]
  have alone_nought : ∀ p, alone p (fun _ => 0) = 0 := fun p => by
    have h := congrFun (alone_adds p (fun _ => 0) fun _ => 0) ()
    simp only [Int.add_zero] at h; constructive_linarith
  -- a pull is never seen
  have pull_unseen : ∀ p w, alone p (pulls s o n w) = 0 := fun p w => by
    have tick : ValuesTick c s o n (fun i => N * w i) (fun i => N * w i) (fun i => N * w i + pulls s o n w i) := fun j => by
      rw [pulls_mul]; show N * (N * w j + pulls s o n w j) = N * (2 * (N * w j) - N * w j) + N * pulls s o n w j; constructive_ring
    have h := kept _ _ _ p tick
    rw [parted, parted] at h
    have split := congrFun (alone_adds p (fun i => N * w i) (pulls s o n w)) ()
    simp only at split
    rw [split] at h
    constructive_linarith
  -- so its weights are alike everywhere
  let weight := fun (p : Corner n) (j : C) => alone p (unit j)
  have weighed : ∀ p w, alone p w = total fun j => weight p j * w j := fun p w => adding_is_a_mix Entries.once Entries.all (alone_adds p) w ()
  have flat : ∀ p j k, weight p j = weight p k := fun p => by
    have h := (weighed p (pulls s o n (weight p))).symm.trans (pull_unseen p _)
    refine joined (weight p) fun i small pulling j => ?_
    exact eq_of_total_mul_pullOn_eq_zero (fun i j => strengthAlong_comm s o i j n) (fun i j => strengthAlong_nonneg s o i j n)
      ((total_congr fun j => by rw [pulls_eq_pullOn]).symm.trans h) j _ (Int.ne_of_gt (strengthAlong_next_pos s o j n i small pulling))
  refine ⟨fun p => weight p start, fun before now p => ?_⟩
  show seenTotal before now p = _
  have together := congrFun (alone_adds p now fun i => -before i) ()
  simp only at together
  rw [parted, ← together, weighed, ← total_times]
  exact total_congr fun j => by rw [flat p j start]; constructive_ring

/-- What a look leaves, if the thing that follows the path is found at the cell k. -/
def foundAt {n : Nat} (k : C) (ψ : Corner n → C → Int) : Corner n → C → Int := fun q i => ψ q i * unit k i

/-- **No recipe from values makes what every look leaves.** Plain words: the thing that follows a path stood here. One tick, then someone looks. It is found here still, or next door along one direction. Take any recipe that makes arrows from the clocks' values now and before, adds, and keeps step. It can't make both arrows, whatever the values and up to any size.
Shape: the arrow found next door points along, the one found here points partly across. The recipe has only one line to give.
Given: some stays (c ≠ 0), some goes (s n ≠ 0), and the world isn't so small that two steps lead back. -/
theorem no_recipe_from_values_makes_both_looks {c : Int} {s : Nat → Int} {o : Nat → Row C} {n : Nat} (counts : 0 < TwoMirrors.whole c s (n + 1)) (joined : Joined s o (n + 1)) (stays : c ≠ 0) (goes : s n ≠ 0)
    (p : Corner n) (j : C) (two_steps_away : (o n).next ((o n).next j) ≠ j) (beside : BesideOnly o (n + 1) n j ((o n).next j)) (apart : ∀ i, i < n → (o i).next j ≠ j ∧ (o i).back j ≠ j) (recipe : RecipeFromValues c s o (n + 1)) :
    let after := TwoMirrors.tick c s o (n + 1) (only (n := n + 1) (false, p) j)
    ¬ ((∃ before now q, q ≠ 0 ∧ ∀ r i, recipe.makes before now r i = q * foundAt j after r i) ∧ ∃ before now q, q ≠ 0 ∧ ∀ r i, recipe.makes before now r i = q * foundAt ((o n).next j) after r i) := by
  intro after ⟨⟨b₁, a₁, q₁, live₁, made₁⟩, b₂, a₂, q₂, live₂, made₂⟩
  let k := (o n).next j
  have ⟨α, line⟩ := recipe_from_values_makes_proportional_totals counts joined j recipe
  have read : ∀ i r (q : Int), (total fun x => q * foundAt i after r x) = q * after r i := fun i r q => (total_times q _).trans (congrArg (q * ·) (total_unit (after r) i))
  have h₁ : ∀ r, α r * _ = q₁ * after r j := fun r => (line b₁ a₁ r).symm.trans ((total_congr fun x => made₁ r x).trans (read j r q₁))
  have h₂ : ∀ r, α r * _ = q₂ * after r k := fun r => (line b₂ a₂ r).symm.trans ((total_congr fun x => made₂ r x).trans (read k r q₂))
  -- the first mirror stays in the cell
  let first := inside c s (n + 1) (false, p) j
  have first_away : ∀ q i, i ≠ j → first q i = 0 := fun q i away => inside_only c s (n + 1) (false, p) j q i away
  have first_out : ∀ q i, first (true, q) i = s n * only p j q i := fun q i => by
    show s n * (unit (false, p) (false, q) * unit j i) - mirror c s (stay C) n (fun r x => unit (false, p) (true, r) * unit j x) q i = _
    have none : ∀ r x, unit (false, p) (true, r) * unit j x = 0 := fun r x => by rw [show unit (false, p) (true, r) = 0 from ite_eq_right fun e => Bool.noConfusion (congrArg Prod.fst e), Int.zero_mul]
    rw [mirror_none c s (stay C) n _ i (fun r => none r i) (fun _ _ r => ⟨none r _, none r _⟩) q, Int.sub_zero, ← unit_pair false p (false, q)]
    show s n * (1 * unit p q * unit j i) = s n * (unit p q * unit j i); rw [Int.one_mul]
  -- found here: it points partly across
  have here_across : after (true, p) j ≠ 0 := by
    have value : after (true, p) j = - mirror c s o n (fun q => first (true, q)) p j := by
      show s n * first (false, p) ((o n).next j) - _ = _
      rw [show first (false, p) ((o n).next j) = 0 from first_away _ _ beside.1, Int.mul_zero, Int.zero_sub]; rfl
    have square := stay_square c s o n (fun q => first (true, q)) j (fun i small q => ⟨first_away _ _ (apart i small).1, first_away _ _ (apart i small).2⟩) p
    have full : first (true, p) j = s n := by
      rw [first_out]; show s n * (unit p p * unit j j) = s n
      rw [show unit p p = 1 from ite_eq_left rfl, show unit j j = 1 from ite_eq_left rfl]; constructive_ring
    intro gone
    rw [value] at gone
    rw [Int.neg_eq_zero.1 gone, full, Int.zero_mul] at square
    exact Int.mul_ne_zero (Int.mul_ne_zero stays stays) (Int.mul_ne_zero goes goes) square.symm
  -- found next door: it points along, and not across
  have far : ∀ b, mirror c s o n (fun q => first (b, q)) p k = 0 := fun b => mirror_none c s o n _ k (fun q => first_away _ _ beside.1) (fun i small q =>
    ⟨first_away _ _ (beside.2 i (Nat.lt_succ_of_lt small) (Nat.ne_of_lt small)).1, first_away _ _ (beside.2 i (Nat.lt_succ_of_lt small) (Nat.ne_of_lt small)).2⟩) p
  have there_along : after (false, p) k ≠ 0 := by
    have value : after (false, p) k = s n * s n := by
      show mirror c s o n (fun q => first (false, q)) p k + s n * first (true, p) ((o n).back ((o n).next j)) = _
      rw [far, (o n).there, first_out]; show 0 + s n * (s n * (unit p p * unit j j)) = _
      rw [show unit p p = 1 from ite_eq_left rfl, show unit j j = 1 from ite_eq_left rfl]; constructive_ring
    rw [value]; exact Int.mul_ne_zero goes goes
  have there_not_across : after (true, p) k = 0 := by
    show s n * first (false, p) ((o n).next k) - mirror c s o n (fun q => first (true, q)) p k = 0
    rw [far, show first (false, p) ((o n).next k) = 0 from first_away _ _ two_steps_away, Int.mul_zero, Int.sub_zero]
  have across := h₂ (true, p)
  rw [there_not_across, Int.mul_zero] at across
  cases Int.mul_eq_zero.1 across with
  | inl flat => exact Int.mul_ne_zero live₁ here_across ((h₁ (true, p)).symm.trans (by rw [flat, Int.zero_mul]))
  | inr quiet => exact Int.mul_ne_zero live₂ there_along ((h₂ (false, p)).symm.trans (by rw [quiet, Int.mul_zero]))

end NoRecipe

/-! ## 3. What carries the arrow -/

/-- What is read of a line of clocks: how each one moved, and its gap to the one before. The first reading enters here: a gap is a reading of its own, and need not come from two values. It is put in, and not adopted. -/
structure Readings (C : Type) where
  motion : C → Int
  gap : C → Int

/-- The arrow's two parts, from a cell's motion and gap: along is (a + b)·motion + a·gap, across is t·gap. With values for the clocks these are `ahead` and `off` (`arrowOf_readingsOf`). -/
def arrowOf (a b t : Int) (r : Readings C) : C × Bool → Int
  | (j, false) => (a + b) * r.motion j + a * r.gap j
  | (j, true) => t * r.gap j

/-- The readings of clocks that each have a value. -/
def readingsOf (o : Row C) (before now : C → Int) : Readings C := ⟨fun j => now j - before j, gapOf o before⟩

/-- One tick of the readings, grown by a + b. A gap changes by what one clock moved more than the other. A motion changes by core result 2.11's pull, which reads gaps and nothing else. -/
def tickReadings (o : Row C) (a b : Int) (r : Readings C) : Readings C :=
  let nextGap := fun j => r.gap j + (r.motion j - r.motion (o.back j))
  ⟨fun j => (a + b) * r.motion j + a * (nextGap (o.next j) - nextGap j), fun j => (a + b) * nextGap j⟩

/-- With a value for each clock, the arrow is the one of 3.3.3.4.17 and 3.3.3.4.19. -/
theorem arrowOf_readingsOf (o : Row C) (a b t : Int) (before now : C → Int) (j : C) :
    arrowOf a b t (readingsOf o before now) (j, false) = ahead a b (before j) (before (o.back j)) (now j) ∧ arrowOf a b t (readingsOf o before now) (j, true) = off t (before j) (before (o.back j)) :=
  ⟨by show (a + b) * (now j - before j) + a * (before j - before (o.back j)) = (a + b) * now j - (b * before j + a * before (o.back j)); constructive_ring, rfl⟩

/-- **The readings tick as the clocks do.** With a value for each clock, ticking by core result 2.11's pull is the tick of the readings. -/
theorem readings_tick_as_values (o : Row C) {a b : Int} {before now next : C → Int} (tick : LineTicks o a b before now next) (j : C) :
    (tickReadings o a b (readingsOf o before now)).motion j = (a + b) * (readingsOf o now next).motion j ∧ (tickReadings o a b (readingsOf o before now)).gap j = (a + b) * (readingsOf o now next).gap j := by
  constructor
  · show (a + b) * (now j - before j) + a * ((before (o.next j) - before (o.back (o.next j)) + (now (o.next j) - before (o.next j) - (now (o.back (o.next j)) - before (o.back (o.next j))))) - (before j - before (o.back j) + (now j - before j - (now (o.back j) - before (o.back j))))) = (a + b) * (next j - now j)
    rw [Int.mul_sub (a + b) (next j), tick j, o.there]; constructive_ring
  · show (a + b) * (before j - before (o.back j) + (now j - before j - (now (o.back j) - before (o.back j)))) = (a + b) * (now j - now (o.back j)); constructive_ring

section Carry
variable [Entries C] [DecidableEq C]

/-- **The arrow keeps step with the readings,** whether or not the gaps close. Plain words: tick the clocks and make the arrow, or make the arrow and turn it. The same comes out. -/
theorem arrow_of_ticked_readings (o : Row C) (k m : Int) (r : Readings C) : arrowOf (m * m) (k * k) (k * m) (tickReadings o (m * m) (k * k) r) = onArrows (lineTable o k m) (arrowOf (m * m) (k * k) (k * m) r) := funext fun (j, part) => by
  have turned := line_table_is_the_tick o k m (arrowOf (m * m) (k * k) (k * m) r) j
  cases part
  · rw [turned.1]; simp only [arrowOf, tickReadings]; rw [o.there]; constructive_ring
  · rw [turned.2]; simp only [arrowOf, tickReadings]; constructive_ring

/-- What a look leaves of the readings, if the thing that follows the path is found among the cells that say yes: nought everywhere else. Here the second reading enters: each path has its own set of these clocks, and only looks reach them. It is put in, and not adopted. -/
def lookReadings (kept : C → Bool) (r : Readings C) : Readings C := ⟨fun j => if kept j then r.motion j else 0, fun j => if kept j then r.gap j else 0⟩

omit [Entries C] [DecidableEq C] in
theorem arrowOf_lookReadings (a b t : Int) (kept : C → Bool) (r : Readings C) (x : C × Bool) : arrowOf a b t (lookReadings kept r) x = if kept x.1 then arrowOf a b t r x else 0 := by
  obtain ⟨j, part⟩ := x
  cases e : kept j <;> cases part <;> simp only [arrowOf, lookReadings, e, ite_true, Bool.false_eq_true, ite_false, Int.mul_zero, Int.add_zero]

omit [Entries C] [DecidableEq C] in
/-- **Every arrow is one motion and one gap.** Plain words: whatever the arrow's two parts are in each cell, some motion and some gap make it, up to one scale for all; and no two do. Nothing has to close. -/
theorem every_arrow_is_one_motion_and_one_gap {a b t : Int} (counts : a + b ≠ 0) (size_nonzero : t ≠ 0) (arrow : C × Bool → Int) :
    (∃ r : Readings C, ∀ x, arrowOf a b t r x = (a + b) * t * arrow x) ∧ ∀ r q : Readings C, arrowOf a b t r = arrowOf a b t q → r = q := by
  refine ⟨⟨⟨fun j => t * arrow (j, false) - a * arrow (j, true), fun j => (a + b) * arrow (j, true)⟩, fun (j, part) => by cases part <;> (simp only [arrowOf]; constructive_ring)⟩, fun r q same => ?_⟩
  have gaps : r.gap = q.gap := funext fun j => Int.eq_of_mul_eq_mul_left size_nonzero (congrFun same (j, true))
  have motions : r.motion = q.motion := funext fun j => by
    have along : (a + b) * r.motion j + a * r.gap j = (a + b) * q.motion j + a * q.gap j := congrFun same (j, false)
    rw [gaps] at along
    exact Int.eq_of_mul_eq_mul_left counts (by constructive_linarith)
  cases r; cases q; cases gaps; cases motions; rfl

/-- What can happen to a thing that follows a path on a ring: a tick, or a look that finds it among some cells. -/
inductive Event (C : Type)
  | tick
  | look (kept : C → Bool)

/-- The event as a step of the log. -/
def Event.step (o : Row C) {k m : Int} (some : 0 < m * m + k * k) : Event C → WhyOnlyTheRecord.Step (OnRing C)
  | .tick => .turn (lineTable o k m) _ (line_turns o some)
  | .look kept => .read ⟨Bool⟩ (fun x => kept x.1) true

/-- The event as it befalls the readings. -/
def Event.onReadings (o : Row C) (a b : Int) : Readings C → Event C → Readings C
  | r, .tick => tickReadings o a b r
  | r, .look kept => lookReadings kept r

/-- **The link holds through every look.** Plain words: start with the readings that make the path's arrow. Let the clocks tick and let anyone look, as often as they like and in any order. The readings still make the arrow that the log has written.
Shape: the staircase may be left climbing, and that is no trouble when each step is a reading of its own. -/
theorem readings_carry_arrow_through_every_history (o : Row C) {k m : Int} (some : 0 < m * m + k * k) (scale : Int) : ∀ (history : List (Event C)) (l : Log (OnRing C)) (r : Readings C), (∀ x, arrowOf (m * m) (k * k) (k * m) r x = scale * l.record x) →
    ∀ x, arrowOf (m * m) (k * k) (k * m) (history.foldl (Event.onReadings o (m * m) (k * k)) r) x = scale * (Log.andThen l (history.map (Event.step o some))).record x
  | [], _, _, begins => begins
  | .tick :: rest, l, r, begins => readings_carry_arrow_through_every_history o some scale rest (l.turn _ _ (line_turns o some)) (tickReadings o (m * m) (k * k) r) fun x => by
    rw [arrow_of_ticked_readings, show arrowOf (m * m) (k * k) (k * m) r = fun y => scale * l.record y from funext begins]
    refine (total_congr fun y => ?_).trans (total_times scale fun y => lineTable o k m x y * l.record y)
    show _ * (scale * l.record y) = _; constructive_ring
  | .look kept :: rest, l, r, begins => readings_carry_arrow_through_every_history o some scale rest (l.read ⟨Bool⟩ (fun x => kept x.1) true) (lookReadings kept r) fun x => by
    rw [arrowOf_lookReadings, begins]
    show _ = scale * if kept x.1 = true then l.record x else 0
    by_cases e : kept x.1 = true
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e, Int.mul_zero]

/-- **Ticks keep the climb, only a look changes it.** The gaps' total round the ring grows by the scale a + b that everything grows by, and by nothing else. -/
theorem ticks_keep_total_gap (o : Row C) (a b : Int) (r : Readings C) : total (tickReadings o a b r).gap = (a + b) * total r.gap :=
  (total_times (a + b) _).trans (congrArg _ (total_gap_unchanged_by_own_zeros o r.gap r.motion))

end Carry

/-! ## 4. What a look means for the two halves -/

variable {ι : Type}

/-- A rule here trades places with a far gap's tick. Far away the new gap is the old one, plus one clock's motion, less the other's. Do that to the pages first, or use the rule on each page first: the same is written. -/
def TradesWithFarGap (f : (ι → Int) → Int) : Prop := ∀ gap ahead behind : ι → Int, f (fun i => gap i + (ahead i - behind i)) = f gap + (f ahead - f behind)

/-- A rule here trades places with a far look. A far look keeps a page or wipes it. Trading places with a far look comes to one plain condition, that the rule writes nought on a blank page. -/
def TradesWithFarLook (f : (ι → Int) → Int) : Prop := ∀ (kept : Bool) (page : ι → Int), f (fun i => if kept then page i else 0) = if kept then f page else 0

/-- How much of each page a far gap takes when it ticks: the old gap once (0), one clock's motion once (1), and the other's taken away once (2). -/
def farGapWeights : Fin 3 → Int
  | 0 => 1
  | 1 => 1
  | 2 => -1

/-- **A far gap is one of the far steps of 3.3.3.4.24,** with weights 1, 1 and −1. They total one. -/
theorem trades_with_far_gap_if_and_only_if_trades_with_far_row (f : (ι → Int) → Int) : TradesWithFarGap f ↔ TradesWithFarRow farGapWeights f := by
  have three : ∀ g : Fin 3 → Int, (total fun a => farGapWeights a * g a) = g 0 + (g 1 - g 2) := fun g => by show 1 * g 0 + (1 * g 1 + (-1 * g 2 + 0)) = _; constructive_ring
  constructor
  · intro trades T
    rw [show (fun i => total fun a => farGapWeights a * T a i) = fun i => T 0 i + (T 1 i - T 2 i) from funext fun i => three fun a => T a i, three fun a => f (T a)]
    exact trades _ _ _
  · intro trades gap ahead behind
    let T : Fin 3 → ι → Int := fun | 0 => gap | 1 => ahead | 2 => behind
    have h := trades T
    rw [show (fun i => total fun a => farGapWeights a * T a i) = fun i => T 0 i + (T 1 i - T 2 i) from funext fun i => three fun a => T a i, three fun a => f (T a)] at h
    exact h

/-- **A far gap that ticks leaves shares, and perhaps a rest.** Plain words: if nobody can tell whether a far gap ticked before or after, the rule here is a rest plus fixed shares of what it reads, and any rest will do. This is the one result of 3.3.3.4.24 at the weights of a gap's own bookkeeping: 1, 1 and −1 make one whole.
Formally: f trades with the far gap exactly when f w = f 0 + Σᵢ (f eᵢ − f 0)·wᵢ, with eᵢ the unit pages. -/
theorem trades_with_far_gap_if_and_only_if_rest_and_shares [Entries ι] [DecidableEq ι] (f : (ι → Int) → Int) :
    TradesWithFarGap f ↔ ∀ w, f w = f (fun _ => 0) + total fun i => (f (unit i) - f fun _ => 0) * w i := by
  have whole : (total farGapWeights - 1) * f (fun _ => 0) = 0 := Int.zero_mul _
  exact (trades_with_far_gap_if_and_only_if_trades_with_far_row f).trans <|
    (trades_with_far_row_if_and_only_if_rest_and_shares (a := 0) (b := 1) (by decide) (by decide) (by decide) f).trans ⟨And.right, fun line => ⟨whole, line⟩⟩

/-- **With a far look the rest is nought, so the rule adds.** Plain words: let a far step add up weighted pages, at least two of them for something, and let someone far away look. If neither shows here in the order of things, the rule here adds, with no rest. The look's part is one condition, that a blank page gets nought: this is `adds_of_trades_with_far_row` of 3.3.3.4.24 with the rest set to nought. And every rule that adds hides both.
Shape: the look pins the sheet to nought on a blank page.
Formally: with weight a, weight b ≠ 0 and a ≠ b, f trades with the far step and the far look exactly when f(u + v) = f u + f v. -/
theorem adds_if_and_only_if_trades_with_far_row_and_look {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) (f : (ι → Int) → Int) :
    (TradesWithFarRow weight f ∧ TradesWithFarLook f) ↔ Adds fun (w : ι → Int) (_ : Unit) => f w := by
  constructor
  · intro ⟨trades, looks⟩ u v
    have wiped : f (fun _ => 0) = 0 := looks false fun _ => 0
    have adds := adds_of_trades_with_far_row apart first_counts second_counts trades u v
    simp only [wiped, Int.sub_zero] at adds; exact adds
  · intro adds
    refine ⟨fun T => congrFun (congrFun (adding_trades_places adds α Unit Entries.list (fun _ c => weight c) T) ()) (), fun kept page => ?_⟩
    cases kept
    · have h := congrFun (adds (fun _ => 0) fun _ => 0) ()
      simp only [Int.add_zero] at h
      show f (fun _ => 0) = 0; constructive_linarith
    · rfl

/-- **Hidden from a far gap that ticks and from a far look, a rule adds.** Plain words: this is what a rule for arrows does, and no far step that adds two pages had to be put in. -/
theorem adds_if_and_only_if_trades_with_far_gap_and_look (f : (ι → Int) → Int) : (TradesWithFarGap f ∧ TradesWithFarLook f) ↔ Adds fun (w : ι → Int) (_ : Unit) => f w := by
  rw [trades_with_far_gap_if_and_only_if_trades_with_far_row]
  exact adds_if_and_only_if_trades_with_far_row_and_look (weight := farGapWeights) (a := 0) (b := 1) (by decide) (by decide) (by decide) f

end GapsCarryArrows
