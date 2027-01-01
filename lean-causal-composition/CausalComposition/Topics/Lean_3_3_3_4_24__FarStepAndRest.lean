/-
  3.3.3.4.24 One result under the pull: a far step leaves shares and a rest
  ==========================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_24__far-step-and-rest/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. Since
  Dec 29, 2026 core result 2.11 rests on part 2, with the named reading *a hidden order*, and core result 2.16 is part 3, with *a far step that adds* put in by hand as well (any true mix of two pages since Dec 31, 2026), and *any two pages can share a table* for longer pages (docs/AXIOMS.md).

  1. The one result. `trades_with_far_row_if_and_only_if_rest_and_shares`: far away, a step adds up some pages of a shared table, each with its weight, at least two of the weights not nought. A rule here trades places with it exactly when the rule is a rest plus fixed shares of what it reads, and (total weight − 1) · rest = 0. So the shares never depend on the far step, and the rest stays only where the weights total one.
  2. The readings half. A clock that coasts takes twice now and leaves off before: weights 2 and −1, total one (`tick_hides_order_if_and_only_if_pull_trades_with_coasting`). So its pull is a rest plus shares of the gaps (`pull_is_rest_and_gaps_when_order_hidden`, on every dial), and `checker_gap_when_order_hidden` is the line axiom 3c's floor reads. `step_hides_order_if_and_only_if_tick_of_rest_and_gaps`: on every dial, own zero, own motion and a hidden order are all it takes.
  3. The arrows half. A far step that is a true mix, two weights that count and don't total one, leaves nothing at rest: `order_hidden_from_true_mix_if_and_only_if_shares`, with each number read with its sign, and `step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_from_true_mix_and_squares_kept` with squares kept. Two far pages added have weights 1 and 1, total two; there sizes are enough (`order_hidden_if_and_only_if_shares`). `step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_and_squares_kept`: with squares kept as well, the columns of that table stand at right angles and are equally long. `mirrors_hide_order`: the step of 3.3.3.4.20 is one of them.
  4. The far adding needn't be put in. `shares_without_rest_when_trades_with_far_mirror`: it is enough that the far path takes the mirror inside its cell, the first half of the clocks' tick on arrows (3.3.3.4.20). (By hand, not proved here: the whole tick, with its growth divided out, has weights that total one, so by itself it would let a rest stay.) `step_is_table_of_orthogonal_columns_of_equal_length_when_trades_with_far_mirror_and_squares_kept`: with squares kept, the columns stand at right angles and are equally long, with no adding put in.
  5. The two zeros. `keeps_own_zero_if_and_only_if_shares_total_zero`: moving every entry alike changes nothing exactly when the shares total nought, so only gaps are read.

  Known: weighted sums that a rule keeps force a straight line (Aczél 1966). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_20__TwoMirrors
import CausalComposition.Topics.Lean_3_3_3_4_21__HiddenOrderGivesThePull

namespace FarStepAndRest

open HiddenOrderForcesAdding HiddenOrderGivesThePull OwnZeroTick
open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts
open HandsOnALine (Row)
open TwoMirrors hiding tick

variable {ι κ α X C : Type}

/-! ## 1. The one result -/

/-- **The rule trades places with one far step.** Plain words: the far step adds up the pages of a table, so much of each. Apply the rule to the sum, or apply it to every page and then add up, and the same is written. Formally: f(Σₐ weight a · T a) = Σₐ weight a · f(T a), for every table T. -/
def TradesWithFarRow [Entries α] (weight : α → Int) (f : (ι → Int) → Int) : Prop := ∀ T : α → ι → Int, f (fun i => total fun a => weight a * T a i) = total fun a => weight a * f (T a)

/-- **What one far step forces.** Plain words: take the rule's rest off, and it adds. Shape: put u on one page, v on another and nothing on the rest; then stretch the picture by both weights, and one far step reaches the stretched sum, so its corners move together. Formally: if weight a and weight b aren't nought, a ≠ b, then h = f − f 0 has h(u + v) = h u + h v. -/
theorem adds_of_trades_with_far_row [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) {f : (ι → Int) → Int} (trades : TradesWithFarRow weight f) :
    Adds fun (w : ι → Int) (_ : Unit) => f w - f fun _ => 0 := by
  -- the rest, seen through the far step: nothing on every page
  have rest : f (fun _ => 0) = total weight * f fun _ => 0 := by
    have h := trades fun _ _ => 0
    have none : (total fun c : α => weight c * 0) = 0 := (total_congr fun _ => Int.mul_zero _).trans ((total_times 0 fun _ => 0).trans (Int.zero_mul _))
    rw [show (fun _ : ι => total fun c : α => weight c * 0) = fun _ => 0 from funext fun _ => none] at h
    refine h.trans ((total_congr fun c => Int.mul_comm _ _).trans ((total_times _ weight).trans (Int.mul_comm _ _)))
  -- u on page a, v on page b, nothing elsewhere
  have two (u v : ι → Int) : f (fun i => weight a * u i + weight b * v i) = f (fun _ => 0) + (weight a * (f u - f fun _ => 0) + weight b * (f v - f fun _ => 0)) := by
    have h := trades fun c i => unit a c * u i + unit b c * v i
    have page (c : α) : f (fun i => unit a c * u i + unit b c * v i) = f (fun _ => 0) + (unit a c * (f u - f fun _ => 0) + unit b c * (f v - f fun _ => 0)) := by
      by_cases ca : c = a
      · have cb : c ≠ b := fun e => apart (ca.symm.trans e)
        rw [show unit a c = 1 from ite_eq_left ca, show unit b c = 0 from ite_eq_right cb]
        rw [show (fun i => 1 * u i + 0 * v i) = u from funext fun i => by constructive_ring]; constructive_ring
      · by_cases cb : c = b
        · rw [show unit a c = 0 from ite_eq_right ca, show unit b c = 1 from ite_eq_left cb]
          rw [show (fun i => 0 * u i + 1 * v i) = v from funext fun i => by constructive_ring]; constructive_ring
        · rw [show unit a c = 0 from ite_eq_right ca, show unit b c = 0 from ite_eq_right cb]
          rw [show (fun i => 0 * u i + 0 * v i) = fun _ => 0 from funext fun i => by constructive_ring]; constructive_ring
    have pick (x y : Int) : (total fun c => weight c * (unit a c * x + unit b c * y)) = weight a * x + weight b * y := by
      have e : (total fun c => weight c * (unit a c * x + unit b c * y)) = (total fun c => x * (weight c * unit a c)) + total fun c => y * (weight c * unit b c) := by
        rw [← total_add]; exact total_congr fun c => by constructive_ring
      rw [e, total_times, total_times, total_unit, total_unit]; constructive_ring
    rw [show (fun i => total fun c => weight c * (unit a c * u i + unit b c * v i)) = fun i => weight a * u i + weight b * v i from funext fun i => pick (u i) (v i)] at h
    rw [h]
    simp only [page, Int.mul_add (weight _) (f fun _ => 0)]
    rw [total_add, pick, show (total fun c => weight c * f fun _ => 0) = f fun _ => 0 from (total_congr fun c => Int.mul_comm _ _).trans ((total_times _ weight).trans ((Int.mul_comm _ _).trans rest.symm))]
  have none (m : Int) : (fun _ : ι => m * 0) = fun _ => 0 := funext fun _ => Int.mul_zero m
  have first (u : ι → Int) : f (fun i => weight a * u i) = f (fun _ => 0) + weight a * (f u - f fun _ => 0) := by
    have h := two u fun _ => 0; simp only [Int.mul_zero, Int.add_zero, Int.sub_self] at h; exact h
  have second (v : ι → Int) : f (fun i => weight b * v i) = f (fun _ => 0) + weight b * (f v - f fun _ => 0) := by
    have h := two (fun _ => 0) v; simp only [Int.mul_zero, Int.zero_add, Int.sub_self] at h; exact h
  intro u v; funext _
  have together := two (fun i => weight b * u i) fun i => weight a * v i
  have whole := (first fun i => weight b * (u i + v i)).trans (congrArg (fun t => f (fun _ => 0) + weight a * (t - f fun _ => 0)) (second fun i => u i + v i))
  rw [show (fun i => weight a * (weight b * u i) + weight b * (weight a * v i)) = fun i => weight a * (weight b * (u i + v i)) from funext fun i => by constructive_ring, whole, second u, first v] at together
  refine Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero first_counts second_counts) ?_
  show weight a * weight b * (f (fun i => u i + v i) - f fun _ => 0) = weight a * weight b * ((f u - f fun _ => 0) + (f v - f fun _ => 0))
  refine Int.sub_eq_zero.1 (Eq.trans ?_ (Int.sub_eq_zero.2 together))
  constructive_ring

/-- **One far step, and what it forces.** Plain words: far away, a step adds up pages of a shared table, each with its weight, and at least two of the weights count. A rule here trades places with it exactly when the rule is a rest plus fixed shares of what it reads, and the rest is nought unless the weights make one whole. Shape: the rule is a flat sheet over what it reads. The far step is a balance; only if its weights make one whole does it leave a sheet that sits off zero where it is. Formally: with weight a, weight b ≠ 0 and a ≠ b, f(Σ weight·T) = Σ weight·f(T) for every table T exactly when (Σ weight − 1)·f 0 = 0 and f w = f 0 + Σᵢ (f eᵢ − f 0)·wᵢ, with eᵢ the unit arrows. -/
theorem trades_with_far_row_if_and_only_if_rest_and_shares [Entries α] [DecidableEq α] [Entries ι] [DecidableEq ι] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) (f : (ι → Int) → Int) :
    TradesWithFarRow weight f ↔ (total weight - 1) * f (fun _ => 0) = 0 ∧ ∀ w, f w = f (fun _ => 0) + total fun i => (f (unit i) - f fun _ => 0) * w i := by
  constructor
  · intro trades
    have rest := trades fun _ _ => 0
    rw [show (fun _ : ι => total fun c : α => weight c * 0) = fun _ => 0 from funext fun _ => (total_congr fun _ => Int.mul_zero _).trans ((total_times 0 fun _ => 0).trans (Int.zero_mul _)),
      (total_congr fun c => Int.mul_comm _ _).trans (total_times (f fun _ => 0) weight)] at rest
    refine ⟨by constructive_linarith, fun w => ?_⟩
    have mixed : f w - f (fun _ => 0) = total fun i => (f (unit i) - f fun _ => 0) * w i := adding_is_a_mix (Entries.once (A := ι)) Entries.all (adds_of_trades_with_far_row apart first_counts second_counts trades) w ()
    constructive_linarith
  · intro ⟨balance, line⟩ T
    generalize f (fun _ => 0) = z at *
    have shares : (total fun i => (f (unit i) - z) * total fun c => weight c * T c i) = total fun c => weight c * total fun i => (f (unit i) - z) * T c i := by
      rw [total_congr fun i => (total_times (f (unit i) - z) _).symm, total_swap]
      exact total_congr fun c => (total_congr fun i => by constructive_ring).trans (total_times (weight c) _)
    rw [line, shares, total_congr fun c => show weight c * f (T c) = z * weight c + weight c * total fun i => (f (unit i) - z) * T c i by rw [line (T c)]; constructive_ring, total_add, total_times]
    constructive_linarith

/-- **A true mix leaves no rest.** Plain words: where the weights don't make one whole, a rule that trades places with the far step takes fixed shares of what it reads, and nothing is left at rest. Shape: the flat sheet goes through zero. Formally: with weight a, weight b ≠ 0, a ≠ b and Σ weight ≠ 1, f trades places with the far step exactly when f w = Σᵢ f eᵢ · wᵢ. -/
theorem trades_with_far_row_if_and_only_if_shares [Entries α] [DecidableEq α] [Entries ι] [DecidableEq ι] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) (not_one_whole : total weight ≠ 1) (f : (ι → Int) → Int) :
    TradesWithFarRow weight f ↔ ∀ w, f w = total fun i => f (unit i) * w i := by
  refine (trades_with_far_row_if_and_only_if_rest_and_shares apart first_counts second_counts f).trans ⟨fun ⟨balance, line⟩ w => ?_, fun line => ?_⟩
  · have none : f (fun _ => 0) = 0 := (Int.mul_eq_zero.1 balance).resolve_left fun whole => not_one_whole (Int.sub_eq_zero.1 whole)
    have := line w
    simpa only [none, Int.zero_add, Int.sub_zero] using this
  · have none : f (fun _ => 0) = 0 := by rw [line]; simp only [Int.mul_zero]; exact (total_times 0 fun _ => 0).trans (Int.zero_mul _)
    refine ⟨by rw [none, Int.mul_zero], fun w => ?_⟩
    simp only [none, Int.zero_add, Int.sub_zero]; exact line w

/-- Two pages, added up. -/
theorem total_two (g : Bool → Int) : total g = g false + g true := by show g false + (g true + 0) = _; rw [Int.add_zero]

/-! ## 2. The readings half: a far clock that coasts, weights 2 and −1 -/

/-- **A clock that coasts,** as a far step on two pages: twice the page now (false), less the page before (true). -/
def coastingWeights : Bool → Int
  | false => 2
  | true => -1

/-- The pull as a rule on its two gaps, left (false) and right (true), counted in steps. -/
def pullOnGaps (D : StepCoords X) (P : X → X → X → X) (gap : Bool → Int) : Int := pullInSteps D P (gap false, gap true)

/-- A tick whose pull, in steps, is a rest plus fixed shares of the two gaps hides its order. -/
theorem hidesItsOrder_tick_of_pullInSteps_eq_add {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) {q n m : Int} (line : ∀ d d', pullInSteps D P (d, d') = q + (n * d + m * d')) : HidesItsOrder (tick D P) := fun T => by
  refine D.ext ?_
  simp only [toSteps_tick zero, line]
  constructive_ring

/-- **The readings half.** Plain words: a clock's tick, used here and far away, hides which end ticked first exactly when its pull trades places with a far clock that coasts from u to z and on to 2z − u. Those weights total one, so a rest may stay. Formally: the tick hides its order exactly when the pull on the gaps trades places with weights 2 and −1. -/
theorem tick_hides_order_if_and_only_if_pull_trades_with_coasting {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    HidesItsOrder (tick D P) ↔ TradesWithFarRow coastingWeights (pullOnGaps D P) := by
  constructor
  · intro hidden T
    have h := coasting_gives_midpoints zero hidden (T true false) (T true true) (T false false) (T false true)
    simp only [total_two, coastingWeights]
    show pullInSteps D P (2 * T false false + -1 * T true false, 2 * T false true + -1 * T true true) = 2 * pullInSteps D P (T false false, T false true) + -1 * pullInSteps D P (T true false, T true true)
    rw [show 2 * T false false + -1 * T true false = 2 * T false false - T true false by constructive_ring, show 2 * T false true + -1 * T true true = 2 * T false true - T true true by constructive_ring]
    constructive_linarith
  · intro trades
    have line := ((trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) (by decide) (by decide) _).1 trades).2
    refine hidesItsOrder_tick_of_pullInSteps_eq_add zero (q := pullInSteps D P (0, 0)) (n := pullInSteps D P (1, 0) - pullInSteps D P (0, 0)) (m := pullInSteps D P (0, 1) - pullInSteps D P (0, 0)) fun d d' => ?_
    have h := line fun side => if side then d' else d
    rw [total_two] at h; exact h

/-- **The form of a pull, on every dial.** Plain words: when a clock's tick hides its order, its pull is its rest met with a value built from the two gaps. This is core result 2.11's conclusion, drawn here from the one far step. Formally: for a pull with its own zero whose tick hides its order, P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r), with t = n·left + m·right, n and m what one step of gap adds on each side. -/
theorem pull_is_rest_and_gaps_when_order_hidden {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (hidden : HidesItsOrder (tick D P)) (x l r : X) :
    P x l r = D.op (P D.zero D.zero D.zero) ((Built.mix (pullInSteps D P (1, 0) - pullInSteps D P (0, 0)) (pullInSteps D P (0, 1) - pullInSteps D P (0, 0))).evalOn D (D.op (D.undo x) l) (D.op (D.undo x) r)) := by
  have line := ((trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) (by decide) (by decide) _).1 ((tick_hides_order_if_and_only_if_pull_trades_with_coasting zero).1 hidden)).2 fun side => D.toSteps (D.op (D.undo x) (if side then r else l))
  rw [total_two] at line
  have line : pullInSteps D P (D.toSteps (D.op (D.undo x) l), D.toSteps (D.op (D.undo x) r)) = pullInSteps D P (0, 0) + ((pullInSteps D P (1, 0) - pullInSteps D P (0, 0)) * D.toSteps (D.op (D.undo x) l) + (pullInSteps D P (0, 1) - pullInSteps D P (0, 0)) * D.toSteps (D.op (D.undo x) r)) := line
  refine D.ext ?_
  have at_zero : D.toSteps (P x l r) = pullInSteps D P (D.toSteps (D.op (D.undo x) l), D.toSteps (D.op (D.undo x) r)) := by
    rw [pullInSteps, D.of_to, D.of_to, ← zero (D.undo x) x l r]
    rw [show D.op (D.undo x) x = D.zero from D.ext (by simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring)]
  rw [at_zero, line, D.to_op (P D.zero D.zero D.zero), Built.evalOn_steps, Built.mix_eval]; rfl

/-- **What the readings half carries.** Neighbors that alternate keep alternating, and their gap moves by gap′ = (2 − 4n)·gap − gap before, with n the pull's strength; the rest drops out. This is the line that the floor's bound on the strength starts from (4.4.29.32.1.4; the bound itself isn't drawn from the hidden order here), with the hidden order in place of the sentence that a pull sends no signal. -/
theorem checker_gap_when_order_hidden {P : Int → Int → Int → Int} (zero : KeepsOwnZero P) (hidden : HidesItsOrder (tick intSteps P)) (even : ∀ x l r, P x l r = P x r l) (now before other other_before : Int) :
    (2 * now - before + P now other other) - (2 * other - other_before + P other now now) = (2 - 4 * (P 0 1 0 - P 0 0 0)) * (now - other) - (before - other_before) := by
  have line (x l r : Int) : P x l r = P 0 0 0 + ((P 0 1 0 - P 0 0 0) * (-x + l) + (P 0 0 1 - P 0 0 0) * (-x + r)) := by
    have h := pull_is_rest_and_gaps_when_order_hidden (D := intSteps) zero hidden x l r
    have h : P x l r = P 0 0 0 + (Built.mix (P 0 1 0 - P 0 0 0) (P 0 0 1 - P 0 0 0)).evalOn intSteps (-x + l) (-x + r) := h
    have e := Built.evalOn_steps intSteps (-x + l) (-x + r) (Built.mix (P 0 1 0 - P 0 0 0) (P 0 0 1 - P 0 0 0))
    have e : (Built.mix (P 0 1 0 - P 0 0 0) (P 0 0 1 - P 0 0 0)).evalOn intSteps (-x + l) (-x + r) = (Built.mix (P 0 1 0 - P 0 0 0) (P 0 0 1 - P 0 0 0)).eval (-x + l) (-x + r) := e
    rw [h, e, Built.mix_eval]
  rw [line now, line other, even 0 0 1]; constructive_ring

/-- **Own zero, own motion and a hidden order are all it takes, on every dial.** Plain words: take any step that says the same wherever a frame's zero sits and however the frame drifts (axioms 2b and 2c). It hides its order exactly when it is a clock that goes on as it went, moved by its rest and by whole-number shares of the two gaps. So "goes on as it went" isn't a condition of its own. Formally: for N with `KeepsZeroAndMotion`, `HidesItsOrder N` ⇔ N is the tick of a pull P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r) with t a built value. -/
theorem step_hides_order_if_and_only_if_tick_of_rest_and_gaps {D : StepCoords X} {N : X → X → X → X → X} (keeps : KeepsZeroAndMotion D N) :
    HidesItsOrder (fun w : Read → X => N (w .before) (w .now) (w .left) (w .right)) ↔
      ∃ P, KeepsZero D P ∧ (∃ t : Built, ∀ x l r, P x l r = D.op (P D.zero D.zero D.zero) (t.evalOn D (D.op (D.undo x) l) (D.op (D.undo x) r))) ∧ ∀ w : Read → X, N (w .before) (w .now) (w .left) (w .right) = tick D P w := by
  have ⟨P, zero, is_tick⟩ := (step_keeps_zero_and_motion_if_and_only_if_tick_of_pull D N).1 keeps
  constructor
  · intro hidden
    rw [show (fun w : Read → X => N (w .before) (w .now) (w .left) (w .right)) = tick D P from funext is_tick] at hidden
    exact ⟨P, zero, ⟨_, pull_is_rest_and_gaps_when_order_hidden zero hidden⟩, is_tick⟩
  · intro ⟨P', zero', built, is_tick'⟩
    rw [show (fun w : Read → X => N (w .before) (w .now) (w .left) (w .right)) = tick D P' from funext is_tick']
    have ⟨t, built⟩ := built
    refine hidesItsOrder_tick_of_pullInSteps_eq_add zero' (q := D.toSteps (P' D.zero D.zero D.zero)) (n := t.count.1) (m := t.count.2) fun d d' => ?_
    rw [pullInSteps, built, D.to_op, Built.evalOn_steps, built_linear]
    simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring

/-! ## 3. The arrows half: a far step that is a true mix -/

/-- A rule that takes fixed shares adds. -/
theorem adds_of_shares [Entries ι] [DecidableEq ι] {f : (ι → Int) → κ → Int} (shares : ∀ w j, f w j = total fun i => f (unit i) j * w i) : Adds f := fun u v => funext fun j => by
  rw [shares, shares u, shares v, ← total_add]; exact total_congr fun i => by constructive_ring

/-- **A hidden order is trading places.** Plain words: far away, two pages are replaced by two weighted sums of them, and each number can be read with its sign. The table never shows which came first exactly when each entry the rule writes trades places with each of the two sums. No condition on the weights. Formally: `OrderHiddenFrom M` holds exactly when, on each row of M and each entry j, f(Σ M·T) j = Σ M·f(T) j for every table T. -/
theorem order_hidden_from_far_step_if_and_only_if_trades_with_each_row {ρ : Type} {M : Bool → Bool → Int} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_number : ∀ x y, r x = r y → x = y)
    (f : (ι → Int) → κ → Int) : OrderHiddenFrom M before r f ↔ ∀ row j, TradesWithFarRow (M row) fun w => f w j := by
  constructor
  · intro hidden row j T
    have same := reading_shows_number _ _ (readings_equal_in_both_orders_when_order_hidden here_not_before_there there_not_before_here hidden T row j)
    exact same
  · intro trades T l l' p p' legal legal'
    have places : ∀ T : Bool → ι → Int, (fun row => f (mix [false, true] M T row)) = mix [false, true] M fun page => f (T page) := fun T => funext fun row => funext fun j => trades row j T
    exact congrArg (seen r) (trading_places_hides places before T legal legal' (p.trans p'.symm))

/-- **The arrows half: a true mix is enough.** Plain words: far away, a step adds up two pages of arrows, so much of each. Neither amount is nought, and together they don't make one whole. If the table never shows whether that or the rule here came first, each new entry is a sum of fixed shares of the entries read, and nothing is left at rest; the other way round too. Shape: the far step pulls the flat sheet through zero.
Formally: let one row of M have M row 0, M row 1 ≠ 0 and M row 0 + M row 1 ≠ 1, and let the reading tell any two numbers apart. Then `OrderHiddenFrom M` holds exactly when f w j = Σᵢ (f eᵢ j)·wᵢ. What the other row does is free. -/
theorem order_hidden_from_true_mix_if_and_only_if_shares [Entries ι] [DecidableEq ι] {ρ : Type} {M : Bool → Bool → Int} {row : Bool} (first_counts : M row false ≠ 0) (second_counts : M row true ≠ 0) (not_one_whole : M row false + M row true ≠ 1)
    {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_number : ∀ x y, r x = r y → x = y)
    (f : (ι → Int) → κ → Int) : OrderHiddenFrom M before r f ↔ ∀ w j, f w j = total fun i => f (unit i) j * w i := by
  refine (order_hidden_from_far_step_if_and_only_if_trades_with_each_row here_not_before_there there_not_before_here reading_shows_number f).trans ⟨fun trades w j => ?_, fun shares any_row j T => ?_⟩
  · exact (trades_with_far_row_if_and_only_if_shares (weight := M row) (a := false) (b := true) (by decide) first_counts second_counts (by rw [total_two]; exact not_one_whole) fun w => f w j).1 (trades row j) w
  · exact congrFun (congrFun (adding_trades_places (adds_of_shares shares) Bool Bool [false, true] M T) any_row) j

/-! ### The sum and the difference: weights 1 and 1, where sizes are enough -/

/-- Two pages added, as a far step. -/
def addingWeights : Bool → Int := fun _ => 1

/-- A step hides its order from two far pages added and subtracted exactly when each entry it writes trades places with the adding. -/
theorem order_hidden_if_and_only_if_trades_with_adding {ρ : Type} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_size : ∀ x y, r x = r y → x * x = y * y)
    (f : (ι → Int) → κ → Int) : OrderHidden before r f ↔ ∀ j, TradesWithFarRow addingWeights fun w => f w j := by
  refine (hidden_order_forces_adding here_not_before_there there_not_before_here reading_shows_size f).1.trans ⟨fun adds j T => ?_, fun trades u v => funext fun j => ?_⟩
  · have := congrFun (adds (T false) (T true)) j; simpa only [total_two, addingWeights, Int.one_mul] using this
  · have := trades j fun page => if page then v else u
    simp only [total_two, addingWeights, Int.one_mul] at this; exact this

/-- **The arrows half against the sum and the difference.** Plain words: far away, two pages of a record are added and subtracted. If no reading of the sizes ever shows whether that or the rule came first, each new entry is a sum of fixed shares of the entries read, and nothing is left at rest. Formally: `OrderHidden` holds exactly when f w j = Σᵢ (f eᵢ j)·wᵢ. The weights 1 and 1 total two. -/
theorem order_hidden_if_and_only_if_shares [Entries ι] [DecidableEq ι] {ρ : Type} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_size : ∀ x y, r x = r y → x * x = y * y)
    (f : (ι → Int) → κ → Int) : OrderHidden before r f ↔ ∀ w j, f w j = total fun i => f (unit i) j * w i := by
  have shares (j : κ) := trades_with_far_row_if_and_only_if_shares (weight := addingWeights) (a := false) (b := true) (by decide) (by decide) (by decide) (by decide) fun w : ι → Int => f w j
  exact (order_hidden_if_and_only_if_trades_with_adding here_not_before_there there_not_before_here reading_shows_size f).trans
    ⟨fun trades w j => (shares j).1 (trades j) w, fun line j => (shares j).2 fun w => line w j⟩

/-! ### With squares kept as well -/

/-- A table of fixed shares that keeps the sum of the squares, up to one scale q, has columns that stand at right angles and are equally long: Mᵀ·M = q·1. Shape: the unit arrows go to arrows square to each other, all of one length. -/
theorem transpose_times_eq_scaled_still_of_squares [Entries ι] [DecidableEq ι] [Entries κ] {f : (ι → Int) → κ → Int} (line : ∀ w j, f w j = total fun i => f (unit i) j * w i) {q : Int} (squares : ∀ w, (total fun j => f w j * f w j) = q * total fun i => w i * w i) :
    times (transpose fun (j : κ) (i : ι) => f (unit i) j) (fun j i => f (unit i) j) = scaled q still := by
  refine funext fun a => funext fun c => ?_
  have adds (j : κ) : f (fun i => unit a i + unit c i) j = f (unit a) j + f (unit c) j := congrFun (adds_of_shares line (unit a) (unit c)) j
  -- the square of a sum, summed: once over what the step writes and once over what it reads
  have open_square {A : Type} [Entries A] (u v : A → Int) : (total fun i => (u i + v i) * (u i + v i)) = (total fun i => u i * u i) + (total fun i => v i * v i) + 2 * total fun i => u i * v i := by
    rw [← total_times, ← total_add, ← total_add]; exact total_congr fun i => by constructive_ring
  have both := squares fun i => unit a i + unit c i
  simp only [adds] at both
  rw [open_square, open_square, squares, squares] at both
  have cross : (total fun i => unit a i * unit c i) = unit a c := total_unit (unit a) c
  rw [cross] at both
  show (total fun j => f (unit a) j * f (unit c) j) = q * unit c a
  rw [unit_comm c a]
  constructive_linarith

/-- **What the arrows half gives quantum theory: columns at right angles, equally long.** Plain words: if nobody can tell whether a step here or a far true mix of two pages came first, and the step keeps the sum of the squares up to one scale, then it is a table of fixed shares whose columns stand at right angles and are equally long. Shape: the unit arrows go to arrows as long as each other, square to each other. Formally: with one row of M a true mix and N j i = f eᵢ j, f w j = Σᵢ N j i · wᵢ and Nᵀ·N = q·1. -/
theorem step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_from_true_mix_and_squares_kept [Entries ι] [DecidableEq ι] [Entries κ] {ρ : Type} {M : Bool → Bool → Int} {row : Bool} (first_counts : M row false ≠ 0) (second_counts : M row true ≠ 0) (not_one_whole : M row false + M row true ≠ 1)
    {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_number : ∀ x y, r x = r y → x = y)
    {f : (ι → Int) → κ → Int} (hidden : OrderHiddenFrom M before r f) {q : Int} (squares : ∀ w, (total fun j => f w j * f w j) = q * total fun i => w i * w i) :
    let N : Tab κ ι := fun j i => f (unit i) j
    (∀ w j, f w j = total fun i => N j i * w i) ∧ times (transpose N) N = scaled q still := by
  intro N
  have line := (order_hidden_from_true_mix_if_and_only_if_shares first_counts second_counts not_one_whole here_not_before_there there_not_before_here reading_shows_number f).1 hidden
  exact ⟨line, transpose_times_eq_scaled_still_of_squares line squares⟩

/-- **The same against the sum and the difference, where sizes are enough.** Plain words: if nobody can tell whether a step here or a far adding step came first, and the step keeps the sum of the squares up to one scale, then it is a table of fixed shares whose columns stand at right angles and are equally long. Shape: the unit arrows go to arrows as long as each other, square to each other. Formally: with M j i = f eᵢ j, f w j = Σᵢ M j i · wᵢ and Mᵀ·M = q·1. -/
theorem step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_and_squares_kept [Entries ι] [DecidableEq ι] [Entries κ] {ρ : Type} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_size : ∀ x y, r x = r y → x * x = y * y)
    {f : (ι → Int) → κ → Int} (hidden : OrderHidden before r f) {q : Int} (squares : ∀ w, (total fun j => f w j * f w j) = q * total fun i => w i * w i) :
    let M : Tab κ ι := fun j i => f (unit i) j
    (∀ w j, f w j = total fun i => M j i * w i) ∧ times (transpose M) M = scaled q still := by
  intro M
  have line := (order_hidden_if_and_only_if_shares here_not_before_there there_not_before_here reading_shows_size f).1 hidden
  exact ⟨line, transpose_times_eq_scaled_still_of_squares line squares⟩

/-- **The step of 3.3.3.4.20 hides its order.** Plain words: the step of a path's arrow made by two mirrors, in any number of directions, can be taken before or after a far adding step, and no size shows which. -/
theorem mirrors_hide_order {ρ : Type} (before : Step → Step → Prop) (r : Int → ρ) (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) :
    OrderHidden before r fun (w : Corner n × C → Int) (x : Corner n × C) => TwoMirrors.tick c s o n (fun p j => w (p, j)) x.1 x.2 := by
  have adds : Adds fun (w : Corner n × C → Int) (x : Corner n × C) => TwoMirrors.tick c s o n (fun p j => w (p, j)) x.1 x.2 := fun u v => funext fun x => by
    have inner := mirror_adds c s (stay C) 1 1 n (fun p j => u (p, j)) fun p j => v (p, j)
    have outer := mirror_adds c s o 1 1 n (mirror c s (stay C) n fun p j => u (p, j)) (mirror c s (stay C) n fun p j => v (p, j)) x.1 x.2
    simp only [Int.one_mul] at inner outer
    show mirror c s o n (mirror c s (stay C) n fun p j => u (p, j) + v (p, j)) x.1 x.2 = _
    rw [show (mirror c s (stay C) n fun p j => u (p, j) + v (p, j)) = _ from funext fun p => funext fun j => inner p j]; exact outer
  exact fun T l l' p p' legal legal' => congrArg (seen r) (trading_places_hides (adding_trades_places adds _ _ _ _) before T legal legal' (p.trans p'.symm))

/-! ## 4. Half a tick on the far path is enough -/

/-- **The far adding needn't be put in.** Plain words: let the far path take the mirror inside its cell, the first half of the clocks' tick on arrows (3.3.3.4.20), where some of each part stays and some is passed on. A rule here that trades places with it is a sum of fixed shares, with nothing left at rest. Shape: the mirror writes c·u + s·v and s·u − c·v. For a rest to stay, both rows would have to make one whole, and then nothing would stay in place. Formally: for c, s ≠ 0, if f trades places with `mirror c s` along one direction, then f w = Σᵢ (f eᵢ)·wᵢ. -/
theorem shares_without_rest_when_trades_with_far_mirror [Entries ι] [DecidableEq ι] {c : Int} {s : Nat → Int} (stays : c ≠ 0) (passes : s 0 ≠ 0) {f : (ι → Int) → Int}
    (trades : ∀ (T : TwoMirrors.Corner 1 → ι → Int) p, f (mirror c s (stay ι) 1 T p) = mirror c s (stay Unit) 1 (fun q _ => f (T q)) p ()) (w : ι → Int) : f w = total fun i => f (unit i) * w i := by
  have upper : TradesWithFarRow (fun page : Bool => if page then s 0 else c) f := fun T => by
    have h := trades (fun q => T q.1) (false, ())
    simp only [total_two]; exact h
  have lower : TradesWithFarRow (fun page : Bool => if page then -c else s 0) f := fun T => by
    have h := trades (fun q => T q.1) (true, ())
    have minus (x y : Int) : x - c * y = x + -c * y := by constructive_ring
    simp only [total_two, Bool.false_eq_true, ite_false, ite_true, ← minus]; exact h
  have ⟨one, line⟩ := (trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) stays passes f).1 upper
  have ⟨other, _⟩ := (trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) passes (fun e => stays (Int.neg_eq_zero.1 e)) f).1 lower
  simp only [total_two, Bool.false_eq_true, ite_false, ite_true] at one other
  have none : f (fun _ => 0) = 0 := by
    have double : c * (2 * f fun _ => 0) = 0 := by
      have e : c * (2 * f fun _ => 0) = (c + s 0 - 1) * f (fun _ => 0) - (s 0 + -c - 1) * f fun _ => 0 := by constructive_ring
      rw [e, one, other, Int.sub_self]
    have := (Int.mul_eq_zero.1 double).resolve_left stays
    exact (Int.mul_eq_zero.1 this).resolve_left (by decide)
  have := line w
  simpa only [none, Int.zero_add, Int.sub_zero] using this

/-- **A step beside a far mirror has columns at right angles, equally long, with no adding put in.** Plain words: a step on a path's arrow keeps the sum of the squares up to one scale. Far away another path takes one mirror, half a tick, and the same is written in either order. Then the step is a table of fixed shares whose columns stand at right angles and are equally long. Shape: the unit arrows go to arrows as long as each other, square to each other. Nothing here was told to add. Formally: with M j i = f eᵢ j and c, s ≠ 0, f w j = Σᵢ M j i · wᵢ and Mᵀ·M = q·1. -/
theorem step_is_table_of_orthogonal_columns_of_equal_length_when_trades_with_far_mirror_and_squares_kept [Entries ι] [DecidableEq ι] [Entries κ] {c : Int} {s : Nat → Int} (stays : c ≠ 0) (passes : s 0 ≠ 0) {f : (ι → Int) → κ → Int}
    (trades : ∀ (T : TwoMirrors.Corner 1 → ι → Int) p j, f (mirror c s (stay ι) 1 T p) j = mirror c s (stay κ) 1 (fun q => f (T q)) p j) {q : Int} (squares : ∀ w, (total fun j => f w j * f w j) = q * total fun i => w i * w i) :
    let M : Tab κ ι := fun j i => f (unit i) j
    (∀ w j, f w j = total fun i => M j i * w i) ∧ times (transpose M) M = scaled q still := by
  intro M
  have line : ∀ w j, f w j = total fun i => f (unit i) j * w i := fun w j =>
    shares_without_rest_when_trades_with_far_mirror stays passes (f := fun w => f w j) (fun T p => (trades T p j).trans (by obtain ⟨_ | _, _⟩ := p <;> rfl)) w
  exact ⟨line, transpose_times_eq_scaled_still_of_squares line squares⟩

/-! ## 5. The two zeros -/

/-- **Own zero says that only gaps are read.** Plain words: of a rest plus shares, moving every entry alike changes nothing exactly when the shares total nought. So own zero settles the shares and leaves the rest alone; adding far pages settles the rest and leaves the shares alone. -/
theorem keeps_own_zero_if_and_only_if_shares_total_zero [Entries ι] {f : (ι → Int) → Int} {rest : Int} {share : ι → Int} (line : ∀ w, f w = rest + total fun i => share i * w i) :
    (∀ c w, f (fun i => c + w i) = f w) ↔ total share = 0 := by
  have moved (c : Int) (w : ι → Int) : f (fun i => c + w i) = f w + c * total share := by
    rw [line, line w, ← total_times]
    have : (total fun i => share i * (c + w i)) = (total fun i => c * share i) + total fun i => share i * w i := by
      rw [← total_add]; exact total_congr fun i => by constructive_ring
    rw [this]; constructive_ring
  constructor
  · intro keeps
    have := (moved 1 fun _ => 0).symm.trans (keeps 1 fun _ => 0); constructive_linarith
  · intro none c w; rw [moved, none, Int.mul_zero, Int.add_zero]

end FarStepAndRest
