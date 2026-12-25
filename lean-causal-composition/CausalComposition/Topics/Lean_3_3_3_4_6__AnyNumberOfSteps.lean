/-
  3.3.3.4.6 Any number of adding steps, one table
  ===============================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_6__any-number-of-steps/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Any number of strands share one table: a whole number for each way of choosing one entry on every strand. A step sits on one strand and applies to it a rule that adds.
  1. `adding_is_a_mix`: on finitely many entries, a rule that adds is a whole-number matrix.
  2. `steps_on_two_strands_swap`: two such steps on different strands trade places. It is 3.3.3.4.5's `adding_trades_places`, with the other strand's entries as the far branches.
  3. `any_legal_order_one_table`: any number of steps, in any legal write order, give one table. 3.3.3.4.1's `legal_orders_agree` carries 2 to the whole log.

  Known: 2 is the textbook fact that operators on different factors commute. The joint table is put in. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_5__HiddenOrderForcesAdding

namespace AnyNumberOfSteps

open WriteOrder HiddenOrderForcesAdding

variable {P ι κ E : Type} [DecidableEq P] [DecidableEq ι]

/-! ## The shared table and a step on one strand -/

/-- The joint table of the strands P, each with entries ι: one whole number for each way x of choosing an entry on every strand. -/
abbrev Joint (P ι : Type) := (P → ι) → Int

/-- The choice x with strand p's entry changed to i. -/
def put (p : P) (i : ι) (x : P → ι) : P → ι := fun q => if q = p then i else x q

/-- **A step on strand p:** the other strands' entries say which branch we are on, and the rule f is applied to each branch by itself. -/
def stepOn (p : P) (f : (ι → Int) → ι → Int) (T : Joint P ι) : Joint P ι := fun x => f (fun i => T (put p i x)) (x p)

/-! ## 1. A rule that adds is a matrix -/

/-- The arrow with 1 at entry b and 0 elsewhere. -/
def unit (b i : ι) : Int := if i = b then 1 else 0

/-- Weighing the unit arrows by w's entries gives w back. -/
theorem units_give_back (w : ι → Int) (i : ι) : ∀ entries : List ι, entries.Nodup → (entries.map fun b => w b * unit b i).sum = if i ∈ entries then w i else 0
  | [], _ => rfl
  | b :: bs, once => by
    obtain ⟨nb, once⟩ := List.nodup_cons.1 once
    rw [List.map_cons, List.sum_cons, units_give_back w i bs once]
    unfold unit
    by_cases e : i = b
    · rw [ite_eq_left e, ite_eq_right (by rw [e]; exact nb), ite_eq_left (by rw [e]; exact List.mem_cons_self ..), e]; constructive_ring
    · rw [ite_eq_right e, Int.mul_zero, Int.zero_add]
      by_cases m : i ∈ bs
      · rw [ite_eq_left m, ite_eq_left (List.mem_cons_of_mem _ m)]
      · rw [ite_eq_right m, ite_eq_right fun h => (List.mem_cons.1 h).elim e m]

/-- **A rule that adds is a whole-number matrix,** when the entries can be listed. Its columns are what it does to the unit arrows. -/
theorem adding_is_a_mix {entries : List ι} (once : entries.Nodup) (all : ∀ i, i ∈ entries) {g : (ι → Int) → κ → Int} (adds : Adds g) (w : ι → Int) (j : κ) :
    g w j = (entries.map fun b => g (unit b) j * w b).sum := by
  have whole : mix entries (fun (_ : Unit) b => w b) unit () = w := funext fun i => (units_give_back w i entries once).trans (ite_eq_left (all i))
  have := congrFun (congrFun (adding_trades_places adds ι Unit entries (fun _ b => w b) unit) ()) j
  rw [whole] at this
  exact this.trans (congrArg List.sum (List.map_congr_left fun b _ => Int.mul_comm ..))

/-! ## 2. Two strands -/

omit [DecidableEq ι] in
theorem put_put {p q : P} (h : p ≠ q) (i b : ι) (x : P → ι) : put q b (put p i x) = put p i (put q b x) := funext fun r => by
  unfold put
  by_cases e : r = q
  · rw [ite_eq_left e, ite_eq_right fun e' => h (e'.symm.trans e), ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]

omit [DecidableEq ι] in
theorem put_elsewhere {p q : P} (h : q ≠ p) (i : ι) (x : P → ι) : put p i x q = x q := ite_eq_right h

/-- **Adding steps on two different strands trade places.** Shape: one works along the rows of the table and the other along its columns.
To the rule on p, the step on q is a far matrix that mixes its branches, and a rule that adds doesn't notice that. -/
theorem steps_on_two_strands_swap {entries : List ι} (once : entries.Nodup) (all : ∀ i, i ∈ entries) {p q : P} (h : p ≠ q) {f g : (ι → Int) → ι → Int} (hf : Adds f) (hg : Adds g) (T : Joint P ι) :
    stepOn p f (stepOn q g T) = stepOn q g (stepOn p f T) := funext fun x => by
  have far : (fun i => g (fun b => T (put q b (put p i x))) (put p i x q)) = mix entries (fun (_ : Unit) b => g (unit b) (x q)) (fun b i => T (put p i (put q b x))) () := funext fun i => by
    rw [put_elsewhere h.symm, adding_is_a_mix once all hg]
    exact congrArg List.sum (List.map_congr_left fun b _ => by rw [put_put h])
  show f (fun i => g (fun b => T (put q b (put p i x))) (put p i x q)) (x p) = g (fun b => f (fun i => T (put p i (put q b x))) (put q b x p)) (x q)
  rw [far, congrFun (congrFun (adding_trades_places hf ι Unit entries _ _) ()) (x p), adding_is_a_mix once all hg]
  exact congrArg List.sum (List.map_congr_left fun b _ => by rw [put_elsewhere h])

/-! ## 3. The whole log -/

/-- The table after the steps of the list l, written one after another: step e sits on strand `at_ e` and applies `rule e`. -/
def written (at_ : E → P) (rule : E → (ι → Int) → ι → Int) (T : Joint P ι) (l : List E) : Joint P ι := l.foldl (fun T e => stepOn (at_ e) (rule e) T) T

/-- **Any number of adding steps, one table.**
Plain words: many far-apart writers share one ledger, and each applies steps that add to their own strand. However the steps are shuffled, as long as causes still come before effects, the finished ledger is the same, signs and all.
Shape: a net of events hanging on parallel strands; any way of reading it from the bottom up ends in the same picture.
Formal: let every `rule e` add, let the entries be listed, and let `before` relate any two different events on one strand one way round or the other. Then two legal write orders of the same events give equal tables, from any table T. -/
theorem any_legal_order_one_table {entries : List ι} (once : entries.Nodup) (all : ∀ i, i ∈ entries) {before : E → E → Prop} {at_ : E → P} {rule : E → (ι → Int) → ι → Int} (adds : ∀ e, Adds (rule e))
    (own : ∀ d e, at_ d = at_ e → d = e ∨ before d e ∨ before e d) (T : Joint P ι) {l l' : List E} (legal : Legal before l) (legal' : Legal before l') (same : l.Perm l') :
    written at_ rule T l = written at_ rule T l' := by
  refine legal_orders_agree (table := written at_ rule T) (fun a d e z free free' => ?_) l l' [] legal legal' same
  unfold written
  rw [List.foldl_append, List.foldl_append]
  refine congrArg (z.foldl _) ?_
  by_cases h : at_ e = at_ d
  · rcases own e d h with r | r | r
    · rw [r]
    · exact absurd r free'
    · exact absurd r free
  · exact steps_on_two_strands_swap once all h (adds e) (adds d) _

end AnyNumberOfSteps
