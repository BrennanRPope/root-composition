/-
  3.3.3.4.5 A hidden order forces adding
  ======================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_5__hidden-order-forces-adding/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. Core result 2.16 rests on this, with three named readings (docs/AXIOMS.md).

  A joint table holds an arrow, a list of whole numbers, on each far branch. Two events, neither before the other, write on it: `here` applies a rule f to every branch by itself, `there` replaces two branches u, v by two weighted sums of them (`OrderHiddenFrom`), here u + v, u − v (`OrderHidden`).
  1. `hidden_order_forces_adding`: these are the same. The two write orders give the same readings on every table, when a reading hides no more than a sign; f adds; f trades places with every far whole-number matrix.
  2. `size_of_a_sum_forces_the_sum`: the one line behind it, for whole numbers.
  3. `any_rule_hides_from_moved_branches`: far events that only move branches about force nothing.
  4. `times_itself_shows`: the rule x ↦ x · x gives the order away.
  5. `adds_iff_carries_dial_zero`: adding is the operation at dial zero, entry by entry; `line_adds_iff`: of the lines y = m·x + b, those with b = 0 add.

  Known: a rule that doesn't add can signal once things are tied (Gisin 1990; Polchinski 1991 on the price of keeping the signals out); the equation of 2 is Fischer and Muszély's (1967). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_1__WriteOrder
import FusedAlgebra.Topics.Lean_7_1_4__Clifford

namespace HiddenOrderForcesAdding

open WriteOrder

variable {β γ ι κ ρ : Type}

/-! ## The table, the two events and the log -/

/-- A far step: each new branch c is a whole-number mix of the old ones, with weights M c b over the list bs of branches. -/
def mix (bs : List β) (M : γ → β → Int) (T : β → ι → Int) : γ → ι → Int := fun c i => (bs.map fun b => M c b * T b i).sum

/-- The two events: a rule applied here, a mix of the branches made far away. -/
inductive Step
  | here
  | there

/-- The joint table, before the rule has been applied (arrows with entries ι) or after (arrows with entries κ). -/
abbrev Table (β ι κ : Type) := (β → ι → Int) ⊕ (β → κ → Int)

/-- What an event writes. The rule sees one branch at a time, and is applied once. -/
def write (f : (ι → Int) → κ → Int) (bs : List β) (M : β → β → Int) (T : Table β ι κ) (e : Step) : Table β ι κ :=
  match e with
  | .here => T.elim (fun T => .inr fun b => f (T b)) .inr
  | .there => T.elim (fun T => .inl (mix bs M T)) fun T => .inr (mix bs M T)

/-- The log: the events written one after another. -/
def run (f : (ι → Int) → κ → Int) (bs : List β) (M : β → β → Int) (T : β → ι → Int) (l : List Step) : Table β ι κ := l.foldl (write f bs M) (.inl T)

/-- What an inspector sees: the reading r of every entry on every branch, so both ends together. -/
def seen (r : Int → ρ) (T : Table β ι κ) : (β → ι → ρ) ⊕ (β → κ → ρ) := T.elim (fun T => .inl fun b i => r (T b i)) fun T => .inr fun b i => r (T b i)

/-- The far event of the theorem, on two branches: (u, v) becomes (u + v, u − v). -/
def sumAndDifference (c b : Bool) : Int := if c && b then -1 else 1

/-- **The order is hidden from a far step.** Plain words: far away, two branches are replaced by two weighted sums of them, with the weights in M. Any two legal write orders of that step and the rule here look the same, on every table with two far branches. Formally: `seen r (run f M T l) = seen r (run f M T l')` for every table T and all legal orders l, l' of the two events. -/
def OrderHiddenFrom (M : Bool → Bool → Int) (before : Step → Step → Prop) (r : Int → ρ) (f : (ι → Int) → κ → Int) : Prop :=
  ∀ (T : Bool → ι → Int) (l l' : List Step), l.Perm [.here, .there] → l'.Perm [.here, .there] → Legal before l → Legal before l' →
    seen r (run f [false, true] M T l) = seen r (run f [false, true] M T l')

/-- **The order is hidden** from the plainest far step, the sum and the difference: any two legal write orders of the two events look the same, on every table with two far branches. -/
def OrderHidden (before : Step → Step → Prop) (r : Int → ρ) (f : (ι → Int) → κ → Int) : Prop := OrderHiddenFrom sumAndDifference before r f

/-- The rule treats a sum as the sum of its parts. -/
def Adds (f : (ι → Int) → κ → Int) : Prop := ∀ u v, f (fun i => u i + v i) = fun j => f u j + f v j

/-- The rule trades places with every far whole-number matrix, for any number of branches, arrow for arrow. -/
def TradesPlaces (f : (ι → Int) → κ → Int) : Prop :=
  ∀ (β γ : Type) (bs : List β) (M : γ → β → Int) (T : β → ι → Int), (fun c => f (mix bs M T c)) = mix bs M fun b => f (T b)

/-! ## 1. A hidden order makes the size of a sum the size of the sum -/

/-- **What a hidden order says, written out.** Plain words: use the rule on what the far step wrote, or let the far step mix what the rule wrote, and each number reads the same. Formally: with neither event before the other, r(f(M·T)) = r(M·f(T)), on each new branch and every entry. -/
theorem readings_equal_in_both_orders_when_order_hidden {M : Bool → Bool → Int} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ}
    {f : (ι → Int) → κ → Int} (hidden : OrderHiddenFrom M before r f) (T : Bool → ι → Int) (row : Bool) (j : κ) :
    r (f (mix [false, true] M T row) j) = r (mix [false, true] M (fun b => f (T b)) row j) := by
  have two : ∀ {x y}, ¬ before y x → Legal before [x, y] := fun h => .cons (fun z hz => by rw [List.mem_singleton.1 hz]; exact h) (.cons (fun _ h => by cases h) .nil)
  have h := hidden T [.there, .here] [.here, .there] (.swap ..) (.refl _) (two here_not_before_there) (two there_not_before_here)
  have at_entry := congrFun (congrFun (Sum.inr.inj h) row) j
  exact at_entry

theorem same_size_of_sum {before : Step → Step → Prop} (free : ¬ before .here .there) (free' : ¬ before .there .here) {r : Int → ρ} (sees : ∀ x y, r x = r y → x * x = y * y)
    {f : (ι → Int) → κ → Int} (hidden : OrderHidden before r f) (u v : ι → Int) (j : κ) :
    f (fun i => u i + v i) j * f (fun i => u i + v i) j = (f u j + f v j) * (f u j + f v j) := by
  have at_sum := readings_equal_in_both_orders_when_order_hidden free free' hidden (fun b => if b then v else u) false j
  have plain : ∀ x y : Int, 1 * x + (1 * y + 0) = x + y := fun x y => by constructive_ring
  have near : mix [false, true] sumAndDifference (fun b => if b then v else u) false = fun i => u i + v i := funext fun i => plain (u i) (v i)
  have far : mix [false, true] sumAndDifference (fun b => f (if b then v else u)) false j = f u j + f v j := plain _ _
  have := sees (f (mix [false, true] sumAndDifference (fun b => if b then v else u) false) j) (mix [false, true] sumAndDifference (fun b => f (if b then v else u)) false j) at_sum
  rw [near, far] at this; exact this

/-! ## 2. One line: sizes force the sum itself -/

/-- **Sizes of sums force the sums.** Shape: walk round a triangle with sides u, v and u + v; each corner gives one of the three equations, from the pairs (u, v), (u + v, −v) and (u + v, −u).
Formal: if g(u + v)² = (g u + g v)² for all arrows, then g(u + v) = g u + g v. -/
theorem size_of_a_sum_forces_the_sum {g : (ι → Int) → Int} (size : ∀ u v, g (fun i => u i + v i) * g (fun i => u i + v i) = (g u + g v) * (g u + g v)) (u v : ι → Int) :
    g (fun i => u i + v i) = g u + g v := by
  have zero : g (fun _ => 0) = 0 := CliffordW.sq_eq_zero' _ (by have := size (fun _ => 0) fun _ => 0; simp only [Int.add_zero] at this; constructive_linarith)
  have neg : ∀ w, g (fun i => -w i) = -g w := fun w => by
    have := size w fun i => -w i
    simp only [Int.add_right_neg, zero] at this
    have := CliffordW.sq_eq_zero' _ (this.symm.trans (Int.zero_mul 0))
    constructive_linarith
  have back : ∀ u v : ι → Int, g u * g u = (g (fun i => u i + v i) + -g v) * (g (fun i => u i + v i) + -g v) := fun u v => by
    have := size (fun i => u i + v i) fun i => -v i
    rw [neg, show (fun i => u i + v i + -v i) = u from funext fun i => Int.add_neg_cancel_right ..] at this
    exact this
  have a := back u v
  have b := back v u
  rw [show (fun i => v i + u i) = fun i => u i + v i from funext fun i => Int.add_comm ..] at b
  have c := size u v
  generalize g (fun i => u i + v i) = s at *
  generalize g u = x at *; generalize g v = y at *
  have line : (s - (x + y)) * (s - (x + y)) = ((s + -x) * (s + -x) - y * y) + ((s + -y) * (s + -y) - x * x) - (s * s - (x + y) * (x + y)) := by constructive_ring
  exact Int.sub_eq_zero.1 (CliffordW.sq_eq_zero' _ (by rw [line, ← a, ← b, c]; constructive_ring))

/-! ## 3. Adding trades places with every far matrix -/

theorem adding_trades_places {f : (ι → Int) → κ → Int} (adds : Adds f) : TradesPlaces f := by
  intro β γ bs M T
  have zero : f (fun _ => 0) = fun _ => 0 := funext fun j => by
    have := congrFun (adds (fun _ => 0) fun _ => 0) j; simp only [Int.add_zero] at this; constructive_linarith
  have times : ∀ (n : Nat) (w : ι → Int), f (fun i => n * w i) = fun j => n * f w j := fun n w => by
    induction n with
    | zero => simp only [Int.natCast_zero, Int.zero_mul]; exact zero
    | succ n ih => simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]; rw [adds (fun i => n * w i) w, ih]
  have weight : ∀ (m : Int) (w : ι → Int), f (fun i => m * w i) = fun j => m * f w j := fun m w => funext fun j => by
    -- m = a − b with a and b counts, so m · w + b · w = a · w
    have e := congrFun (adds (fun i => m * w i) fun i => ((-m).toNat : Int) * w i) j
    have split : m + ((-m).toNat : Int) = (m.toNat : Int) := by have := Int.toNat_sub_toNat_neg m; constructive_linarith
    simp only [← Int.add_mul, split, times] at e
    rw [← split, Int.add_mul] at e; constructive_linarith
  funext c
  unfold mix
  induction bs with
  | nil => exact zero
  | cons b bs ih => simp only [List.map_cons, List.sum_cons]; rw [adds (fun i => M c b * T b i), weight, ih]

/-! ## The theorem -/

/-- Trading places with one far matrix hides the order from it, in any log of the two events: neighbours that aren't ordered can be swapped, and 3.3.3.4.1's `legal_orders_agree` does the rest. -/
theorem trading_places_hides {f : (ι → Int) → κ → Int} {bs : List β} {M : β → β → Int} (trades : ∀ T : β → ι → Int, (fun c => f (mix bs M T c)) = mix bs M fun b => f (T b)) (before : Step → Step → Prop) (T : β → ι → Int) {l l' : List Step}
    (legal : Legal before l) (legal' : Legal before l') (p : l.Perm l') : run f bs M T l = run f bs M T l' := by
  refine legal_orders_agree (table := run f bs M T) (fun a x y z _ _ => ?_) l l' [] legal legal' p
  have swap : ∀ S : Table β ι κ, write f bs M (write f bs M S .here) .there = write f bs M (write f bs M S .there) .here := fun S => by
    cases S with
    | inl S => exact congrArg Sum.inr (trades S).symm
    | inr S => rfl
  unfold run
  rw [List.foldl_append, List.foldl_append]
  refine congrArg (z.foldl _) ?_
  cases x <;> cases y
  · rfl
  · exact swap _
  · exact (swap _).symm
  · rfl

/-- **A hidden order forces adding.**
Plain words: a rule is applied here while two pages are added and subtracted far away, and neither happens before the other. If no inspector who sees sizes, at both ends, can ever tell which was written first, the rule must treat a sum as the sum of its parts.
Then it trades places with every far whole-number step, exactly. Shape: u and v are the sides of a parallelogram, u + v and u − v its diagonals; the rule carries every parallelogram to a parallelogram.
Formal: for events unrelated by `before` and a reading r with r x = r y only if x² = y², OrderHidden, Adds and TradesPlaces are equivalent. No condition on f. -/
theorem hidden_order_forces_adding {before : Step → Step → Prop} (free : ¬ before .here .there) (free' : ¬ before .there .here) {r : Int → ρ} (sees : ∀ x y, r x = r y → x * x = y * y)
    (f : (ι → Int) → κ → Int) : (OrderHidden before r f ↔ Adds f) ∧ (Adds f ↔ TradesPlaces f) := by
  have one : OrderHidden before r f → Adds f := fun h u v => funext fun j => size_of_a_sum_forces_the_sum (g := fun w => f w j) (fun u v => same_size_of_sum free free' sees h u v j) u v
  have three : TradesPlaces f → OrderHidden before r f := fun h T _ _ p p' legal legal' => congrArg (seen r) (trading_places_hides (h _ _ _ _) before T legal legal' (p.trans p'.symm))
  exact ⟨⟨one, fun h => three (adding_trades_places h)⟩, adding_trades_places, fun h => one (three h)⟩

/-! ## What each condition is for -/

/-- Far events that only move branches about force nothing: they trade places with any rule at all. So the far adding step is needed. -/
theorem any_rule_hides_from_moved_branches (f : (ι → Int) → κ → Int) (move : γ → β) (T : β → ι → Int) : (fun c => f ((T ∘ move) c)) = (fun b => f (T b)) ∘ move := rfl

/-- "Times itself" gives the order away. -/
theorem times_itself_shows : ¬ OrderHidden (fun _ _ => False) (fun x => x * x) fun (w : Unit → Int) j => w j * w j := fun h =>
  absurd (congrFun (((hidden_order_forces_adding id id (fun _ _ e => e) _).1.1 h) (fun _ => 1) fun _ => 1) ()) (by decide)

/-- Adding is the operation at dial zero, entry by entry: a rule adds exactly when it carries a ∘₀ b = a + b + 0·ab to itself. -/
theorem adds_iff_carries_dial_zero (f : (ι → Int) → κ → Int) : Adds f ↔ ∀ u v, f (fun i => CircleOp.circK 0 (u i) (v i)) = fun j => CircleOp.circK 0 (f u j) (f v j) := by
  have e : ∀ a b : Int, CircleOp.circK 0 a b = a + b := fun a b => by unfold CircleOp.circK; constructive_ring
  simp only [e]; exact Iff.rfl

/-- A straight line y = m·x + b, applied to every entry, adds exactly when its intercept is zero: a stretch hides, a shift shows. -/
theorem line_adds_iff (m b : Int) : Adds (fun (w : Unit → Int) j => m * w j + b) ↔ b = 0 := by
  constructor
  · intro h; have := congrFun (h (fun _ => 0) fun _ => 0) (); simp only [Int.mul_zero, Int.zero_add, Int.add_zero] at this; constructive_linarith
  · intro h u v; subst h; funext j; show m * (u j + v j) + 0 = (m * u j + 0) + (m * v j + 0); constructive_ring

end HiddenOrderForcesAdding
