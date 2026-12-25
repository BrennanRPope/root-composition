/-
  3.3.3.4.1 The write order: what nobody can read, and an order the log already has
  ==================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_1__write-order/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The reading. A deterministic append-only log writes far-apart readings in some order, and no table of answers shows
  which (`OrderUnread`). `Writer`, `writeAThenB` and `writeBThenA` are those of 3.3.3.4.

  A. `order_unread_gives_no_signal`: if the order can't be read off the answers, neither place can signal. So "no signal"
     isn't a second assumption.
  B. `rezeroing_makes_answers_even`: if turning the pair by half a turn flips the answers, and the starts are as many turned
     as unturned (the even start, a hypothesis here), each answer comes up exactly half the time, whatever anyone chose.
  C. `legal_orders_agree`: if swapping two far-apart neighbours in the write order changes no table, then every write
     order that respects "happened before" gives the same table, however many readings there are.
  D. `past_count_grows`: an event's past count grows along "happened before". So writing by past count is always legal,
     and events with equal counts are far apart (`equal_counts_are_far_apart`). The count is final once an event is written
     (`past_count_is_final`).

  Known: A in general form is the known tie between hidden orders and no signalling; C is the standard fact that swaps of
  unrelated neighbours join any two linear extensions; D is the counting form of Geroch's time function (1970). See the
  page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4__SwapTheReads

namespace WriteOrder

open SwapTheReads

variable {σ : Type}

/-! ## A. If the order can't be read, nobody can signal -/

/-- How many of the runs write the values (x, y). -/
def answers (runs : List σ) (values : σ → Bool × Bool) (x y : Bool) : Nat := runs.countP fun s => values s == (x, y)

/-- **The write order can't be read off the answers:** every table is the same whichever reading is written first. -/
def OrderUnread (w : Writer σ) (runs : List σ) : Prop :=
  ∀ a b x y, answers runs (fun s => writeAThenB w s a b) x y = answers runs (fun s => writeBThenA w s a b) x y

/-- B's answers alone: add up over A's two values. -/
theorem countP_snd (runs : List σ) (v : σ → Bool × Bool) (y : Bool) :
    runs.countP (fun s => (v s).2 == y) = answers runs v false y + answers runs v true y := by
  unfold answers
  induction runs with
  | nil => rfl
  | cons s t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases h : v s with
    | mk p q => cases p <;> cases q <;> cases y <;> simp only [] <;> (first | rfl | exact Nat.add_right_comm _ _ _)

/-- A's answers alone: add up over B's two values. -/
theorem countP_fst (runs : List σ) (v : σ → Bool × Bool) (x : Bool) :
    runs.countP (fun s => (v s).1 == x) = answers runs v x false + answers runs v x true := by
  unfold answers
  induction runs with
  | nil => rfl
  | cons s t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases h : v s with
    | mk p q => cases p <;> cases q <;> cases x <;> simp only [] <;> (first | rfl | exact Nat.add_right_comm _ _ _)

/-- **An order nobody can read lets nobody signal.**
Plain words: B's answers, when B is written second, could depend on what A chose. But they are the same answers as when B
is written first, and then A's choice isn't in the log yet. The same goes for A.
Formal: if the two orders give the same tables, B's count of each value is the same for both of A's settings, and A's for both of
B's, over any list of runs. -/
theorem order_unread_gives_no_signal {w : Writer σ} {runs : List σ} (h : OrderUnread w runs) :
    (∀ a a' b y, runs.countP (fun s => (writeAThenB w s a b).2 == y) = runs.countP (fun s => (writeAThenB w s a' b).2 == y)) ∧
    (∀ a b b' x, runs.countP (fun s => (writeBThenA w s a b).1 == x) = runs.countP (fun s => (writeBThenA w s a b').1 == x)) := by
  constructor
  · intro a a' b y
    have e : ∀ c, runs.countP (fun s => (writeAThenB w s c b).2 == y) = runs.countP (fun s => first w s .B b == y) := by
      intro c
      rw [countP_snd runs (fun s => writeAThenB w s c b), h c b false y, h c b true y,
        ← countP_snd runs (fun s => writeBThenA w s c b)]
      rfl
    rw [e a, e a']
  · intro a b b' x
    have e : ∀ c, runs.countP (fun s => (writeBThenA w s a c).1 == x) = runs.countP (fun s => first w s .A a == x) := by
      intro c
      rw [countP_fst runs (fun s => writeBThenA w s a c), ← h a c x false, ← h a c x true,
        ← countP_fst runs (fun s => writeAThenB w s a c)]
      rfl
    rw [e b, e b']

/-! ## B. What an even start gives -/

/-- **An even start makes every answer even.**
Plain words: suppose the collection of starts holds as many pairs turned by half a turn as unturned. If that turn flips the answer,
then among the starts "up" and "down" come out equally often, whatever was chosen anywhere. That the starts are spread this way is
assumed, not proved.
Formal: if `turn` sends the list of runs to itself up to order and flips `value`, then twice the count of `true` is the number of
runs. -/
theorem rezeroing_makes_answers_even (turn : σ → σ) (value : σ → Bool) (runs : List σ)
    (same : (runs.map turn).Perm runs) (flips : ∀ s, value (turn s) = !value s) :
    runs.countP (fun s => value s) + runs.countP (fun s => value s) = runs.length := by
  have e1 : runs.countP (fun s => value s) = runs.countP (fun s => !value s) := by
    have p := same.countP_eq (fun s => value s)
    rw [List.countP_map] at p
    rw [← p]
    congr 1
    funext s
    exact flips s
  have e2 : ∀ l : List σ, l.countP (fun s => value s) + l.countP (fun s => !value s) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons s t ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons, ← ih]
      cases value s
      · exact (Nat.add_assoc _ _ _).symm
      · exact Nat.add_right_comm _ _ _
  calc runs.countP (fun s => value s) + runs.countP (fun s => value s)
      = runs.countP (fun s => value s) + runs.countP (fun s => !value s) := congrArg _ e1
    _ = runs.length := e2 runs

/-! ## C. One line for the whole log: every legal order gives the same tables -/

variable {E T : Type}

/-- A write order is legal when nothing is written before something that happened before it. -/
def Legal (before : E → E → Prop) (l : List E) : Prop := l.Pairwise fun x y => ¬ before y x

/-- Swapping two far-apart events written next to each other changes no table. `table l` is any record of answers that the
write order l gives. -/
def SwapChangesNothing (before : E → E → Prop) (table : List E → T) : Prop :=
  ∀ l x y r, ¬ before x y → ¬ before y x → table (l ++ x :: y :: r) = table (l ++ y :: x :: r)

/-- An event can be moved to the front past events that are all far from it. -/
theorem move_to_front {before : E → E → Prop} {table : List E → T} (h : SwapChangesNothing before table) (a : E)
    (v : List E) : ∀ (u l : List E), (∀ x ∈ u, ¬ before a x ∧ ¬ before x a) →
    table (l ++ (u ++ a :: v)) = table (l ++ a :: (u ++ v))
  | [], _, _ => rfl
  | x :: u, l, far => by
    have step := move_to_front h a v u (l ++ [x]) fun y hy => far y (List.mem_cons_of_mem _ hy)
    rw [List.append_assoc, List.append_assoc] at step
    have fx := far x (List.mem_cons_self ..)
    exact step.trans (h l x a (u ++ v) fx.2 fx.1)

/-- **Every legal write order gives the same table.**
Plain words: if swapping two far-apart neighbours never shows, then no choice of write order shows, for any number of
readings, as long as it respects "happened before". Shape: slide the first event of one order to the front of the
other, then do the same with the rest.
Formal: for legal l and l' with the same events, table l = table l'. -/
theorem legal_orders_agree {before : E → E → Prop} {table : List E → T} (h : SwapChangesNothing before table) :
    ∀ (l l' p : List E), Legal before l → Legal before l' → l.Perm l' → table (p ++ l) = table (p ++ l')
  | [], l', p, _, _, hp => by rw [hp.nil_eq]
  | a :: t, l', p, hl, hl', hp => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hp.subset (List.mem_cons_self ..))
    have ht : t.Perm (u ++ v) := (hp.trans List.perm_middle).cons_inv
    have hl1 := List.pairwise_cons.1 hl
    have hl2 := List.pairwise_append.1 hl'
    have hl3 := List.pairwise_cons.1 hl2.2.1
    have far : ∀ x ∈ u, ¬ before a x ∧ ¬ before x a := fun x hx =>
      ⟨hl2.2.2 x hx a (List.mem_cons_self ..), hl1.1 x (ht.symm.subset (List.mem_append_left _ hx))⟩
    have legal : Legal before (u ++ v) := List.pairwise_append.2
      ⟨hl2.1, hl3.2, fun x hx y hy => hl2.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have rest := legal_orders_agree h t (u ++ v) (p ++ [a]) hl1.2 legal ht
    rw [List.append_assoc, List.append_assoc] at rest
    exact rest.trans (move_to_front h a v u p far).symm

/-! ## D. An order the log already has: how much has happened behind each event -/

variable (before : E → E → Prop) [∀ x y, Decidable (before x y)]

/-- **Past count:** how many of the log's events happened before e.
Plain words: how much history an event has behind it. Every observer who agrees on what happened before what gets the same number. -/
def pastCount (log : List E) (e : E) : Nat := log.countP fun x => before x e

/-- A smaller test counts no more. -/
theorem countP_le_of_imp (p q : E → Bool) (h : ∀ x, p x = true → q x = true) : ∀ l : List E, l.countP p ≤ l.countP q
  | [] => Nat.le_refl _
  | x :: t => by
    rw [List.countP_cons, List.countP_cons]
    refine Nat.add_le_add (countP_le_of_imp p q h t) ?_
    cases hp : p x with
    | false => exact Nat.zero_le _
    | true => rw [h x hp]; exact Nat.le_refl _

/-- **The past count grows along "happened before".**
Plain words: whatever is behind e is also behind f, and so is e itself. Shape: e's past sits inside f's, with e in the gap.
Formal: if `before` is transitive, no event is before itself, e is in the log and e is before f, then pastCount e < pastCount f. -/
theorem past_count_grows (trans : ∀ x y z, before x y → before y z → before x z) (irrefl : ∀ x, ¬ before x x)
    {e f : E} (hef : before e f) : ∀ log : List E, e ∈ log → pastCount before log e < pastCount before log f
  | [], h => absurd h (List.not_mem_nil)
  | x :: t, h => by
    have imp : ∀ y, decide (before y e) = true → decide (before y f) = true := fun y hy =>
      decide_eq_true (trans y e f (of_decide_eq_true hy) hef)
    unfold pastCount
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 h with rfl | ht
    · rw [decide_eq_false (irrefl e), decide_eq_true hef]
      exact Nat.lt_succ_of_le (countP_le_of_imp _ _ imp t)
    · refine Nat.add_lt_add_of_lt_of_le (past_count_grows trans irrefl hef t ht) ?_
      cases hx : decide (before x e) with
      | false => exact Nat.zero_le _
      | true => rw [imp x hx]; exact Nat.le_refl _

/-- **The past count is final once an event is written.**
Plain words: entries added later that didn't happen before e leave its count as it was, so the count can be used while the log grows.
Formal: if no event of `later` is before e, then pastCount (log ++ later) e = pastCount log e. -/
theorem past_count_is_final (log later : List E) {e : E} (h : ∀ x ∈ later, ¬ before x e) :
    pastCount before (log ++ later) e = pastCount before log e := by
  have z : ∀ l : List E, (∀ x ∈ l, ¬ before x e) → l.countP (fun x => decide (before x e)) = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      intro hl
      rw [List.countP_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), decide_eq_false (hl x (List.mem_cons_self ..))]
      rfl
  unfold pastCount
  rw [List.countP_append, z later h]
  rfl

/-- **Events with equal past counts are far apart.** -/
theorem equal_counts_are_far_apart (trans : ∀ x y z, before x y → before y z → before x z)
    (irrefl : ∀ x, ¬ before x x) {log : List E} {e f : E} (he : e ∈ log) (hf : f ∈ log)
    (h : pastCount before log e = pastCount before log f) : ¬ before e f ∧ ¬ before f e :=
  ⟨fun b => absurd h (Nat.ne_of_lt (past_count_grows before trans irrefl b log he)),
   fun b => absurd h.symm (Nat.ne_of_lt (past_count_grows before trans irrefl b log hf))⟩

/-- **Writing by past count is legal.**
Formal: a list of the log's events whose past counts never fall is a legal write order. -/
theorem writing_by_past_count_is_legal (trans : ∀ x y z, before x y → before y z → before x z)
    (irrefl : ∀ x, ¬ before x x) (log l : List E) (sub : ∀ x ∈ l, x ∈ log)
    (sorted : l.Pairwise fun x y => pastCount before log x ≤ pastCount before log y) : Legal before l := by
  refine List.Pairwise.imp_of_mem ?_ sorted
  intro x y _ hy hle b
  exact absurd hle (Nat.not_le_of_lt (past_count_grows before trans irrefl b log (sub y hy)))

end WriteOrder
