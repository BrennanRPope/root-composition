/-
  4.4.38 One hidden order: a log that grows is the same in every legal order of births
  ====================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md, births.py, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Which events a growing log holds isn't known beforehand: it comes from the splits. So an order isn't a list of given events here. It is a
  history built birth by birth, and a birth may be next when it is ready.

  A. Any rule. One hypothesis, `ReadsParentsOnly`: a birth waits until its parents are written, and reads nothing else.
     `histories_never_disagree`: two logs grown in any two orders, finished or not, write the same thing wherever both have written.
     `same_history_in_every_order`: two finished logs are equal, event for event; so (`same_reading_in_every_order`) no reading of the finished log,
     a bend included, tells the order. `same_events_in_every_order`: the same events are born.
     `birth_order_is_legal`: a birth order is a legal write order in the sense of 3.3.3.4.1. `legal_order_grows` is the way back: every legal order of
     the same births can be grown, and leaves the same history.
  B. The accounts of 4.4.37, content carried along (`accounts_read_parents_only`), for any first row and any whole numbers in it:
     `accounts_same_history_in_every_order`. `small_log_grows_and_finishes`: such logs exist, on two first events and the birth where they meet.

  Known: this is confluence, as in rewriting systems and in networks whose parts wait for their inputs, and what causal-set growth calls label
  invariance. Ours: that a growth rule that bends has it.
  Not proved here: that the accounts bend patches as 4.4.35 says, and that a log with a last row can always be finished. Both are run by checks.py.
-/
import CausalComposition.Topics.Lean_3_3_3_4_1__WriteOrder

namespace OneHiddenOrder

/-! ## A. Any rule that reads its parents only -/

variable {E V : Type}

/-- What has been written so far: for each possible birth, nothing or its record. -/
abbrev History (E V : Type) := E → Option V

/-- **The one hypothesis.** `write e h` is what birth e would write into history h, or nothing if it isn't ready.
Plain words: a birth waits for its parents, and what it writes depends on what they wrote and on nothing else.
Formal: if `write e h` is something, every parent of e is written in h; and histories that agree on e's parents give the same `write e`. -/
structure ReadsParentsOnly (Parent : E → E → Prop) (write : E → History E V → Option V) : Prop where
  waits : ∀ e h v, write e h = some v → ∀ p, Parent p e → ∃ w, h p = some w
  reads : ∀ e h h', (∀ p, Parent p e → h p = h' p) → write e h = write e h'

/-- A log is finished when no birth that is still missing is ready. -/
def Finished (write : E → History E V → Option V) (h : History E V) : Prop := ∀ e, h e = none → write e h = none

variable [DecidableEq E]

/-- Write w at a and leave the rest. -/
def put (h : History E V) (a : E) (w : V) : History E V := fun x => if x = a then some w else h x

theorem put_at (h : History E V) (a : E) (w : V) : put h a w a = some w := ite_eq_left rfl

theorem put_other (h : History E V) {a x : E} (w : V) (ne : x ≠ a) : put h a w x = h x := ite_eq_right ne

/-- **A log grown birth by birth.** `Grows write l h`: births l, the latest first, one at a time and each one ready when its turn came, left history h. -/
inductive Grows (write : E → History E V → Option V) : List E → History E V → Prop
  | start : Grows write [] (fun _ => none)
  | born {l : List E} {h : History E V} (a : E) (w : V) (grown : Grows write l h) (new : h a = none) (ready : write a h = some w) :
      Grows write (a :: l) (put h a w)

variable {Parent : E → E → Prop} {write : E → History E V → Option V} {l l' : List E} {h h' : History E V}

/-- What a birth reads isn't touched by a later birth. -/
theorem later_birth_changes_no_reading (R : ReadsParentsOnly Parent write) {a e : E} {w v : V} (new : h a = none)
    (read : write e h = some v) : write e (put h a w) = some v := by
  refine (R.reads e (put h a w) h fun p hp => put_other h w fun same => ?_).trans read
  obtain ⟨u, hu⟩ := R.waits e h v read p hp
  rw [same, new] at hu
  cases hu

/-- **A history fits itself.** Whatever is written is what the rule gives when it reads the history as it stands at the end.
Plain words: a jigsaw. Each piece fits its neighbours, and the finished picture doesn't say when it was laid. -/
theorem written_as_read (R : ReadsParentsOnly Parent write) (g : Grows write l h) : ∀ e v, h e = some v → write e h = some v := by
  induction g with
  | start =>
    intro e v he
    have c : (none : Option V) = some v := he
    cases c
  | @born l₀ h₀ a w grown new ready ih =>
    intro e v he
    by_cases same : e = a
    · rw [same, put_at] at he
      rw [same]
      exact later_birth_changes_no_reading R new (ready.trans he)
    · rw [put_other h₀ w same] at he
      exact later_birth_changes_no_reading R new (ih e v he)

/-- **Two growing logs never disagree,** whatever their orders and however far each has come.
Plain words: look for the first event written differently. Its parents came before it, so they are alike in both. Then so is it. -/
theorem histories_never_disagree (R : ReadsParentsOnly Parent write) (g : Grows write l h) (g' : Grows write l' h') :
    ∀ e v v', h e = some v → h' e = some v' → v = v' := by
  induction g with
  | start =>
    intro e v v' he _
    have c : (none : Option V) = some v := he
    cases c
  | @born l₀ h₀ a w grown new ready ih =>
    intro e v v' he he'
    by_cases same : e = a
    · rw [same, put_at] at he
      rw [same] at he'
      have ready' := written_as_read R g' a v' he'
      have alike : write a h₀ = write a h' := R.reads a h₀ h' fun p hp => by
        obtain ⟨u, hu⟩ := R.waits a h₀ w ready p hp
        obtain ⟨u', hu'⟩ := R.waits a h' v' ready' p hp
        rw [hu, hu', ih p u u' hu hu']
      exact Option.some.inj (he.symm.trans (ready.symm.trans (alike.trans ready')))
    · rw [put_other h₀ w same] at he
      exact ih e v v' he he'

/-- A finished log holds everything that any growing log has written.
Plain words: the first event it lacked would have its parents there, so it would be ready, and the log wouldn't be finished. -/
theorem finished_holds_every_history (R : ReadsParentsOnly Parent write) (g : Grows write l h) (g' : Grows write l' h')
    (done' : Finished write h') : ∀ e v, h e = some v → h' e = some v := by
  induction g with
  | start =>
    intro e v he
    have c : (none : Option V) = some v := he
    cases c
  | @born l₀ h₀ a w grown new ready ih =>
    intro e v he
    by_cases same : e = a
    · rw [same, put_at] at he
      rw [same]
      have ready' : write a h' = some w := (R.reads a h' h₀ fun p hp => by
        obtain ⟨u, hu⟩ := R.waits a h₀ w ready p hp
        rw [hu, ih p u hu]).trans ready
      cases q : h' a with
      | none =>
        have c := (done' a q).symm.trans ready'
        cases c
      | some v' => exact ((written_as_read R g' a v' q).symm.trans ready').trans he
    · rw [put_other h₀ w same] at he
      exact ih e v he

/-- **Growth is the same in every legal order.**
Formal: under `ReadsParentsOnly`, two finished logs of one rule are the same history. -/
theorem same_history_in_every_order (R : ReadsParentsOnly Parent write) (g : Grows write l h) (g' : Grows write l' h')
    (done : Finished write h) (done' : Finished write h') : h = h' := funext fun e => by
  cases q : h e with
  | none =>
    cases q' : h' e with
    | none => rfl
    | some v =>
      have c := q.symm.trans (finished_holds_every_history R g' g done e v q')
      cases c
  | some v => exact (finished_holds_every_history R g g' done' e v q).symm

/-- **No reading of the finished log tells the order:** not a bend, not a count, nothing worked out from what is written. -/
theorem same_reading_in_every_order (R : ReadsParentsOnly Parent write) (g : Grows write l h) (g' : Grows write l' h')
    (done : Finished write h) (done' : Finished write h') {α : Type} (reading : History E V → α) : reading h = reading h' :=
  congrArg reading (same_history_in_every_order R g g' done done')

/-- Something is written or it isn't. -/
theorem written_of_ne_none {o : Option V} (n : o ≠ none) : ∃ v, o = some v := by
  cases o with
  | none => exact absurd rfl n
  | some v => exact ⟨v, rfl⟩

/-- The births of a log are exactly the events written in it. -/
theorem born_iff_written (g : Grows write l h) : ∀ e, e ∈ l ↔ h e ≠ none := by
  induction g with
  | start => exact fun e => ⟨fun m => absurd m (List.not_mem_nil), fun n => absurd (rfl : (none : Option V) = none) n⟩
  | @born l₀ h₀ a w grown new ready ih =>
    intro e
    by_cases same : e = a
    · rw [same, put_at]
      exact ⟨fun _ c => (by cases c), fun _ => List.mem_cons_self ..⟩
    · rw [put_other h₀ w same, List.mem_cons]
      exact ⟨fun m => (ih e).1 (m.resolve_left same), fun n => .inr ((ih e).2 n)⟩

/-- Every legal order gives birth to the same events. -/
theorem same_events_in_every_order (R : ReadsParentsOnly Parent write) (g : Grows write l h) (g' : Grows write l' h')
    (done : Finished write h) (done' : Finished write h') (e : E) : e ∈ l ↔ e ∈ l' := by
  rw [born_iff_written g e, born_iff_written g' e, same_history_in_every_order R g g' done done']

/-- **A birth order is a legal write order:** put first to last, no birth comes before one of its parents. So whatever 3.3.3.4.1 and 3.3.3.4.2 say of
legal orders holds for it. -/
theorem birth_order_is_legal (R : ReadsParentsOnly Parent write) (g : Grows write l h) : WriteOrder.Legal Parent l.reverse := by
  refine List.pairwise_reverse.2 ?_
  induction g with
  | start => exact List.Pairwise.nil
  | @born l₀ h₀ a w grown new ready ih =>
    refine List.pairwise_cons.2 ⟨fun y hy parent => ?_, ih⟩
    obtain ⟨v, hv⟩ := written_of_ne_none ((born_iff_written grown y).1 hy)
    obtain ⟨u, hu⟩ := R.waits y h₀ v (written_as_read R grown y v hv) a parent
    have c := new.symm.trans hu
    cases c

/-- No birth is its own parent. -/
theorem not_own_parent (R : ReadsParentsOnly Parent write) (g : Grows write l h) : ∀ e ∈ l, ¬ Parent e e := by
  induction g with
  | start => exact fun e m => absurd m List.not_mem_nil
  | @born l₀ h₀ a w grown new ready ih =>
    intro e m own
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨u, hu⟩ := R.waits e h₀ w ready e own
      cases new.symm.trans hu
    · exact ih e m own

/-- No birth is written twice. -/
theorem born_once (g : Grows write l h) : l.Nodup := by
  induction g with
  | start => exact List.nodup_nil
  | @born l₀ h₀ a w grown new ready ih =>
    exact List.nodup_cons.2 ⟨fun m => (born_iff_written grown a).1 m new, ih⟩

/-- **Every legal order can be grown.** Take the births of a grown log and put them in any other order in which no birth comes before one of its
parents. The rule can grow them in that order, and leaves the same history.
Plain words: `birth_order_is_legal` says growing never breaks the order of parents; this is the way back, so "grown in some order" and "legal order"
mean the same orders. -/
theorem legal_order_grows (R : ReadsParentsOnly Parent write) (g : Grows write l h) (same : l'.Perm l)
    (legal : WriteOrder.Legal Parent l'.reverse) : Grows write l' h := by
  have later : l'.Pairwise fun x y => ¬ Parent x y := List.pairwise_reverse.1 legal
  have once : l'.Nodup := same.nodup_iff.2 (born_once g)
  have part : ∀ s f, l' = f ++ s → Grows write s (fun x => if x ∈ s then h x else none) := by
    intro s
    induction s with
    | nil =>
      intro f _
      have e : (fun x => if x ∈ ([] : List E) then h x else none) = (fun _ => none : History E V) :=
        funext fun x => ite_eq_right List.not_mem_nil
      rw [e]; exact .start
    | cons a t ih =>
      intro f cut
      have grown := ih (f ++ [a]) (by rw [cut, List.append_assoc]; rfl)
      have inl : a ∈ l := same.subset (cut ▸ List.mem_append_right f List.mem_cons_self)
      obtain ⟨v, hv⟩ := written_of_ne_none ((born_iff_written g a).1 inl)
      have read := written_as_read R g a v hv
      have fresh : a ∉ t := (List.nodup_cons.1 (List.nodup_append.1 (cut ▸ once)).2.1).1
      have ready : write a (fun x => if x ∈ t then h x else none) = some v := by
        refine (R.reads a _ h fun p hp => ?_).trans read
        obtain ⟨u, hu⟩ := R.waits a h v read p hp
        have inl' : p ∈ f ++ a :: t := cut ▸ same.symm.subset ((born_iff_written g p).2 (by rw [hu]; exact fun c => by cases c))
        have m : p ∈ t := by
          rcases List.mem_append.1 inl' with m | m
          · exact absurd hp ((List.pairwise_append.1 (cut ▸ later)).2.2 p m a List.mem_cons_self)
          · rcases List.mem_cons.1 m with rfl | m
            · exact absurd hp (not_own_parent R g p inl)
            · exact m
        exact ite_eq_left m
      have e : (fun x => if x ∈ a :: t then h x else none) = put (fun x => if x ∈ t then h x else none) a v := by
        funext x
        by_cases same : x = a
        · rw [same, put_at, ite_eq_left List.mem_cons_self, hv]
        · rw [put_other _ v same]
          by_cases m : x ∈ t
          · rw [ite_eq_left m, ite_eq_left (List.mem_cons_of_mem _ m)]
          · rw [ite_eq_right m, ite_eq_right fun c => m ((List.mem_cons.1 c).resolve_left same)]
      rw [e]
      exact .born a v grown (ite_eq_right fresh) ready
  have whole := part l' [] rfl
  have e : (fun x => if x ∈ l' then h x else none) = h := by
    funext x
    by_cases m : x ∈ l'
    · exact ite_eq_left m
    · rw [ite_eq_right m]
      cases q : h x with
      | none => rfl
      | some v => exact absurd (same.symm.subset ((born_iff_written g x).2 (by rw [q]; exact fun c => by cases c))) m
  rw [e] at whole; exact whole

/-! ## B. The accounts of 4.4.37 -/

/-- **The name of a birth,** made from its parents' names alone. `first i` writes the i-th event of the first row. `meet a i b j` is where the right strand
of one event of birth a meets the left strand of one event of birth b; i and j say which of the two events, false for the left one. -/
inductive Birth
  | first (i : Nat)
  | meet (a : Birth) (i : Bool) (b : Birth) (j : Bool)
deriving DecidableEq

/-- The parents of a birth: the births whose events send its two strands. -/
def IsParent (p : Birth) : Birth → Prop
  | .first _ => False
  | .meet a _ b _ => p = a ∨ p = b

/-- An event's account: its room, what the room gains at each birth, what content takes off that gain, and which way the account last went. -/
structure Account where
  room : Int
  gain : Int
  toll : Int
  wentRight : Bool

/-- What a birth writes: one event, or two neighbours. -/
abbrev Record := Account × Option Account

/-- One step of an account. Room grows; at room for two, everything is shared between two events. `unit` is the room for one event. -/
def step (unit : Int) (x : Account) : Record :=
  if x.room + x.gain < 2 * unit then
    (⟨x.room + x.gain, x.gain - x.toll, x.toll, !x.wentRight⟩, none)
  else
    (⟨x.room + x.gain - (x.room + x.gain) / 2, x.gain - x.gain / 2 - (x.toll - x.toll / 2), x.toll - x.toll / 2, !x.wentRight⟩,
      some ⟨(x.room + x.gain) / 2, x.gain / 2 - x.toll / 2, x.toll / 2, !x.wentRight⟩)

/-- Two births lie side by side if one event sent its left strand to the first and its right strand to the second, or if both are of the first row. -/
def sideBySide : Birth → Birth → Bool
  | .first m, .first n => n == m + 1
  | .meet _ _ b j, .meet a i _ _ => decide (b = a) && j == i
  | .first _, .meet _ _ _ _ => false
  | .meet _ _ _ _, .first _ => false

/-- How many births lie on the longest way back to the first row. -/
def depth : Birth → Nat
  | .first _ => 0
  | .meet a _ b _ => 1 + max (depth a) (depth b)

/-- Do these two strands meet? Inside a birth that split, its two events do. Between two births side by side, the last event of one and the first of
the other do. `twoAtA`: birth a split. -/
def strandsMeet (a : Birth) (i : Bool) (b : Birth) (j : Bool) (twoAtA : Bool) : Bool :=
  if a = b then !i && j && twoAtA else sideBySide a b && i == twoAtA && !j

/-- One of the events of a record. -/
def event (r : Record) (second : Bool) : Option Account := if second then r.2 else some r.1

/-- **The rule, as a function of the two parents' records.** The birth takes over the account of the parent whose account now turns its way, and lets it
take one step. `last` is the depth at which the run stops. -/
def child (unit : Int) (last : Nat) (a : Birth) (i : Bool) (b : Birth) (j : Bool) (x y : Record) : Option Record :=
  if strandsMeet a i b j x.2.isSome && decide (1 + max (depth a) (depth b) ≤ last) then
    (event x i).bind fun p => (event y j).bind fun q => some (step unit (if p.wentRight then p else q))
  else none

/-- The accounts as a growth rule, from any first row. -/
def accounts (unit : Int) (last : Nat) (row : List Account) : Birth → History Birth Record → Option Record
  | .first i, _ => (row.drop i).head?.map fun x => (x, none)
  | .meet a i b j, h => (h a).bind fun x => (h b).bind fun y => child unit last a i b j x y

/-- **The accounts read their parents only.** -/
theorem accounts_read_parents_only (unit : Int) (last : Nat) (row : List Account) :
    ReadsParentsOnly IsParent (accounts unit last row) where
  waits := by
    intro e h v read p hp
    cases e with
    | first i => exact False.elim hp
    | meet a i b j =>
      have read' : ((h a).bind fun x => (h b).bind fun y => child unit last a i b j x y) = some v := read
      have hp' : p = a ∨ p = b := hp
      cases qa : h a with
      | none =>
        rw [qa] at read'
        have c : (none : Option Record) = some v := read'
        cases c
      | some x =>
        cases qb : h b with
        | none =>
          rw [qa, qb] at read'
          have c : (none : Option Record) = some v := read'
          cases c
        | some y =>
          rcases hp' with r | r
          · exact ⟨x, by rw [r]; exact qa⟩
          · exact ⟨y, by rw [r]; exact qb⟩
  reads := by
    intro e h h' same
    cases e with
    | first i => rfl
    | meet a i b j =>
      have ea : h a = h' a := same a (Or.inl rfl)
      have eb : h b = h' b := same b (Or.inr rfl)
      show ((h a).bind fun x => (h b).bind fun y => child unit last a i b j x y) =
        (h' a).bind fun x => (h' b).bind fun y => child unit last a i b j x y
      rw [ea, eb]

/-- **The log of 4.4.37 is the same in every order of births,** splits, accounts and content included, from any first row. -/
theorem accounts_same_history_in_every_order (unit : Int) (last : Nat) (row : List Account) {l l' : List Birth} {h h' : History Birth Record}
    (g : Grows (accounts unit last row) l h) (g' : Grows (accounts unit last row) l' h')
    (done : Finished (accounts unit last row) h) (done' : Finished (accounts unit last row) h') : h = h' :=
  same_history_in_every_order (accounts_read_parents_only unit last row) g g' done done'

/-- **Finished logs with births in them exist.** Two first events with room 3 and a gain of 2, one row more, room for one event being 4: the two
strands between them meet once, that birth is written, and nothing else is ready. So the theorems above aren't about nothing. -/
theorem small_log_grows_and_finishes : let x : Account := ⟨3, 2, 1, true⟩
    ∃ h, Grows (accounts 4 1 [x, x]) [.meet (.first 0) false (.first 1) false, .first 1, .first 0] h ∧ Finished (accounts 4 1 [x, x]) h := by
  intro x
  refine ⟨_, .born _ (⟨5, 1, 1, false⟩, none) (.born _ (x, none) (.born _ (x, none) .start rfl rfl) rfl rfl) rfl rfl, ?_⟩
  intro e missing
  cases e with
  | first i =>
    match i with
    | 0 => cases missing
    | 1 => cases missing
    | i + 2 => cases i <;> rfl
  | meet a i b j =>
    let left : Birth := .first 0
    let right : Birth := .first 1
    let middle : Birth := .meet left false right false
    let H : History Birth Record := put (put (put (fun _ => none) left (x, none)) right (x, none)) middle (⟨5, 1, 1, false⟩, none)
    have only (c : Birth) : c = left ∨ c = right ∨ c = middle ∨ H c = none := by
      by_cases l : c = left
      · exact .inl l
      by_cases r : c = right
      · exact .inr (.inl r)
      by_cases m : c = middle
      · exact .inr (.inr (.inl m))
      · exact .inr (.inr (.inr ((put_other _ _ m).trans ((put_other _ _ r).trans (put_other _ _ l)))))
    show ((H a).bind fun y => (H b).bind fun z => child 4 1 a i b j y z) = none
    have missing : H (.meet a i b j) = none := missing
    rcases only a with rfl | rfl | rfl | none_a
    case inr.inr.inr => rw [none_a]; rfl
    all_goals
      rcases only b with rfl | rfl | rfl | none_b
      case inr.inr.inr => rw [none_b]; rfl
      all_goals cases i <;> cases j <;> first | rfl | cases missing

end OneHiddenOrder
