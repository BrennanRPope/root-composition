/-
  3.3.3.4.12 A tie in a growing log
  =================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_12__a-tie-in-a-growing-log/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The log is 4.4.38's, grown birth by birth; which events exist is an outcome.
  A. `Tie`: a growth rule in which two births, the ends, also read across a tie. `write_reads`: with one end first, that is a parents-only rule with one more link.
  B. `turned`: a finished log with one end first is a finished log with the other end first, the coin turned over exactly when the ends disagree.
  C. `the_order_never_shows`: so over an even coin every question about the finished log, which events exist included, has the same count for both orders.
     `one_run_shows_a_disagreement`: in a single run the two logs are the same exactly when the ends agree.

  Known: the pieces are 4.4.38's confluence and the even coin of 3.3.3.4.3. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_4_4_38__OneHiddenOrder

namespace TieInAGrowingLog

open OneHiddenOrder

variable {E V : Type} [DecidableEq E] {Parent : E → E → Prop}

/-! ## A. A growth rule with a tie -/

/-- What a birth of e reads: its parents, all of them written. -/
structure ReadsAt (Parent : E → E → Prop) (e : E) (f : History E V → Option V) : Prop where
  waits : ∀ h v, f h = some v → ∀ p, Parent p e → ∃ w, h p = some w
  reads : ∀ h h', (∀ p, Parent p e → h p = h' p) → f h = f h'

/-- **A growth rule with one tie.** `a` and `b` are its ends. `one x` is what a writes when its answer is x, and `two x` the same for b; `said` reads the answer off the record. `agree` says, from what the ends' parents wrote, whether the ends agree; the rest of the start is inside it.
Every other birth follows `rest`. All of them read parents only. -/
structure Tie (E V : Type) (Parent : E → E → Prop) where
  a : E
  b : E
  apart : b ≠ a
  one : Bool → History E V → Option V
  two : Bool → History E V → Option V
  said : V → Bool
  agree : History E V → Bool
  rest : E → History E V → Option V
  one_reads : ∀ x, ReadsAt Parent a (one x)
  two_reads : ∀ x, ReadsAt Parent b (two x)
  one_says : ∀ x h v, one x h = some v → said v = x
  two_says : ∀ x h v, two x h = some v → said v = x
  agree_reads : ∀ h h', (∀ p, Parent p a ∨ Parent p b → h p = h' p) → agree h = agree h'
  rest_reads : ∀ e, ReadsAt Parent e (rest e)

/-- The same tie seen from its other end. -/
def Tie.swap (t : Tie E V Parent) : Tie E V Parent where
  a := t.b
  b := t.a
  apart := t.apart.symm
  one := t.two
  two := t.one
  said := t.said
  agree := t.agree
  rest := t.rest
  one_reads := t.two_reads
  two_reads := t.one_reads
  one_says := t.two_says
  two_says := t.one_says
  agree_reads h h' e := t.agree_reads h h' fun p hp => e p hp.symm
  rest_reads := t.rest_reads

/-- **The rule with end a first and coin c.** End a writes the coin. End b waits for a, reads what a wrote and what a read, and writes the same answer or the other one. -/
def Tie.write (t : Tie E V Parent) (c : Bool) (e : E) (h : History E V) : Option V :=
  if e = t.a then t.one c h
  else if e = t.b then (h t.a).bind fun v => (t.one (t.said v) h).bind fun _ => t.two (t.said v ^^ !t.agree h) h
  else t.rest e h

theorem Tie.write_a (t : Tie E V Parent) (c : Bool) (h : History E V) : t.write c t.a h = t.one c h := ite_eq_left rfl

theorem Tie.write_b (t : Tie E V Parent) (c : Bool) (h : History E V) : t.write c t.b h = (h t.a).bind fun v => (t.one (t.said v) h).bind fun _ => t.two (t.said v ^^ !t.agree h) h :=
  (ite_eq_right t.apart).trans (ite_eq_left rfl)

theorem Tie.write_rest (t : Tie E V Parent) (c : Bool) {e : E} (ha : e ≠ t.a) (hb : e ≠ t.b) (h : History E V) : t.write c e h = t.rest e h := (ite_eq_right ha).trans (ite_eq_right hb)

/-- What comes before what, with end a first: parents, and for b also a and a's parents. -/
def Tie.Behind (t : Tie E V Parent) (p e : E) : Prop := Parent p e ∨ (e = t.b ∧ (p = t.a ∨ Parent p t.a))

/-- With one end first, the tie is one more link, and the rule reads nothing but what is behind. So 4.4.38 holds for it. -/
theorem Tie.write_reads (t : Tie E V Parent) (c : Bool) : ReadsParentsOnly t.Behind (t.write c) where
  waits := by
    intro e h v w p hp
    by_cases ha : e = t.a
    · subst ha; rw [t.write_a] at w
      rcases hp with hp | ⟨eb, _⟩
      · exact (t.one_reads c).waits h v w p hp
      · exact absurd eb.symm t.apart
    · by_cases hb : e = t.b
      · subst hb; rw [t.write_b] at w
        obtain ⟨u, hu, w⟩ := Option.bind_eq_some_iff.1 w
        obtain ⟨u', hu', w⟩ := Option.bind_eq_some_iff.1 w
        rcases hp with hp | ⟨_, rfl | hp⟩
        · exact (t.two_reads _).waits h v w p hp
        · exact ⟨u, hu⟩
        · exact (t.one_reads _).waits h u' hu' p hp
      · rw [t.write_rest c ha hb] at w
        rcases hp with hp | ⟨eb, _⟩
        · exact (t.rest_reads e).waits h v w p hp
        · exact absurd eb hb
  reads := by
    intro e h h' same
    by_cases ha : e = t.a
    · subst ha; rw [t.write_a, t.write_a]; exact (t.one_reads c).reads h h' fun p hp => same p (.inl hp)
    · by_cases hb : e = t.b
      · subst hb
        have one : ∀ x, t.one x h = t.one x h' := fun x => (t.one_reads x).reads h h' fun p hp => same p (.inr ⟨rfl, .inr hp⟩)
        have two : ∀ x, t.two x h = t.two x h' := fun x => (t.two_reads x).reads h h' fun p hp => same p (.inl hp)
        have ag : t.agree h = t.agree h' := t.agree_reads h h' fun p hp => hp.elim (fun hp => same p (.inr ⟨rfl, .inr hp⟩)) fun hp => same p (.inl hp)
        rw [t.write_b, t.write_b, same t.a (.inr ⟨rfl, .inl rfl⟩), ag]
        simp only [one, two]
      · rw [t.write_rest c ha hb, t.write_rest c ha hb]; exact (t.rest_reads e).reads h h' fun p hp => same p (.inl hp)

/-! ## B. Turned, not changed -/

/-- A history that already is what the rule gives when it reads it. -/
def Settled (write : E → History E V → Option V) (h : History E V) : Prop := ∀ e, h e = write e h

theorem finished_is_settled {Q : E → E → Prop} {write : E → History E V → Option V} (R : ReadsParentsOnly Q write) {l : List E} {h : History E V} (g : Grows write l h) (done : Finished write h) : Settled write h := fun e => by
  cases he : h e with
  | none => exact (done e he).symm
  | some v => exact (written_as_read R g e v he).symm

/-- A settled history holds whatever the rule grows. -/
theorem settled_holds {Q : E → E → Prop} {write : E → History E V → Option V} (R : ReadsParentsOnly Q write) {l : List E} {h H : History E V} (g : Grows write l h) (settled : Settled write H) : ∀ e v, h e = some v → H e = some v := by
  induction g with
  | start => intro e v he; cases (show (none : Option V) = some v from he)
  | @born l₀ h₀ a w grown new ready ih =>
    intro e v he
    by_cases same : e = a
    · rw [same, put_at] at he
      rw [same, settled a, ← he, ← ready]
      exact R.reads a H h₀ fun p hp => by
        obtain ⟨u, hu⟩ := R.waits a h₀ w ready p hp
        rw [hu, ih p u hu]
    · rw [put_other h₀ w same] at he; exact ih e v he

/-- **Turned, not changed.** A settled history with end a first and coin c, both ends written, is settled with end b first too, the coin turned over exactly when the ends disagree. -/
theorem turned (t : Tie E V Parent) {c : Bool} {h : History E V} (settled : Settled (t.write c) h) {v w : V} (ha : h t.a = some v) (hb : h t.b = some w) :
    Settled (t.swap.write (c ^^ !t.agree h)) h ∧ t.said v = c ∧ t.said w = (c ^^ !t.agree h) := by
  have e1 := settled t.a; rw [t.write_a, ha] at e1
  have sv := t.one_says c h v e1.symm
  have e2 := settled t.b
  rw [t.write_b, ha, hb] at e2
  have e2 : some w = t.two (c ^^ !t.agree h) h := by
    rw [e2]; show ((t.one (t.said v) h).bind fun _ => t.two (t.said v ^^ !t.agree h) h) = _
    rw [sv, ← e1]; rfl
  have sw := t.two_says _ h w e2.symm
  refine ⟨fun e => ?_, sv, sw⟩
  by_cases eb : e = t.b
  · rw [eb, hb]; exact e2.trans (t.swap.write_a _ h).symm
  · by_cases ea : e = t.a
    · rw [ea, ha]
      refine Eq.trans ?_ (t.swap.write_b _ h).symm
      show some v = (h t.b).bind fun v => (t.two (t.said v) h).bind fun _ => t.one (t.said v ^^ !t.agree h) h
      rw [hb]; show some v = (t.two (t.said w) h).bind fun _ => t.one (t.said w ^^ !t.agree h) h
      rw [sw, ← e2]; show some v = t.one ((c ^^ !t.agree h) ^^ !t.agree h) h
      rw [e1]; congr 1; cases c <;> cases t.agree h <;> rfl
    · rw [settled e, t.write_rest c ea eb]; exact (t.swap.write_rest _ eb ea h).symm

/-- A finished log grown with end a first and coin c, both ends born. -/
def IsLog (t : Tie E V Parent) (c : Bool) (h : History E V) : Prop := ∃ l, Grows (t.write c) l h ∧ Finished (t.write c) h ∧ h t.a ≠ none ∧ h t.b ≠ none

theorem IsLog.settled {t : Tie E V Parent} {c : Bool} {h : History E V} : IsLog t c h → Settled (t.write c) h := fun ⟨_, g, done, _⟩ => finished_is_settled (t.write_reads c) g done

/-- The parents of both ends are written in a log that holds both ends. -/
theorem IsLog.parents_written {t : Tie E V Parent} {c : Bool} {h : History E V} (log : IsLog t c h) (p : E) (hp : Parent p t.a ∨ Parent p t.b) : ∃ w, h p = some w := by
  have s := log.settled
  obtain ⟨_, _, _, ha, hb⟩ := log
  rcases hp with hp | hp
  · obtain ⟨v, hv⟩ := written_of_ne_none ha; exact (t.write_reads c).waits _ h v ((s _).symm.trans hv) p (.inl hp)
  · obtain ⟨v, hv⟩ := written_of_ne_none hb; exact (t.write_reads c).waits _ h v ((s _).symm.trans hv) p (.inl hp)

/-- **One log, two orders.**
Plain words: grow the log with one end first. Then grow it with the other end first, starting from the coin that end wrote. The two finished logs are one and the same: the same events, the same records.
Shape: a coin on a glass table, seen from above and from below.
Formal: if h is finished with a first and coin c, and h' with b first and coin c turned over when the ends disagree, then h' = h. -/
theorem same_log {t : Tie E V Parent} {c : Bool} {h h' : History E V} (log : IsLog t c h) (log' : IsLog t.swap (c ^^ !t.agree h) h') : h' = h := by
  have s := log.settled; have s' := log'.settled; have written := log'.parents_written
  obtain ⟨_, g, _, ha, hb⟩ := log; obtain ⟨_, g', _, hb', ha'⟩ := log'
  obtain ⟨v, hv⟩ := written_of_ne_none ha; obtain ⟨w, hw⟩ := written_of_ne_none hb
  obtain ⟨v', hv'⟩ := written_of_ne_none ha'; obtain ⟨w', hw'⟩ := written_of_ne_none hb'
  have inside := settled_holds (t.swap.write_reads _) g' (turned t s hv hw).1
  have ag : t.agree h' = t.agree h := t.agree_reads _ _ fun p hp => by
    obtain ⟨u, hu⟩ := written p hp.symm; rw [hu, inside p u hu]
  have back := (turned t.swap s' hw' hv').1
  have back : Settled (t.write c) h' := by
    have e : ((c ^^ !t.agree h) ^^ !t.agree h') = c := by rw [ag]; cases c <;> cases t.agree h <;> rfl
    rw [← e]; exact back
  have outside := settled_holds (t.write_reads c) g back
  exact funext fun e => by
    cases q : h' e with
    | some v => exact (inside e v q).symm
    | none => cases q' : h e with
      | none => rfl
      | some v => exact q.symm.trans (outside e v q')

/-! ## C. The order never shows -/

/-- **Neither end descends from the other:** some set of births holds both ends and whatever comes after them, and none of their parents. -/
def Unrelated (t : Tie E V Parent) : Prop := ∃ F : E → Prop, F t.a ∧ F t.b ∧ (∀ p e, Parent p e → F p → F e) ∧ ∀ p, Parent p t.a ∨ Parent p t.b → ¬ F p

/-- The coin doesn't show in what the ends' parents wrote, so it doesn't show in whether the ends agree. -/
theorem coin_blind {t : Tie E V Parent} (free : Unrelated t) {c c' : Bool} {h h' : History E V} (log : IsLog t c h) (log' : IsLog t c' h') : t.agree h = t.agree h' := by
  obtain ⟨F, fa, fb, up, no⟩ := free
  have s' := log'.settled; have written := log.parents_written
  obtain ⟨_, g, held⟩ := log
  have same : ∀ e v, ¬ F e → h e = some v → h' e = some v := by
    clear written held
    induction g with
    | start => intro e v _ he; cases (show (none : Option V) = some v from he)
    | @born l₀ h₀ x w grown new ready ih =>
      intro e v out he
      by_cases eq : e = x
      · have xa : x ≠ t.a := fun k => out (eq.trans k ▸ fa)
        have xb : x ≠ t.b := fun k => out (eq.trans k ▸ fb)
        rw [t.write_rest c xa xb] at ready
        rw [eq, put_at] at he
        rw [eq, s' x, t.write_rest c' xa xb, ← he, ← ready]
        exact (t.rest_reads x).reads h' h₀ fun p hp => by
          obtain ⟨u, hu⟩ := (t.rest_reads x).waits h₀ w ready p hp
          rw [hu, ih p u (fun fp => out (eq ▸ up p x hp fp)) hu]
      · rw [put_other h₀ w eq] at he; exact ih e v out he
  exact t.agree_reads _ _ fun p hp => by
    obtain ⟨u, hu⟩ := written p hp
    rw [hu, same p u (no p hp) hu]

/-- The tie with the end to be born first in place a: false for a, true for b. -/
def Tie.startAt (t : Tie E V Parent) : Bool → Tie E V Parent
  | false => t
  | true => t.swap

/-- Every start with the coin on either side. -/
def bothSides {U : Type} (starts : List U) : List (U × Bool) := starts.flatMap fun u => [(u, false), (u, true)]

/-- **A tie in a growing log: the order never shows.**
Plain words: let a log grow birth by birth, with two births tied across any distance. Which events come to exist may depend on the ends' answers, and in a single run it may depend on which end was born first. Over an even coin it never shows: every question about the finished log has the same count.
Shape: two piles of finished logs, the same logs in each.
Formal: `log u d c` is finished, for start u, with end `d` first and coin c. For any two clocks, choosing for each start (coin aside) which end is born first, and any question about the finished history, the numbers of yeses are equal. -/
theorem the_order_never_shows {U : Type} {t : U → Tie E V Parent} (free : ∀ u, Unrelated (t u)) {log : U → Bool → Bool → History E V} (grown : ∀ u d c, IsLog ((t u).startAt d) c (log u d c))
    (starts : List U) (clock clock' : U → Bool) (ask : History E V → Bool) :
    (bothSides starts).countP (fun s => ask (log s.1 (clock s.1) s.2)) = (bothSides starts).countP fun s => ask (log s.1 (clock' s.1) s.2) := by
  have one : ∀ u, (if ask (log u true false) then 1 else 0) + (if ask (log u true true) then 1 else 0) = (if ask (log u false false) then 1 else 0) + if ask (log u false true) then 1 else 0 := fun u => by
    have a0 : IsLog (t u) false (log u false false) := grown u false false
    have a1 : IsLog (t u) true (log u false true) := grown u false true
    have b : ∀ c, IsLog (t u).swap c (log u true c) := grown u true
    have ag := coin_blind (free u) a0 a1
    have e0 := same_log a0 (b _); have e1 := same_log a1 (b _)
    rw [← ag] at e1
    cases q : (t u).agree (log u false false) with
    | true => rw [q] at e0 e1; rw [show log u true false = _ from e0, show log u true true = _ from e1]
    | false => rw [q] at e0 e1; rw [show log u true true = _ from e0, show log u true false = _ from e1]; exact Nat.add_comm ..
  have any : ∀ u d, (if ask (log u d false) then 1 else 0) + (if ask (log u d true) then 1 else 0) = (if ask (log u false false) then 1 else 0) + if ask (log u false true) then 1 else 0 := fun u d => by
    cases d
    · rfl
    · exact one u
  induction starts with
  | nil => rfl
  | cons u starts ih =>
    unfold bothSides at *
    rw [List.flatMap_cons, List.countP_append, List.countP_append, ih]
    congr 1
    simp only [List.countP_cons, List.countP_nil]
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm, any u (clock u)]
    exact ((Nat.add_comm ..).trans (any u (clock' u))).symm

/-- **One run shows a disagreement, and nothing else.** With the same coin, the two finished logs are the same exactly when the ends agree. -/
theorem one_run_shows_a_disagreement {t : Tie E V Parent} {c : Bool} {h h' : History E V} (log : IsLog t c h) (log' : IsLog t.swap c h') : h' = h ↔ t.agree h = true := by
  refine ⟨fun e => ?_, fun ag => same_log log (by rw [ag]; cases c <;> exact log')⟩
  have s := log.settled; have s' := log'.settled
  obtain ⟨_, _, _, ha, hb⟩ := log
  obtain ⟨v, hv⟩ := written_of_ne_none ha; obtain ⟨w, hw⟩ := written_of_ne_none hb
  have w1 := (turned t s hv hw).2.2
  rw [e] at s'
  have w2 := (turned t.swap s' hw hv).2.1
  cases q : t.agree h with
  | true => rfl
  | false => rw [q, show t.said w = c from w2] at w1; cases c <;> cases w1

end TieInAGrowingLog
