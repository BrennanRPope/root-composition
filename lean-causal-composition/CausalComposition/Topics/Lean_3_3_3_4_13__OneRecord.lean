/-
  3.3.3.4.13 One record, and nothing reaches across
  =================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_13__one-record-nothing-reaches/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The log is 4.4.38's, grown birth by birth; every birth reads its parents only. The record is 3.3.3.4.10's: an arrow for each way the values can stand on all strands together. A birth acts on its own strands only.
  A. `same_record_in_every_order`: two orders in which one finished log can grow leave the same events and the same record.
  B. `both_read`: two strands read, in either order, leave the entries of one table.
  C. `a_tie_nobody_put_in`: from strands at rest, one meeting; then what one end can write hangs on what the other wrote, and no answers fixed beforehand fit.

  Known: standard for quantum circuits; the example in C is Hardy's (1993). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_10__SharedStrand
import CausalComposition.Topics.Lean_4_4_38__OneHiddenOrder

namespace OneRecord

open EvenHere SquaresHere SharedStrand OneHiddenOrder

/-! ## A. The record doesn't know the order -/

variable {I V E W : Type} [DecidableEq E] {Parent : E → E → Prop} {write : E → History E W → Option W}

/-- What happened before what: parents, their parents, and so on. -/
abbrev Before (Parent : E → E → Prop) : E → E → Prop := Relation.TransGen Parent

/-- **The record of a log:** the births l, the latest first, act on the arrows v one after the other. `act e w` is what birth e does when it has written w. A birth that never happened does nothing. -/
def record (act : E → W → Act I V) (h : History E W) (l : List E) (v : Arrows I V) : Arrows I V := l.foldr (fun e u => (h e).elim u fun w => (act e w).on u) v

/-- **A strand is a line of births:** of two births of the log that act on one strand, one is an ancestor of the other. -/
def Lines (Parent : E → E → Prop) (act : E → W → Act I V) (h : History E W) : Prop :=
  ∀ e e' w w' i, h e = some w → h e' = some w' → (act e w).uses i = true → (act e' w').uses i = true → e = e' ∨ Before Parent e e' ∨ Before Parent e' e

/-- In a birth order, no birth comes before one of its ancestors. -/
theorem ancestors_come_first (R : ReadsParentsOnly Parent write) {l : List E} {h : History E W} (g : Grows write l h) : WriteOrder.Legal (Before Parent) l.reverse := by
  refine List.pairwise_reverse.2 ?_
  induction g with
  | start => exact .nil
  | @born l₀ h₀ a w grown new ready ih =>
    refine List.pairwise_cons.2 ⟨fun y hy behind => ?_, ih⟩
    have closed : ∀ {p e}, Parent p e → e ∈ l₀ → p ∈ l₀ := fun {p e} hp he => by
      obtain ⟨v, hv⟩ := written_of_ne_none ((born_iff_written grown e).1 he)
      obtain ⟨u, hu⟩ := R.waits e h₀ v (written_as_read R grown e v hv) p hp
      exact (born_iff_written grown p).2 fun n => by rw [hu] at n; cases n
    have all : ∀ {y}, Before Parent a y → y ∈ l₀ → a ∈ l₀ := fun b => by
      induction b with
      | single hp => exact closed hp
      | tail _ hp ih => exact fun he => ih (closed hp he)
    exact (born_iff_written grown a).1 (all behind hy) new

/-- **One record in every order.**
Plain words: a log grows birth by birth. A birth reads its parents, and acts on its own strands; it is never told what a far one wrote. Grow the log in any other order it allows. The same events happen, they write the same words, and the record of all strands together is the same.
Shape: many hands weaving one cloth, each at its own threads. The finished cloth doesn't say who went first.
Formal: under `ReadsParentsOnly` and `Lines`, two finished logs of one rule have equal histories and equal records, from any start v. -/
theorem same_record_in_every_order (R : ReadsParentsOnly Parent write) (act : E → W → Act I V) {l l' : List E} {h h' : History E W} (g : Grows write l h) (g' : Grows write l' h') (done : Finished write h) (done' : Finished write h')
    (line : Lines Parent act h) (v : Arrows I V) : h' = h ∧ record act h' l' v = record act h l v := by
  have e := same_history_in_every_order R g' g done' done
  subst e; refine ⟨rfl, ?_⟩
  let step (u : Arrows I V) (e : E) : Arrows I V := (h' e).elim u fun w => (act e w).on u
  have two : ∀ x y u, x ≠ y → ¬ Before Parent x y → ¬ Before Parent y x → step (step u x) y = step (step u y) x := fun x y u s xy yx => by
    show (h' y).elim ((h' x).elim u fun w => (act x w).on u) (fun w' => (act y w').on ((h' x).elim u fun w => (act x w).on u)) =
      (h' x).elim ((h' y).elim u fun w => (act y w).on u) fun w => (act x w).on ((h' y).elim u fun w => (act y w).on u)
    cases hx : h' x with
    | none => cases h' y <;> rfl
    | some w => cases hy : h' y with
      | none => rfl
      | some w' => exact acts_swap (fun i u u' => (line y x w' w i hy hx u u').elim (fun k => s k.symm) fun k => k.elim yx xy) u
  have swap : WriteOrder.SwapChangesNothing (Before Parent) fun m : List E => m.foldl step v := fun m x y r xy yx => by
    show (m ++ x :: y :: r).foldl step v = (m ++ y :: x :: r).foldl step v
    rw [List.foldl_append, List.foldl_append]
    refine congrArg (r.foldl step) ?_
    by_cases s : x = y
    · rw [s]
    · exact two x y _ s xy yx
  have := WriteOrder.legal_orders_agree swap l'.reverse l.reverse [] (ancestors_come_first R g') (ancestors_come_first R g)
    ((List.reverse_perm l').trans ((OutsideTheFuture.same_members_perm (born_once g') (born_once g) (same_events_in_every_order R g' g done' done)).trans (List.reverse_perm l).symm))
  rw [List.nil_append, List.nil_append] at this
  show l'.foldr _ v = l.foldr _ v
  rw [← List.foldl_reverse, ← List.foldl_reverse]; exact this

/-! ## B. A reading -/

variable [DecidableEq I] [Entries V] [DecidableEq V]

/-- **A reading of strand i,** at setting g, that writes the answer p: turn the strand by g, and keep the arrows that stand at p. It touches strand i and is handed nothing else. -/
def look (i : I) (g : Tab V V) (p : V) : Act I V where
  Way := V
  uses k := decide (k = i)
  put r _ := r
  rule x r := AnyNumberOfSteps.unit p (x i) * g p r
  own x y h := by rw [h i (decide_eq_true rfl)]

theorem look_on (i : I) (g : Tab V V) (p : V) (v : Arrows I V) (x : I → V) : (look i g p).on v x = AnyNumberOfSteps.unit p (x i) * total fun r => g p r * v (put x i r) := by
  rw [← total_times]
  exact total_congr fun r => by
    have : (look i g p).before x r = put x i r := funext fun k => by
      by_cases e : k = i
      · exact (ite_eq_left (decide_eq_true e)).trans (ite_eq_left e).symm
      · exact (ite_eq_right fun d => e (of_decide_eq_true d)).trans (ite_eq_right e).symm
    show AnyNumberOfSteps.unit p (x i) * g p r * v ((look i g p).before x r) = _
    rw [this]; constructive_ring

/-- **Both ends read.** Whichever is read first, the arrow left at the two answers p and q is the entry (p, q) of the one table g · v · fᵀ, and nothing is left anywhere else. So the second reading finds what the first left of one table, though no word went from one to the other. -/
theorem both_read {i j : I} (apart : j ≠ i) (g f : Tab V V) (p q : V) (v : Arrows I V) (x : I → V) :
    (look i g p).on ((look j f q).on v) x = (AnyNumberOfSteps.unit p (x i) * AnyNumberOfSteps.unit q (x j)) * times (times g fun r s => v (put (put x i r) j s)) (transpose f) p q ∧
    (look j f q).on ((look i g p).on v) x = (look i g p).on ((look j f q).on v) x := by
  refine ⟨?_, congrFun (acts_swap (fun k a b => apart ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))) v) x⟩
  rw [look_on, times_assoc]
  show _ = _ * total fun r => g p r * total fun s => v (put (put x i r) j s) * f q s
  rw [Int.mul_assoc]
  refine congrArg _ (Eq.trans (total_congr fun r => ?_) (total_times ..))
  rw [look_on, put_there _ _ apart, total_congr fun s => Int.mul_comm (f q s) _]; constructive_ring

/-! ## C. A tie nobody put in -/

/-- Something can still be written: some arrow is live. A record of nothing but zeros belongs to no log. -/
def Live (v : Arrows I V) : Prop := ∃ x, v x ≠ 0

/-- Two strands at rest: one live arrow, each strand at its own zero. No tie. -/
def atRest : Arrows Bool Bool := fun x => AnyNumberOfSteps.unit false (x false) * AnyNumberOfSteps.unit false (x true)

/-- The two settings an end may choose: read as it stands, or turned by an eighth of a circle. -/
def setting : Bool → Tab Bool Bool
  | false => still
  | true => fun a b => if a && b then -1 else 1

/-- What the meeting leaves: three equal arrows, and none where both say yes. -/
def three : Tab Bool Bool := fun a b => if a && b then 0 else 1

/-- The record after the end `false` reads at setting s and writes p, and then the end `true` reads at t and writes q. -/
def after (m : Meeting Bool Bool) (s t p q : Bool) : Arrows Bool Bool := (look true (setting t) q).on ((look false (setting s) p).on (m.on atRest))

/-- **A tie nobody put in.**
Plain words: two strands at rest meet once and part. Each end is read on its own, and is handed nothing from the other. Still, once one end has written yes the other can't; had it written no, the other could. And no list of answers fixed beforehand, one for each end and setting, fits what the record allows and what it forbids.
Shape: one cloth cut by two people. Where the first cut goes decides what is left for the second.
Formal: for some meeting (a turn), whichever end is read first: (1) at the plain settings, yes after yes is dead, yes after no is live; (2) if answers a s and b t are live together at all four pairs of settings, then a and b are not both yes at the turned settings, though that is live. -/
theorem a_tie_nobody_put_in : ∃ m : Meeting Bool Bool,
    (∀ s t p q, (look false (setting s) p).on ((look true (setting t) q).on (m.on atRest)) = after m s t p q) ∧
    ¬ Live (after m false false true true) ∧ Live (after m false false false true) ∧
    Live (after m true true true true) ∧ ∀ a b : Bool → Bool, (∀ s t, Live (after m s t (a s) (b t))) → ¬ (a true = true ∧ b true = true) := by
  obtain ⟨rule, q, turn, col⟩ := every_tie_from_one_meeting (t := three) (a := false) (b := false) (by decide)
  let m : Meeting Bool Bool := ⟨false, true, by decide, rule, q, turn⟩
  have left : m.on atRest = fun x => three (x false) (x true) := funext fun x => by
    have : ∀ p, rule (x false, x true) p * atRest (m.set x p) = rule (x false, x true) p * AnyNumberOfSteps.unit (false, false) p := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
    exact (total_congr this).trans ((total_unit _ _).trans (col _))
  have reads : ∀ s t p q x, after m s t p q x = (AnyNumberOfSteps.unit p (x false) * AnyNumberOfSteps.unit q (x true)) * times (times (setting s) three) (transpose (setting t)) p q := fun s t p q x => by
    have := both_read (i := false) (j := true) (by decide) (setting s) (setting t) p q (m.on atRest) x
    unfold after; rw [this.2, this.1, left]; rfl
  have live : ∀ s t p q, Live (after m s t p q) ↔ times (times (setting s) three) (transpose (setting t)) p q ≠ 0 := fun s t p q => by
    refine ⟨fun ⟨x, h⟩ z => h (by rw [reads, z, Int.mul_zero]), fun h => ⟨fun i => if i then q else p, ?_⟩⟩
    rw [reads]; intro z; apply h
    have one : ∀ c : Bool, AnyNumberOfSteps.unit c c = 1 := fun c => ite_eq_left rfl
    rw [show (AnyNumberOfSteps.unit p (if false = true then q else p) : Int) = 1 from one p, show (AnyNumberOfSteps.unit q (if true = true then q else p) : Int) = 1 from one q, Int.one_mul, Int.one_mul] at z
    exact z
  refine ⟨m, fun s t p q => funext fun x => ((both_read (by decide) _ _ p q (m.on atRest) x).2).symm, fun h => (live ..).1 h (by decide), (live ..).2 (by decide), (live ..).2 (by decide), fun a b h ⟨ha, hb⟩ => ?_⟩
  have h1 := (live ..).1 (h true false); have h2 := (live ..).1 (h false true); have h3 := (live ..).1 (h false false)
  rw [ha] at h1; rw [hb] at h2
  revert h1 h2 h3; cases a false <;> cases b false <;> decide

end OneRecord
