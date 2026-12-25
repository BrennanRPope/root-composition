/-
  3.3.3.4.15 A coin nobody holds
  ==============================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_15__a-coin-nobody-holds/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. `Doing`: what a birth does to its own strands, a turn and perhaps a reading. `grown`: the log of births as a log of steps.
  B. `same_share_in_every_order`: a finished log has one share in every order of births.
  C. `a_fair_coin`, `no_guess_beats_it`, `the_record_never_settles_it`; `an_even_tie_tosses`: the first reading of an evenly tied pair is such a coin.

  Known: standard for quantum theory. See the page's Known vs new.
-/
import FusedAlgebra.Topics.Lean_3_3_3_4_13__OneRecord
import FusedAlgebra.Topics.Lean_3_3_3_4_14__OnlyTheRecordCounts

namespace CoinNobodyHolds

open AnyNumberOfSteps EvenHere SquaresHere SharedStrand OneHiddenOrder OneRecord OnlyTheRecordCounts

/-! ## A. What a birth does -/

variable {I V E W : Type} [Entries V] [DecidableEq V] [Entries (I → V)] [DecidableEq (I → V)]

/-- All the ways the strands I can stand. -/
abbrev Strands (I V : Type) [Entries (I → V)] [DecidableEq (I → V)] : World := ⟨I → V⟩

/-- An act as a table over all the ways the strands can stand. -/
def table (d : Act I V) : Tab (I → V) (I → V) := fun x y => total fun p => d.rule x p * unit (d.before x p) y

omit [Entries V] [DecidableEq V] in
theorem table_on (d : Act I V) (v : Arrows I V) (x : I → V) : (total fun y => table d x y * v y) = d.on v x := by
  show (total fun y => (total fun p => d.rule x p * unit (d.before x p) y) * v y) = total fun p => d.rule x p * v (d.before x p)
  rw [total_congr fun y => (Int.mul_comm _ _).trans (total_times _ _).symm, total_swap]
  exact total_congr fun p => (total_congr fun y => show v y * (d.rule x p * unit (d.before x p) y) = (d.rule x p * v y) * unit (d.before x p) y by constructive_ring).trans (total_unit _ _)

/-- **What a birth does:** a turn of its own strands, and perhaps a reading of one of them, with the answer it writes. -/
structure Doing (I V : Type) [Entries V] [DecidableEq V] [Entries (I → V)] [DecidableEq (I → V)] where
  act : Act I V
  scale : Int
  turns : Turn (table act) scale
  reads : Option (I × V)
  own : ∀ i p, reads = some (i, p) → act.uses i = true

/-- Does the way x agree with what was read? -/
def agrees : Option (I × V) → (I → V) → Bool
  | none, _ => true
  | some (i, p), x => decide (x i = p)

/-- Turn and reading together, as one act on the birth's own strands. -/
def Doing.whole (d : Doing I V) : Act I V where
  Way := d.act.Way
  uses := d.act.uses
  put := d.act.put
  rule x p := if agrees d.reads x = true then d.act.rule x p else 0
  own x y h := by
    have : agrees d.reads x = agrees d.reads y := by
      cases e : d.reads with
      | none => rfl
      | some r => obtain ⟨i, p⟩ := r; show decide (x i = p) = decide (y i = p); rw [h i (d.own i p e)]
    rw [this, d.act.own x y h]

/-- The birth's step, put on a log. -/
def Doing.step (d : Doing I V) (l : Log (Strands I V)) : Log (Strands I V) :=
  match d.reads with
  | none => l.turn (table d.act) d.scale d.turns
  | some (i, p) => (l.turn (table d.act) d.scale d.turns).read ⟨V⟩ (fun x => x i) p

theorem Doing.step_record (d : Doing I V) (l : Log (Strands I V)) : (d.step l).record = d.whole.on l.record := funext fun x => by
  have pull : d.whole.on l.record x = if agrees d.reads x = true then d.act.on l.record x else 0 := by
    show (total fun p => (if agrees d.reads x = true then d.act.rule x p else 0) * l.record (d.act.before x p)) = _
    by_cases h : agrees d.reads x = true
    · rw [ite_eq_left h]; exact total_congr fun p => by rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (total_congr fun p => by rw [ite_eq_right h]).trans (total_times 0 _ |>.trans (Int.zero_mul _))
  rw [pull]; unfold Doing.step
  split
  · next e => rw [e]; exact (table_on ..).trans (ite_eq_left rfl).symm
  · next i p e =>
    rw [e]; show (if x i = p then total fun y => table d.act x y * l.record y else 0) = if decide (x i = p) = true then d.act.on l.record x else 0
    rw [table_on]; by_cases h : x i = p
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right fun k => h (of_decide_eq_true k)]

theorem Doing.step_scale (d : Doing I V) (l : Log (Strands I V)) : (d.step l).scale = d.scale * l.scale := by
  unfold Doing.step; split <;> rfl

/-- **A log of births as a log of steps:** the births l, the latest first, one after the other from strands at rest at z. -/
def grown (does : E → W → Doing I V) (h : History E W) (z : I → V) (l : List E) : Log (Strands I V) :=
  l.foldr (fun e k => (h e).elim k fun w => (does e w).step k) (.rest _ z)

theorem grown_record (does : E → W → Doing I V) (h : History E W) (z : I → V) : ∀ l : List E, (grown does h z l).record = record (fun e w => (does e w).whole) h l (unit z)
  | [] => rfl
  | e :: l => by
    show ((h e).elim _ _ : Log _).record = (h e).elim _ _
    cases h e with
    | none => exact grown_record does h z l
    | some w => exact ((does e w).step_record _).trans (congrArg _ (grown_record does h z l))

theorem grown_scale (does : E → W → Doing I V) (h : History E W) (z : I → V) {l l' : List E} (p : l.Perm l') : (grown does h z l).scale = (grown does h z l').scale := by
  have one : ∀ e (k : Log (Strands I V)), ((h e).elim k fun w => (does e w).step k).scale = ((h e).elim 1 fun w => (does e w).scale) * k.scale := fun e k => by
    cases h e with
    | none => exact (Int.one_mul _).symm
    | some w => exact (does e w).step_scale k
  induction p with
  | nil => rfl
  | cons e _ ih => exact (one e _).trans ((congrArg _ ih).trans (one e _).symm)
  | swap e f l =>
    exact (one f _).trans ((congrArg _ (one e _)).trans ((Int.mul_left_comm ..).trans ((congrArg _ (one f _)).symm.trans (one e _).symm)))
  | trans _ _ a b => exact a.trans b

/-! ## B. The order never shows -/

variable {K : Type} [Lean.Grind.CommRing K]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- **The order never shows, and nothing was put in.**
Plain words: a log grows birth by birth. A birth reads its parents, and acts on its own strands. Which events come to exist may hang on the answers. Grow a finished log in any other order it allows: it comes in as many of the runs. So any question about finished logs has the same odds in every order. There is no tie among the givens, no odds, and no coin.
Formal: for a rule that reads parents only and strands that are lines of births, and any shares by which only the record counts, two finished growths have equal histories and equal shares. -/
theorem same_share_in_every_order [DecidableEq E] {Parent : E → E → Prop} {write : E → History E W → Option W} (R : ReadsParentsOnly Parent write) (does : E → W → Doing I V) {l l' : List E} {h h' : History E W}
    (g : Grows write l h) (g' : Grows write l' h') (done : Finished write h) (done' : Finished write h') (line : Lines Parent (fun e w => (does e w).whole) h) (z : I → V) (o : Shares K) :
    h' = h ∧ o.share (grown does h' z l') = o.share (grown does h z l) := by
  obtain ⟨e, same⟩ := same_record_in_every_order R (fun e w => (does e w).whole) g g' done done' line (unit z)
  subst e
  refine ⟨rfl, o.only_the_record _ _ 1 1 (by decide) (by decide) (fun x => congrArg (1 * ·) ?_) (congrArg (1 * 1 * ·) (grown_scale does h' z ?_))⟩
  · rw [grown_record, grown_record, same]
  · exact OutsideTheFuture.same_members_perm (born_once g') (born_once g) (same_events_in_every_order R g' g done' done)

/-! ## C. The coin -/

variable {X : World}

/-- A question with two answers that have as much behind them: the squares of the arrows on either side add up to the same. -/
def Balanced (l : Log X) (ask : X.Ways → Bool) : Prop := (l.read ⟨Bool⟩ ask true).squares = (l.read ⟨Bool⟩ ask false).squares

/-- **A fair coin.** Whatever a log has written before, the two answers to a balanced question come equally often. -/
theorem a_fair_coin (o : Shares K) (l : Log X) {ask : X.Ways → Bool} (even : Balanced l ask) (x y : Bool) : o.share (l.read ⟨Bool⟩ ask x) = o.share (l.read ⟨Bool⟩ ask y) := by
  obtain ⟨u, each⟩ := answers_by_squares o l
  have : o.share (l.read ⟨Bool⟩ ask true) = o.share (l.read ⟨Bool⟩ ask false) := by rw [each, each, show (l.read ⟨Bool⟩ ask true).squares = _ from even]
  cases x <;> cases y <;> first | rfl | exact this | exact this.symm

/-- **Nothing else has read it.**
Plain words: let anyone guess the answer from everything the log holds so far, by any rule. The guess is right in half of the runs, never more.
Formal: for logs l i, each with a balanced question, and any guess made from i: twice the share of the runs in which the guess is right is the share of all the runs. -/
theorem no_guess_beats_it {ι : Type} (o : Shares K) (l : ι → Log X) (ask : ι → X.Ways → Bool) (even : ∀ i, Balanced (l i) (ask i)) (guess : ι → Bool) (pasts : List ι) :
    let right := (pasts.map fun i => o.share ((l i).read ⟨Bool⟩ (ask i) (guess i))).foldr (· + ·) 0
    right + right = (pasts.map fun i => o.share (l i)).foldr (· + ·) 0 := by
  have one : ∀ i, o.share ((l i).read ⟨Bool⟩ (ask i) (guess i)) + o.share ((l i).read ⟨Bool⟩ (ask i) (guess i)) = o.share (l i) := fun i => by
    have s : o.share ((l i).read ⟨Bool⟩ (ask i) false) + (o.share ((l i).read ⟨Bool⟩ (ask i) true) + 0) = o.share (l i) := o.splits (l i) ⟨Bool⟩ (ask i)
    rw [← s, a_fair_coin o (l i) (even i) false (guess i), a_fair_coin o (l i) (even i) true (guess i)]; constructive_ring
  intro right
  show (pasts.map _).foldr _ 0 + (pasts.map _).foldr _ 0 = _
  induction pasts with
  | nil => show (0 : K) + 0 = 0; constructive_ring
  | cons i t ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, ← one i, ← ih]; constructive_ring

/-- **The record never settles it.** If the log so far left no room for one of the two answers, no run would go that way at all. -/
theorem the_record_never_settles_it (o : Shares K) (l : Log X) {ask : X.Ways → Bool} (even : Balanced l ask) {x : Bool} (settled : o.share (l.read ⟨Bool⟩ ask x) = 0) : o.share l = 0 := by
  have s : o.share (l.read ⟨Bool⟩ ask false) + (o.share (l.read ⟨Bool⟩ ask true) + 0) = o.share l := o.splits l ⟨Bool⟩ ask
  rw [← s, a_fair_coin o l even false x, a_fair_coin o l even true x, settled]; constructive_ring

/-- The turn g on the first of two parts, the second left alone. -/
def onFirst {A B : World} (g : Tab A.Ways A.Ways) : Tab (A.with B).Ways (A.with B).Ways := fun x y => g x.1 y.1 * unit x.2 y.2

theorem onFirst_turns {A B : World} {g : Tab A.Ways A.Ways} {r : Int} (hg : Turn g r) : Turn (onFirst (B := B) g) r := by
  have half : ∀ {g : Tab A.Ways A.Ways}, Turn g r → times (onFirst (B := B) g) (transpose (onFirst g)) = scaled r still := fun {g} hg => funext fun x => funext fun z => by
    refine (total_pair _).trans ((total_congr fun a => ?_).trans ((total_times (unit z.2 x.2) fun a => g x.1 a * g z.1 a).trans ?_))
    · exact (total_congr fun b => show (g x.1 a * unit x.2 b) * (g z.1 a * unit z.2 b) = (g x.1 a * g z.1 a * unit z.2 b) * unit x.2 b by constructive_ring).trans ((total_unit _ _).trans (Int.mul_comm ..))
    · show unit z.2 x.2 * (times g (transpose g)) x.1 z.1 = r * unit z x
      rw [hg.rows, ← unit_pair z.1 z.2 x]; show _ * (r * unit z.1 x.1) = _; constructive_ring
  have flip : transpose (onFirst (B := B) g) = onFirst (transpose g) := funext fun x => funext fun y => congrArg (g y.1 x.1 * ·) (unit_comm ..)
  refine ⟨hg.positive, half hg, ?_⟩
  have := half hg.transpose; rw [← flip] at this; exact this

/-- **An evenly tied pair tosses a fair coin.** Its table is a turn. Read one end first, at any setting g: every answer has as much behind it, so all come equally often. The coin that 3.3.3.4.12 put into the start is what the first reading finds.
Formal: l holds the table t of two strands, t and g are turns; every answer p of the end turned by g has the same share. -/
theorem an_even_tie_tosses {A B : World} (o : Shares K) (l : Log (A.with B)) {t : Tab A.Ways B.Ways} {q r : Int} (tied : Turn t q) (holds : ∀ x, l.record x = t x.1 x.2) {g : Tab A.Ways A.Ways} (hg : Turn g r) (p p' : A.Ways) :
    o.share ((l.turn (onFirst g) r (onFirst_turns hg)).read A (fun x => x.1) p) = o.share ((l.turn (onFirst g) r (onFirst_turns hg)).read A (fun x => x.1) p') := by
  let k := l.turn (onFirst g) r (onFirst_turns hg)
  obtain ⟨u, each⟩ := answers_by_squares o k
  have entry : ∀ a b, k.record (a, b) = times g t a b := fun a b => by
    refine (total_pair _).trans (total_congr fun c => ?_)
    exact (total_congr fun d => show (g a c * unit b d) * l.record (c, d) = (g a c * t c d) * unit b d by rw [holds]; constructive_ring).trans (total_unit _ _)
  have row : ∀ p, (k.read A (fun x => x.1) p).squares = q * r := fun p => by
    refine (total_pair _).trans ((total_congr fun a => ?_).trans ((total_unit (fun a => total fun b => times g t a b * times g t a b) p).trans ?_))
    · show (total fun b => (if a = p then k.record (a, b) else 0) * (if a = p then k.record (a, b) else 0)) = _
      unfold unit; by_cases e : a = p
      · rw [ite_eq_left e, Int.mul_one]; exact total_congr fun b => by rw [ite_eq_left e, entry]
      · rw [ite_eq_right e, Int.mul_zero]; exact (total_congr fun b => by rw [ite_eq_right e]).trans ((total_times 0 fun _ => 0).trans (Int.zero_mul _))
    · refine (congrFun (congrFun (hg.times tied).rows p) p).trans ?_
      show q * r * unit p p = _; unfold unit; rw [ite_eq_left rfl, Int.mul_one]
  show o.share (k.read A _ p) = o.share (k.read A _ p')
  rw [each, each, row, row]

end CoinNobodyHolds
