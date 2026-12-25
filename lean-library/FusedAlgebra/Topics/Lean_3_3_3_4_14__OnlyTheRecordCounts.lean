/-
  3.3.3.4.14 If only the record counts, the odds are the squares
  ==============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_14__only-the-record-counts/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. `Log`: steps on one record. Turns, fresh strands at rest, readings.
  B. `Shares`: how the runs divide over the logs. A reading splits, no other step does, and only the record counts.
  C. `zero_never_happens`, `one_arrow_alone`, `cells`: the pieces.
  D. `odds_are_squares`: the share of a log is the sum of its squared arrows over its scale. `squares_are_shares`: and the squares do obey the rules.

  Known: Everett (1957), Gleason (1957), Zurek (2003). See the page's Known vs new.
-/
import FusedAlgebra.Topics.Lean_3_3_3_4_8__SquaresHere
import FusedAlgebra.Topics.Lean_3_3_3_4_10__SharedStrand
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace OnlyTheRecordCounts

open AnyNumberOfSteps EvenHere SquaresHere

/-! ## A. A log and its record -/

/-- The ways that some strands can stand, listed once each. -/
structure World where
  Ways : Type
  [list : Entries Ways]
  [same : DecidableEq Ways]

attribute [instance] World.list World.same

/-- The strands of X together with those of Y. -/
abbrev World.with (X Y : World) : World := ⟨X.Ways × Y.Ways⟩

/-- **A log of steps on one record.** It starts at rest. A turn mixes the arrows and keeps squares, up to its scale; it may join any strands. A fresh strand comes in at rest. A reading asks a question about how the strands stand, writes one answer, and keeps the arrows that agree with it. -/
inductive Log : World → Type 1
  | rest (X : World) (z : X.Ways) : Log X
  | turn {X : World} (l : Log X) (M : Tab X.Ways X.Ways) (q : Int) (turns : Turn M q) : Log X
  | fresh {X : World} (l : Log X) (Y : World) (y : Y.Ways) : Log (X.with Y)
  | read {X : World} (l : Log X) (A : World) (ask : X.Ways → A.Ways) (a : A.Ways) : Log X

/-- The record: an arrow for each way the strands can stand. -/
def Log.record : {X : World} → Log X → X.Ways → Int
  | _, .rest _ z => unit z
  | _, .turn l M _ _ => fun x => total fun y => M x y * l.record y
  | _, .fresh l _ y => fun p => l.record p.1 * unit y p.2
  | _, .read l _ ask a => fun x => if ask x = a then l.record x else 0

/-- The scales of the turns, multiplied. With whole-number turns the arrows grow; this keeps the account. -/
def Log.scale : {X : World} → Log X → Int
  | _, .rest .. => 1
  | _, .turn l _ q _ => q * l.scale
  | _, .fresh l .. => l.scale
  | _, .read l .. => l.scale

/-- The squares of the arrows, added up. -/
def Log.squares {X : World} (l : Log X) : Int := total fun x => l.record x * l.record x

/-! ## B. Shares -/

variable {K : Type} [Lean.Grind.CommRing K]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- The sum over all entries, of shares. -/
def addUp {A : Type} [Entries A] (f : A → K) : K := ((Entries.list : List A).map f).foldr (· + ·) 0

/-- **How the runs divide over the logs.** A share says how large a part of the runs go that way; its values may be in any commutative ring, such as fractions.
`splits`: each run through a reading writes one answer. `turns` and `waits`: a step that writes no answer sends every run on.
`only_the_record`: two logs that leave the same record, up to its scale, have the same share. Nothing says that a share is positive, how it depends on the record, or that a zero arrow has none. -/
structure Shares (K : Type) [Lean.Grind.CommRing K] where
  share : {X : World} → Log X → K
  splits : ∀ {X : World} (l : Log X) (A : World) (ask : X.Ways → A.Ways), addUp (fun a => share (l.read A ask a)) = share l
  turns : ∀ {X : World} (l : Log X) (M : Tab X.Ways X.Ways) (q : Int) (t : Turn M q), share (l.turn M q t) = share l
  waits : ∀ {X : World} (l : Log X) (Y : World) (y : Y.Ways), share (l.fresh Y y) = share l
  only_the_record : ∀ {X : World} (l l' : Log X) (m n : Int), 0 < m → 0 < n → (∀ x, m * l.record x = n * l'.record x) → m * m * l.scale = n * n * l'.scale → share l = share l'

/-! ## C. The pieces -/

theorem addUp_congr {A : Type} [Entries A] {f g : A → K} (h : ∀ a, f a = g a) : addUp f = addUp g := congrArg addUp (funext h)

/-- Whole numbers times one share add up as whole numbers. -/
theorem addUp_times {A : Type} [Entries A] (f : A → Int) (u : K) : addUp (fun a => (f a : K) * u) = ((total f : Int) : K) * u := by
  unfold addUp total
  induction (Entries.list : List A) with
  | nil => show (0 : K) = ((0 : Int) : K) * u; rw [Lean.Grind.Ring.intCast_zero]; exact (Lean.Grind.Semiring.zero_mul u).symm
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons, OrderedFieldFacts.intCast_add]
    exact (Lean.Grind.Semiring.right_distrib ..).symm

/-- **A zero arrow never happens.**
Plain words: a log with nothing on its record. Look at a fresh strand beside it. Both answers leave nothing too, so each has the share of the whole: twice the share is the share, and it is none.
Formal: if every arrow of l is 0 then share l = 0. -/
theorem zero_never_happens (o : Shares K) {X : World} (l : Log X) (dead : ∀ x, l.record x = 0) : o.share l = 0 := by
  let Two : World := ⟨Bool⟩
  let f : Log (X.with Two) := l.fresh Two false
  have fd : ∀ p, f.record p = 0 := fun p => (congrArg (· * unit false p.2) (dead p.1)).trans (Int.zero_mul _)
  have each : ∀ b : Two.Ways, o.share (f.read Two (fun p => p.2) b) = o.share f := fun b => o.only_the_record _ _ 1 1 (by decide) (by decide)
    (fun p => by show 1 * (if p.2 = b then f.record p else 0) = _; rw [fd, ite_self]) rfl
  have two := o.splits f Two fun p => p.2
  rw [addUp_congr each, o.waits] at two
  have two : o.share l + (o.share l + 0) = o.share l := two
  have : o.share l = (o.share l + (o.share l + 0)) - o.share l := by constructive_ring
  rw [two] at this; rw [this]; constructive_ring

/-- **One arrow alone:** two logs whose records hold one arrow each have the same share, wherever the arrow stands, if they fit in scale. Shape: the arrow is carried from one place to the other. -/
theorem one_arrow_alone (o : Shares K) {X : World} {k r : Log X} {c d : X.Ways} {L N : Int} (hL : 0 < L) (hN : 0 < N) (hk : ∀ x, k.record x = L * unit c x) (hr : ∀ x, r.record x = N * unit d x) (fit : N * N * k.scale = L * L * r.scale) :
    o.share k = o.share r := by
  have t : Turn (renamed (exchange c d) still) 1 := still_turns.renamed (exchange_back c d)
  refine (o.turns k _ 1 t).symm.trans (o.only_the_record _ _ N L hN hL (fun x => ?_) (by show N * N * (1 * k.scale) = _; rw [Int.one_mul, fit]))
  have moved : (total fun y => still (exchange c d x) y * k.record y) = L * unit d x := by
    rw [total_congr fun y => show still (exchange c d x) y * k.record y = (L * unit c y) * unit (exchange c d x) y by rw [hk]; show unit y (exchange c d x) * _ = _; rw [unit_comm y]; constructive_ring, total_unit]
    have : exchange c d d = c := by
      unfold exchange; by_cases e : d = c
      · exact (ite_eq_left e).trans e
      · exact (ite_eq_right e).trans (ite_eq_left rfl)
    exact congrArg _ ((congrArg (unit · _) this.symm).trans (unit_renamed (exchange_back c d) x d))
  show N * (total fun y => still (exchange c d x) y * k.record y) = _
  rw [moved, hr]; constructive_ring

variable {X S : World}

/-- Room beside X: one place at rest, and for each s as many cells as the square of n s. -/
abbrev room (n : S.Ways → Int) : World := ⟨Fin 1 ⊕ Cell n⟩

/-- The arrow at x, cut into unit cells: 1 on each cell of s beside x. -/
def cut (n : S.Ways → Int) (x : X.Ways) (s : S.Ways) (p : (X.with (room n)).Ways) : Int := match p.2 with
  | .inl _ => 0
  | .inr c => unit x p.1 * unit s c.1

theorem unit_twice {A : Type} [DecidableEq A] (a b : A) : unit a b * unit a b = unit a b := by
  unfold unit; by_cases h : b = a
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]; rfl

theorem unit_pair {A B : Type} [DecidableEq A] [DecidableEq B] (a : A) (b : B) (p : A × B) : unit a p.1 * unit b p.2 = unit (a, b) p := by
  obtain ⟨x, y⟩ := p
  unfold unit; by_cases h : x = a
  · by_cases k : y = b
    · rw [ite_eq_left h, ite_eq_left k, ite_eq_left (by rw [h, k])]; rfl
    · rw [ite_eq_right k, ite_eq_right fun e => k (Prod.mk.inj e).2, Int.mul_zero]
  · rw [ite_eq_right h, ite_eq_right fun e => h (Prod.mk.inj e).1, Int.zero_mul]

private theorem square_positive {n : Int} (live : n ≠ 0) : 0 < n * n := by
  rcases Int.lt_or_lt_of_ne live with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

theorem cut_twice (n : S.Ways → Int) (x : X.Ways) (s : S.Ways) (p) : cut (X := X) n x s p * cut n x s p = cut n x s p := by
  obtain ⟨y, q | c⟩ := p
  · rfl
  · show (unit x y * unit s c.1) * (unit x y * unit s c.1) = unit x y * unit s c.1
    rw [show (unit x y * unit s c.1) * (unit x y * unit s c.1) = (unit x y * unit x y) * (unit s c.1 * unit s c.1) by constructive_ring, unit_twice, unit_twice]

/-- The cells of s are as many as the square of its arrow. -/
theorem cut_total (n : S.Ways → Int) (x : X.Ways) (s : S.Ways) : total (cut (X := X) n x s) = n s * n s := by
  refine (total_pair _).trans ((total_congr fun y => ?_).trans (total_unit (fun _ => n s * n s) x))
  refine (total_sum _).trans ?_
  show (total fun _ : Fin 1 => (0 : Int)) + (total fun c : Cell n => unit x y * unit s c.1) = _
  rw [total_const, total_sigma, total_congr fun r => (total_const (unit x y * unit s r)).trans (by rw [Int.natAbs_mul_self, ← Int.mul_assoc]), total_unit]
  constructive_ring

/-- **One arrow, cut into cells.**
Plain words: one arrow of length n, and beside it fresh strands at rest. One turn spreads it over n squared equal arrows of length one. No answer is written, so the share stays.
Shape: a square of side n, cut into its unit squares. -/
theorem cut_open (o : Shares K) (n : S.Ways → Int) {k : Log X} {x : X.Ways} {s : S.Ways} (live : n s ≠ 0) (alone : ∀ y, k.record y = n s * unit x y) :
    ∃ r : Log (X.with (room n)), o.share r = o.share k ∧ (∀ p, r.record p = (n s * n s) * cut n x s p) ∧ r.scale = (n s * n s) * (n s * n s) * k.scale := by
  let f := k.fresh (room n) (.inl 0)
  have one : ∀ i j : Fin 1, unit i j = 1 := fun i j => ite_eq_left (Subsingleton.elim ..)
  have at_rest : ∀ p, f.record p = n s * unit (x, .inl 0) p := fun p => by show k.record p.1 * _ = _; rw [alone, Int.mul_assoc]; exact congrArg _ (unit_pair x (Sum.inl 0) p)
  have pos := square_positive live
  obtain ⟨F, turn, onto⟩ := turn_onto (S := Fin 1) (a := fun _ p => f.record p) (b := fun _ p => cut n x s p) (w := fun _ => n s * n s) (k := fun _ => 1) pos
    (fun i j => by
      show (total fun p => f.record p * f.record p) = n s * n s * unit j i
      rw [one, Int.mul_one]
      exact (total_congr fun p => by rw [at_rest, show ∀ u : Int, n s * u * (n s * u) = n s * n s * (u * u) from fun u => by constructive_ring, unit_twice]).trans (total_unit (fun _ => n s * n s) _))
    (fun i j => by show (total fun p => cut n x s p * cut n x s p) = _; rw [one, total_congr (cut_twice n x s), cut_total, Int.mul_one])
    (fun i j => by
      show (total fun p => f.record p * cut n x s p) = 0
      rw [total_congr fun p => show f.record p * cut n x s p = 0 * 0 by
        rw [at_rest]; obtain ⟨y, q | c⟩ := p
        · show _ * 0 = _; rw [Int.mul_zero]; rfl
        · rw [← unit_pair]; show n s * (unit x y * 0) * _ = _; rw [Int.mul_zero, Int.mul_zero, Int.zero_mul]; rfl, total_times, Int.zero_mul])
    (fun _ => Int.one_mul _)
  refine ⟨f.turn F _ turn, (o.turns ..).trans (o.waits ..), fun p => ?_, rfl⟩
  refine Eq.trans ?_ (congrFun (congrFun onto 0) p)
  exact total_congr fun q => Int.mul_comm ..

/-- **An arrow is worth its square.** With r a log that holds one arrow, of any length L, in the room beside X: a log k that holds the one arrow n s has n s squared times the share of r, if r's scale is L squared times k's. -/
theorem worth_its_square (o : Shares K) (n : S.Ways → Int) {k : Log X} {x : X.Ways} {s : S.Ways} (alone : ∀ y, k.record y = n s * unit x y) {r : Log (X.with (room n))} {c} {L : Int} (pos : 0 < L)
    (hr : ∀ p, r.record p = L * unit c p) (fit : r.scale = L * L * k.scale) : o.share k = ((n s * n s : Int) : K) * o.share r := by
  by_cases live : n s = 0
  · rw [zero_never_happens o k fun y => by rw [alone, live, Int.zero_mul], live, Int.zero_mul, Lean.Grind.Ring.intCast_zero]; exact (Lean.Grind.Semiring.zero_mul _).symm
  · obtain ⟨t, same, arrows, scale⟩ := cut_open o n live alone
    have pos' := square_positive live
    rw [← same, ← o.splits t (X.with (room n)) id, ← cut_total n x s, ← addUp_times]
    refine addUp_congr fun d => ?_
    have only : ∀ p, (t.read (X.with (room n)) id d).record p = (n s * n s) * (cut n x s d * unit d p) := fun p => by
      show (if p = d then t.record p else 0) = _
      by_cases e : p = d
      · rw [ite_eq_left e, arrows, e]; unfold unit; rw [ite_eq_left rfl, Int.mul_one]
      · rw [ite_eq_right e]; unfold unit; rw [ite_eq_right e, Int.mul_zero, Int.mul_zero]
    have two : cut n x s d = 0 ∨ cut n x s d = 1 := by
      have := cut_twice n x s d
      by_cases z : cut n x s d = 0
      · exact .inl z
      · exact .inr (Int.eq_of_mul_eq_mul_right z (this.trans (Int.one_mul _).symm))
    rcases two with z | z
    · rw [zero_never_happens o _ fun p => by rw [only, z, Int.zero_mul, Int.mul_zero], z, Lean.Grind.Ring.intCast_zero]; exact (Lean.Grind.Semiring.zero_mul _).symm
    · rw [one_arrow_alone o pos' pos (fun p => by rw [only, z, Int.one_mul]) hr (by show L * L * t.scale = _; rw [scale, fit]; constructive_ring), z, Lean.Grind.Ring.intCast_one]; exact (Lean.Grind.Semiring.one_mul _).symm

/-! ## D. The squares -/

/-- The strands of a log as they stood at rest. -/
def Log.origin : {X : World} → Log X → X.Ways
  | _, .rest _ z => z
  | _, .turn l .. => l.origin
  | _, .fresh l _ y => (l.origin, y)
  | _, .read l .. => l.origin

/-- The same log with its readings left out. -/
def Log.unread : {X : World} → Log X → Log X
  | _, .rest X z => .rest X z
  | _, .turn l M q t => .turn l.unread M q t
  | _, .fresh l Y y => .fresh l.unread Y y
  | _, .read l .. => l.unread

theorem unread_scale : ∀ {X : World} (l : Log X), l.unread.scale = l.scale
  | _, .rest .. => rfl
  | _, .turn l _ q _ => congrArg (q * ·) (unread_scale l)
  | _, .fresh l .. => unread_scale l
  | _, .read l .. => unread_scale l

/-- Every run goes through a log without readings. -/
theorem unread_share (o : Shares K) : ∀ {X : World} (l : Log X), o.share l.unread = o.share (.rest X l.origin)
  | _, .rest .. => rfl
  | _, .turn l .. => (o.turns ..).trans (unread_share o l)
  | _, .read l .. => unread_share o l
  | _, .fresh l Y y => (o.waits ..).trans ((unread_share o l).trans ((o.waits (.rest _ l.origin) Y y).symm.trans (o.only_the_record _ _ 1 1 (by decide) (by decide) (fun p => by
      show 1 * (unit l.origin p.1 * unit y p.2) = 1 * unit (l.origin, y) p
      rw [unit_pair]) rfl)))

/-- A turn multiplies the sum of the squares by its scale. -/
theorem turn_squares (l : Log X) {M : Tab X.Ways X.Ways} {q : Int} (t : Turn M q) : (l.turn M q t).squares = q * l.squares := by
  let v : Tab X.Ways Unit := fun x _ => l.record x
  have : times (transpose (times M v)) (times M v) () () = times (transpose v) (scaled q v) () () := by
    rw [transpose_times, times_assoc, ← times_assoc (transpose M), t.columns, times_scaled, still_times]
  refine this.trans ?_
  show (total fun x => l.record x * (q * l.record x)) = q * total fun x => l.record x * l.record x
  rw [← total_times]; exact total_congr fun _ => by constructive_ring

theorem fresh_squares (l : Log X) (Y : World) (y : Y.Ways) : (l.fresh Y y).squares = l.squares := by
  refine (total_pair _).trans (total_congr fun x => ?_)
  refine Eq.trans (total_congr fun b => ?_) (total_unit (fun _ => l.record x * l.record x) y)
  show (l.record x * unit y b) * (l.record x * unit y b) = _
  rw [show ∀ r u : Int, r * u * (r * u) = r * r * (u * u) from fun r u => by constructive_ring, unit_twice]

theorem unread_squares : ∀ {X : World} (l : Log X), l.unread.squares = l.unread.scale
  | _, .rest X z => (total_congr fun x => (unit_twice z x).trans (Int.one_mul _).symm).trans (total_unit (fun _ => 1) z)
  | _, .turn l _ q t => (turn_squares l.unread t).trans (congrArg (q * ·) (unread_squares l))
  | _, .read l .. => unread_squares l
  | _, .fresh l Y y => (fresh_squares l.unread Y y).trans (unread_squares l)

theorem scale_positive : ∀ {X : World} (l : Log X), 0 < l.scale
  | _, .rest .. => Int.one_pos
  | _, .turn l _ _ t => Int.mul_pos t.positive (scale_positive l)
  | _, .fresh l .. => scale_positive l
  | _, .read l .. => scale_positive l

theorem some_live {A : Type} [Entries A] {f : A → Int} (h : total f ≠ 0) : ∃ a, f a ≠ 0 := by
  have : ∀ l : List A, (l.map f).sum ≠ 0 → ∃ a, f a ≠ 0 := fun l => by
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons a l ih => exact fun h => if z : f a = 0 then ih fun k => h (by rw [List.map_cons, List.sum_cons, z, k]; rfl) else ⟨a, z⟩
  exact this _ h

/-- **One price for all arrows of a log.** Read how all its strands stand. Each answer x has the square of its arrow, times one share u that is the same for all; and the share at rest is the scale times u.
So equal arrows are equally likely, whatever the log has written before. -/
theorem one_price (o : Shares K) (l : Log X) : ∃ u : K, (∀ x, o.share (l.read X id x) = ((l.record x * l.record x : Int) : K) * u) ∧ o.share (.rest X l.origin) = (l.scale : K) * u := by
  let S : World := ⟨X.Ways ⊕ X.Ways⟩
  let n : S.Ways → Int := Sum.elim l.record l.unread.record
  have whole : l.unread.squares = l.scale := (unread_squares l).trans (unread_scale l)
  obtain ⟨x, live⟩ := some_live (f := fun x => l.unread.record x * l.unread.record x) fun z => absurd (whole.symm.trans z) (Int.ne_of_gt (scale_positive l))
  have live : l.unread.record x ≠ 0 := fun z => live (by rw [z]; rfl)
  have alone : ∀ (k : Log X) x y, (k.read X id x).record y = k.record x * unit x y := fun k x y => by
    show (if y = x then k.record y else 0) = _
    unfold unit; by_cases e : y = x
    · rw [ite_eq_left e, ite_eq_left e, e, Int.mul_one]
    · rw [ite_eq_right e, ite_eq_right e, Int.mul_zero]
  obtain ⟨r, _, arrows, scale⟩ := cut_open o n (s := .inr x) live (alone l.unread x)
  let c : (X.with (room n)).Ways := (x, .inr ⟨.inr x, ⟨0, Nat.mul_pos (Int.natAbs_pos.2 live) (Int.natAbs_pos.2 live)⟩⟩)
  let u := r.read (X.with (room n)) id c
  have pos : 0 < n (.inr x) * n (.inr x) := square_positive live
  have hu : ∀ p, u.record p = (n (.inr x) * n (.inr x)) * unit c p := fun p => by
    refine (show u.record p = r.record c * unit c p from ?_).trans ?_
    · show (if p = c then r.record p else 0) = _
      unfold unit; by_cases e : p = c
      · rw [ite_eq_left e, ite_eq_left e, e, Int.mul_one]
      · rw [ite_eq_right e, ite_eq_right e, Int.mul_zero]
    · rw [arrows, show cut n x (.inr x) c = 1 from by show unit x x * unit _ _ = 1; unfold unit; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl, Int.mul_one]
  have worth : ∀ (k : Log X) (side : X.Ways → S.Ways), (∀ x, n (side x) = k.record x) → k.scale = l.scale → ∀ x, o.share (k.read X id x) = ((k.record x * k.record x : Int) : K) * o.share u := fun k side hs fit x => by
    rw [worth_its_square o n (s := side x) (fun y => (alone k x y).trans (by rw [hs])) pos hu (by show r.scale = _ * k.scale; rw [scale, fit]; exact congrArg _ (unread_scale l)), hs]
  refine ⟨o.share u, worth l .inl (fun _ => rfl) rfl, ?_⟩
  rw [← unread_share, ← o.splits l.unread X id, ← whole]
  exact (addUp_congr (worth l.unread .inr (fun _ => rfl) (unread_scale l))).trans (addUp_times _ _)

/-- **Any question, one price.** Ask a log anything about how its strands stand. Each answer's share is what its arrows' squares add up to, times one u that is the same for every question and answer.
So two answers whose arrows' squares add up to the same come equally often, whatever the log has written before. -/
theorem answers_by_squares (o : Shares K) (l : Log X) : ∃ u : K, ∀ (A : World) (ask : X.Ways → A.Ways) (a : A.Ways), o.share (l.read A ask a) = ((l.read A ask a).squares : K) * u := by
  obtain ⟨u, each, _⟩ := one_price o l
  refine ⟨u, fun A ask a => ?_⟩
  rw [← o.splits (l.read A ask a) X id]
  refine (addUp_congr fun x => ?_).trans (addUp_times _ _)
  show _ = (((if ask x = a then l.record x else 0) * (if ask x = a then l.record x else 0) : Int) : K) * u
  by_cases e : ask x = a
  · rw [ite_eq_left e, ← each]
    exact o.only_the_record _ _ 1 1 (by decide) (by decide) (fun y => congrArg (1 * ·) (by
      show (if y = x then (if ask y = a then l.record y else 0) else 0) = if y = x then l.record y else 0
      by_cases h : y = x
      · rw [ite_eq_left h, ite_eq_left h, h, ite_eq_left e]
      · rw [ite_eq_right h, ite_eq_right h])) rfl
  · rw [ite_eq_right e, zero_never_happens o _ fun y => by
      show (if y = x then (if ask y = a then l.record y else 0) else 0) = 0
      by_cases h : y = x
      · rw [ite_eq_left h, h, ite_eq_right e]
      · rw [ite_eq_right h], Int.zero_mul, Lean.Grind.Ring.intCast_zero]
    exact (Lean.Grind.Semiring.zero_mul _).symm

/-- **If only the record counts, the odds are the squares.**
Plain words: suppose each run writes one answer at each reading, and logs that leave the same record have the same share of the runs. Then a log's share is the sum of the squares of its arrows, set against its scale. No square was put in, nor that equal arrows are equally likely, nor that a zero arrow never happens, nor that shares are positive.
Shape: cut every arrow's square into unit squares, all alike. Counting them is all that is left to do.
Formal: for any rule of shares with values in a commutative ring, and any log l: scale(l) · share(l) = |record(l)|² · share(rest). -/
theorem odds_are_squares (o : Shares K) (l : Log X) : (l.scale : K) * o.share l = (l.squares : K) * o.share (.rest X l.origin) := by
  obtain ⟨u, each, rest⟩ := one_price o l
  rw [← o.splits l X id, addUp_congr each, addUp_times, rest]; show _ * ((l.squares : K) * u) = _; constructive_ring

/-! ## The squares obey the rules -/

/-- A reading shares out the squares. -/
theorem read_squares (l : Log X) (A : World) (ask : X.Ways → A.Ways) : (total fun a => (l.read A ask a).squares) = l.squares := by
  refine (total_swap _).trans (total_congr fun x => ?_)
  refine Eq.trans (total_congr fun a => ?_) (total_unit (fun _ => l.record x * l.record x) (ask x))
  show (if ask x = a then l.record x else 0) * (if ask x = a then l.record x else 0) = _
  unfold unit; by_cases e : ask x = a
  · rw [ite_eq_left e, ite_eq_left e.symm, Int.mul_one]
  · rw [ite_eq_right e, ite_eq_right fun k => e k.symm]; exact (Int.zero_mul 0).trans (Int.mul_zero _).symm

/-- Equal ratios of whole numbers. -/
theorem ratio {a b s t : Int} (hs : 0 < s) (ht : 0 < t) (h : a * t = b * s) : (a : Moves.Fraction) * (s : Moves.Fraction)⁻¹ = (b : Moves.Fraction) * (t : Moves.Fraction)⁻¹ := by
  have live : ∀ {n : Int}, 0 < n → (n : Moves.Fraction) ≠ 0 := fun p e => absurd (Moves.Fraction.intCast_inj e) (Int.ne_of_gt p)
  have hs := live hs; have ht := live ht
  have h : (a : Moves.Fraction) * t = b * s := (OrderedFieldFacts.intCast_mul a t).symm.trans ((congrArg _ h).trans (OrderedFieldFacts.intCast_mul b s))
  constructive_field

/-- **The squares are shares:** the rules of `Shares` aren't empty. With fractions, squares over scale obey all four. -/
def squares_are_shares : Shares Moves.Fraction where
  share l := (l.squares : Moves.Fraction) * (l.scale : Moves.Fraction)⁻¹
  splits l A ask := (addUp_times (fun a => (l.read A ask a).squares) (l.scale : Moves.Fraction)⁻¹).trans (by rw [read_squares])
  turns l M q t := by
    show ((l.turn M q t).squares : Moves.Fraction) * ((q * l.scale : Int) : Moves.Fraction)⁻¹ = _
    rw [turn_squares]; exact ratio (Int.mul_pos t.positive (scale_positive l)) (scale_positive l) (by constructive_ring)
  waits l Y y := by show ((l.fresh Y y).squares : Moves.Fraction) * _ = _; rw [fresh_squares]; rfl
  only_the_record l l' m n hm hn same fit := by
    refine ratio (scale_positive l) (scale_positive l') ?_
    have sq : m * m * l.squares = n * n * l'.squares := by
      unfold Log.squares; rw [← total_times, ← total_times]
      exact total_congr fun x => by rw [show m * m * (l.record x * l.record x) = (m * l.record x) * (m * l.record x) by constructive_ring, same]; constructive_ring
    refine Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos (Int.mul_pos hm hm) (Int.mul_pos hn hn))) ?_
    rw [show m * m * (n * n) * (l.squares * l'.scale) = (m * m * l.squares) * (n * n * l'.scale) by constructive_ring, sq, ← fit]; constructive_ring

end OnlyTheRecordCounts
