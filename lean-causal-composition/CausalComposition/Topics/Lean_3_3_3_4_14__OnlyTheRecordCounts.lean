/-
  3.3.3.4.14 If only the record counts, the odds are the squares
  ==============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_14__only-the-record-counts/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. `Log`: steps on one record, turns and readings. `Log.fresh`: the same log with idle paths beside it.
  B. `Shares`: how the runs divide over the logs. A reading splits, no other step does, and only the record counts.
  C. `zero_never_happens`, `one_arrow_alone`, `cells`: the pieces.
  D. `odds_are_squares`: the share of a log is the sum of its squared arrows over its scale. `squares_are_shares`: and the squares do obey the rules.

  Known: Everett (1957), Gleason (1957), Zurek (2003). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_8__SquaresHere
import CausalComposition.Topics.Lean_3_3_3_4_10__SharedTimePath
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace OnlyTheRecordCounts

open AnyNumberOfSteps EvenHere SquaresHere

/-! ## A. A log and its record -/

/-- The ways that the values on some paths can stand, listed once each. -/
structure World where
  Ways : Type
  [list : Entries Ways]
  [same : DecidableEq Ways]

attribute [instance] World.list World.same

/-- The paths of X together with those of Y. -/
abbrev World.with (X Y : World) : World := ⟨X.Ways × Y.Ways⟩

theorem unit_pair {A B : Type} [DecidableEq A] [DecidableEq B] (a : A) (b : B) (p : A × B) : unit a p.1 * unit b p.2 = unit (a, b) p := by
  obtain ⟨x, y⟩ := p
  unfold unit; by_cases h : x = a
  · by_cases k : y = b
    · rw [ite_eq_left h, ite_eq_left k, ite_eq_left (by rw [h, k])]; rfl
    · rw [ite_eq_right k, ite_eq_right fun e => k (Prod.mk.inj e).2, Int.mul_zero]
  · rw [ite_eq_right h, ite_eq_right fun e => h (Prod.mk.inj e).1, Int.zero_mul]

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

/-- **A log of steps on one record.** It starts with all its paths at rest. A turn mixes the arrows and keeps squares, up to its scale; it may join any paths. A reading asks a question about what stands on the paths, writes one answer, and keeps the arrows that agree with it. -/
inductive Log (X : World) : Type 1
  | rest (z : X.Ways) : Log X
  | turn (l : Log X) (M : Tab X.Ways X.Ways) (q : Int) (turns : Turn M q) : Log X
  | read (l : Log X) (A : World) (ask : X.Ways → A.Ways) (a : A.Ways) : Log X

variable {X : World}

/-- The record: an arrow for each way the values can stand on the paths. -/
def Log.record : Log X → X.Ways → Int
  | .rest z => unit z
  | .turn l M _ _ => fun x => total fun y => M x y * l.record y
  | .read l _ ask a => fun x => if ask x = a then l.record x else 0

/-- The scales of the turns, multiplied. With whole-number turns the arrows grow; this keeps the account. -/
def Log.scale : Log X → Int
  | .rest _ => 1
  | .turn l _ q _ => q * l.scale
  | .read l .. => l.scale

/-- **The same log with fresh paths Y beside it.** They stand idle at y from the start, and no step touches them. -/
def Log.fresh (Y : World) (y : Y.Ways) : Log X → Log (X.with Y)
  | .rest z => .rest (z, y)
  | .turn l M q t => .turn (l.fresh Y y) (onFirst M) q (onFirst_turns t)
  | .read l A ask a => .read (l.fresh Y y) A (fun p => ask p.1) a

theorem fresh_record (Y : World) (y : Y.Ways) : ∀ (l : Log X) (p), (l.fresh Y y).record p = l.record p.1 * unit y p.2
  | .rest z, p => (unit_pair z y p).symm
  | .turn l M q t, p => by
    show (total fun r => M p.1 r.1 * unit p.2 r.2 * (l.fresh Y y).record r) = (total fun a => M p.1 a * l.record a) * unit y p.2
    refine (total_pair _).trans ((total_congr fun a => ?_).trans ((total_times (unit y p.2) fun a => M p.1 a * l.record a).trans (Int.mul_comm ..)))
    exact (total_congr fun b => show M p.1 a * unit p.2 b * (l.fresh Y y).record (a, b) = (M p.1 a * l.record a * unit y b) * unit p.2 b by rw [fresh_record Y y l]; constructive_ring).trans ((total_unit _ _).trans (Int.mul_comm ..))
  | .read l A ask a, p => by
    show (if ask p.1 = a then (l.fresh Y y).record p else 0) = (if ask p.1 = a then l.record p.1 else 0) * unit y p.2
    by_cases e : ask p.1 = a
    · rw [ite_eq_left e, ite_eq_left e, fresh_record Y y l]
    · rw [ite_eq_right e, ite_eq_right e, Int.zero_mul]

theorem fresh_scale (Y : World) (y : Y.Ways) : ∀ l : Log X, (l.fresh Y y).scale = l.scale
  | .rest _ => rfl
  | .turn l _ q _ => congrArg (q * ·) (fresh_scale Y y l)
  | .read l .. => fresh_scale Y y l

/-- The squares of the arrows, added up. -/
def Log.squares (l : Log X) : Int := total fun x => l.record x * l.record x

/-! ## B. Shares -/

variable {K : Type} [Lean.Grind.CommRing K]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- The sum over all entries, of shares. -/
def addUp {A : Type} [Entries A] (f : A → K) : K := ((Entries.list : List A).map f).foldr (· + ·) 0

/-- **How the runs divide over the logs.** A share says how large a part of the runs go that way; its values may be in any commutative ring, such as fractions.
`splits`: each run through a reading writes one answer. `turns` and `waits`: a step that writes no answer sends every run on, and so do fresh paths left idle.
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
Plain words: a log with nothing on its record. Look at a fresh path beside it. Both answers leave nothing too, so each has the share of the whole: twice the share is the share, and it is none.
Formal: if every arrow of l is 0 then share l = 0. -/
theorem zero_never_happens (o : Shares K) {X : World} (l : Log X) (dead : ∀ x, l.record x = 0) : o.share l = 0 := by
  let Two : World := ⟨Bool⟩
  let f : Log (X.with Two) := l.fresh Two false
  have fd : ∀ p, f.record p = 0 := fun p => (fresh_record ..).trans ((congrArg (· * unit false p.2) (dead p.1)).trans (Int.zero_mul _))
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

variable {S : World}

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

-- `square_positive` (n ≠ 0 gives 0 < n·n): one direction of `OrderedFieldFacts.mul_self_pos`, kept there
-- (one proof per fact, Dec 27, 2026).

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
Plain words: one arrow of length n, and beside it fresh paths at rest. One turn spreads it over n squared equal arrows of length one. No answer is written, so the share stays.
Shape: a square of side n, cut into its unit squares. -/
theorem cut_open (o : Shares K) (n : S.Ways → Int) {k : Log X} {x : X.Ways} {s : S.Ways} (live : n s ≠ 0) (alone : ∀ y, k.record y = n s * unit x y) :
    ∃ r : Log (X.with (room n)), o.share r = o.share k ∧ (∀ p, r.record p = (n s * n s) * cut n x s p) ∧ r.scale = (n s * n s) * (n s * n s) * k.scale := by
  let f := k.fresh (room n) (.inl 0)
  have one : ∀ i j : Fin 1, unit i j = 1 := fun i j => ite_eq_left (Subsingleton.elim ..)
  have at_rest : ∀ p, f.record p = n s * unit (x, .inl 0) p := fun p => (fresh_record _ _ k p).trans (by rw [alone, Int.mul_assoc]; exact congrArg _ (unit_pair x (Sum.inl 0) p))
  have pos := OrderedFieldFacts.mul_self_pos.2 live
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
  refine ⟨f.turn F _ turn, (o.turns ..).trans (o.waits ..), fun p => ?_, congrArg (n s * n s * (n s * n s) * ·) (fresh_scale ..)⟩
  refine Eq.trans ?_ (congrFun (congrFun onto 0) p)
  exact total_congr fun q => Int.mul_comm ..

/-- **An arrow is worth its square.** With r a log that holds one arrow, of any length L, in the room beside X: a log k that holds the one arrow n s has n s squared times the share of r, if r's scale is L squared times k's. -/
theorem worth_its_square (o : Shares K) (n : S.Ways → Int) {k : Log X} {x : X.Ways} {s : S.Ways} (alone : ∀ y, k.record y = n s * unit x y) {r : Log (X.with (room n))} {c} {L : Int} (pos : 0 < L)
    (hr : ∀ p, r.record p = L * unit c p) (fit : r.scale = L * L * k.scale) : o.share k = ((n s * n s : Int) : K) * o.share r := by
  by_cases live : n s = 0
  · rw [zero_never_happens o k fun y => by rw [alone, live, Int.zero_mul], live, Int.zero_mul, Lean.Grind.Ring.intCast_zero]; exact (Lean.Grind.Semiring.zero_mul _).symm
  · obtain ⟨t, same, arrows, scale⟩ := cut_open o n live alone
    have pos' := OrderedFieldFacts.mul_self_pos.2 live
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

/-- What stands on a log's paths at rest. -/
def Log.origin : Log X → X.Ways
  | .rest z => z
  | .turn l .. => l.origin
  | .read l .. => l.origin

/-- The same log with its readings left out. -/
def Log.unread : Log X → Log X
  | .rest z => .rest z
  | .turn l M q t => .turn l.unread M q t
  | .read l .. => l.unread

theorem unread_scale : ∀ l : Log X, l.unread.scale = l.scale
  | .rest _ => rfl
  | .turn l _ q _ => congrArg (q * ·) (unread_scale l)
  | .read l .. => unread_scale l

/-- Every run goes through a log without readings. -/
theorem unread_share (o : Shares K) : ∀ l : Log X, o.share l.unread = o.share (.rest l.origin)
  | .rest _ => rfl
  | .turn l .. => (o.turns ..).trans (unread_share o l)
  | .read l .. => unread_share o l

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
  rw [fresh_record, show ∀ r u : Int, r * u * (r * u) = r * r * (u * u) from fun r u => by constructive_ring, unit_twice]

theorem unread_squares : ∀ l : Log X, l.unread.squares = l.unread.scale
  | .rest z => (total_congr fun x => (unit_twice z x).trans (Int.one_mul _).symm).trans (total_unit (fun _ => 1) z)
  | .turn l _ q t => (turn_squares l.unread t).trans (congrArg (q * ·) (unread_squares l))
  | .read l .. => unread_squares l

theorem scale_positive : ∀ l : Log X, 0 < l.scale
  | .rest _ => Int.one_pos
  | .turn l _ _ t => Int.mul_pos t.positive (scale_positive l)
  | .read l .. => scale_positive l

theorem some_live {A : Type} [Entries A] {f : A → Int} (h : total f ≠ 0) : ∃ a, f a ≠ 0 := by
  have : ∀ l : List A, (l.map f).sum ≠ 0 → ∃ a, f a ≠ 0 := fun l => by
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons a l ih => exact fun h => if z : f a = 0 then ih fun k => h (by rw [List.map_cons, List.sum_cons, z, k]; rfl) else ⟨a, z⟩
  exact this _ h

/-- **One price for all arrows of a log.** Read what stands on all its paths. Each answer x has the square of its arrow, times one share u that is the same for all; and the share at rest is the scale times u.
So equal arrows are equally likely, whatever the log has written before. -/
theorem one_price (o : Shares K) (l : Log X) : ∃ u : K, (∀ x, o.share (l.read X id x) = ((l.record x * l.record x : Int) : K) * u) ∧ o.share (.rest l.origin) = (l.scale : K) * u := by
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
  have pos : 0 < n (.inr x) * n (.inr x) := OrderedFieldFacts.mul_self_pos.2 live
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

/-- **Any question, one price.** Ask a log anything about what stands on its paths. Each answer's share is what its arrows' squares add up to, times one u that is the same for every question and answer.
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
theorem odds_are_squares (o : Shares K) (l : Log X) : (l.scale : K) * o.share l = (l.squares : K) * o.share (.rest l.origin) := by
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
  waits l Y y := by show ((l.fresh Y y).squares : Moves.Fraction) * _ = _; rw [fresh_squares, fresh_scale]
  only_the_record l l' m n hm hn same fit := by
    refine ratio (scale_positive l) (scale_positive l') ?_
    have sq : m * m * l.squares = n * n * l'.squares := by
      unfold Log.squares; rw [← total_times, ← total_times]
      exact total_congr fun x => by rw [show m * m * (l.record x * l.record x) = (m * l.record x) * (m * l.record x) by constructive_ring, same]; constructive_ring
    refine Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos (Int.mul_pos hm hm) (Int.mul_pos hn hn))) ?_
    rw [show m * m * (n * n) * (l.squares * l'.scale) = (m * m * l.squares) * (n * n * l'.scale) by constructive_ring, sq, ← fit]; constructive_ring

end OnlyTheRecordCounts
