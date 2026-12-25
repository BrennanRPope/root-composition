/-
  3.3.3.4.16 Why only the record counts
  =====================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_16__why-only-the-record-counts/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  3.3.3.4.14 takes one input: logs that leave the same record have the same share. Here it is a theorem.
  A. `Step`, `Log.andThen`: steps put on a log. Every log is some steps put on strands at rest.
  B. `LocalShares`: counting, idle strands change nothing, the next step reads the record, and a step is what it does.
  C. `rest_reads_as_rest`: a strand at rest is always found at rest.
  D. `only_the_record_counts`, `LocalShares.shares`: so the shares hang on the record alone, and all of 3.3.3.4.14 and 3.3.3.4.15 holds.

  Known: operational equivalence of steps is standard in the foundations of quantum theory. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_15__CoinNobodyHolds

namespace WhyOnlyTheRecord

open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts CoinNobodyHolds

/-! ## A. Steps -/

/-- A turn or a reading, not yet put on a log. -/
inductive Step (X : World) : Type 1
  | turn (M : Tab X.Ways X.Ways) (q : Int) (turns : Turn M q) : Step X
  | read (A : World) (ask : X.Ways → A.Ways) (a : A.Ways) : Step X

def Step.on {X : World} (l : Log X) : Step X → Log X
  | .turn M q t => l.turn M q t
  | .read A ask a => l.read A ask a

/-- The log l with the steps s put on it, one after the other. -/
def Log.andThen {X : World} (l : Log X) (s : List (Step X)) : Log X := s.foldl Step.on l

variable {X : World}

/-- Steps are linear: a record c times as long stays c times as long. -/
theorem andThen_record (c : Int) : ∀ (s : List (Step X)) {l k : Log X}, (∀ x, l.record x = c * k.record x) → ∀ x, (Log.andThen l s).record x = c * (Log.andThen k s).record x
  | [], _, _, h, x => h x
  | e :: s, l, k, h, x => andThen_record c s (l := e.on l) (k := e.on k) (fun x => by
      cases e with
      | turn M q t =>
        show (total fun y => M x y * l.record y) = c * total fun y => M x y * k.record y
        rw [← total_times]; exact total_congr fun y => by rw [h]; constructive_ring
      | read A ask a =>
        show (if ask x = a then l.record x else 0) = c * if ask x = a then k.record x else 0
        by_cases e : ask x = a
        · rw [ite_eq_left e, ite_eq_left e, h]
        · rw [ite_eq_right e, ite_eq_right e, Int.mul_zero]) x

theorem andThen_scale : ∀ (s : List (Step X)) (l k : Log X), k.scale * (Log.andThen l s).scale = l.scale * (Log.andThen k s).scale
  | [], _, _ => Int.mul_comm ..
  | e :: s, l, k => by
    have := andThen_scale s (e.on l) (e.on k)
    cases e with
    | turn M q t =>
      have : (q * k.scale) * _ = (q * l.scale) * _ := this
      refine Int.eq_of_mul_eq_mul_left (Int.ne_of_gt t.positive) ?_
      rw [← Int.mul_assoc, ← Int.mul_assoc]; exact this
    | read => exact this

theorem andThen_append (l : Log X) (s r : List (Step X)) : Log.andThen l (s ++ r) = Log.andThen (Log.andThen l s) r := List.foldl_append ..

/-! ## B. The smaller givens -/

variable {K : Type} [Lean.Grind.CommRing K]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- Two logs with the same record and the same scale. -/
def SameRecord (l l' : Log X) : Prop := (∀ x, l.record x = l'.record x) ∧ l.scale = l'.scale

/-- **How the runs divide over the logs, from local rules.**
`starts`: all runs start at rest. `splits`: each run through a reading writes one answer. `turns`: a turn sends every run on.
`idle` (axiom 3a): strands that stand idle elsewhere change no share.
`next_reads_the_record` (axiom 3a, read on records): if two logs have the same record, whatever is done next splits the shares of both in the same way. It doesn't compare the shares of the two.
`a_step_is_what_it_does` (core result 2.14): two runs of steps that would leave every log with the same record, up to one scale, leave the same share. -/
structure LocalShares (K : Type) [Lean.Grind.CommRing K] where
  share : {X : World} → Log X → K
  starts : ∀ {X : World} (z : X.Ways), share (.rest z) = 1
  splits : ∀ {X : World} (l : Log X) (A : World) (ask : X.Ways → A.Ways), addUp (fun a => share (l.read A ask a)) = share l
  turns : ∀ {X : World} (l : Log X) (M : Tab X.Ways X.Ways) (q : Int) (t : Turn M q), share (l.turn M q t) = share l
  idle : ∀ {X : World} (l : Log X) (Y : World) (y : Y.Ways), share (l.fresh Y y) = share l
  next_reads_the_record : ∀ {X : World} (l l' : Log X) (s : List (Step X)), SameRecord l l' → share (Log.andThen l s) * share l' = share (Log.andThen l' s) * share l
  a_step_is_what_it_does : ∀ {X : World} (l : Log X) (s r : List (Step X)) (m n : Int), 0 < m → 0 < n →
    (∀ k : Log X, (∀ x, m * (Log.andThen k s).record x = n * (Log.andThen k r).record x) ∧ m * m * (Log.andThen k s).scale = n * n * (Log.andThen k r).scale) → share (Log.andThen l s) = share (Log.andThen l r)

/-! ## C. A strand at rest is found at rest -/

/-- The question "do the strands stand at z?" -/
def isAt (z : X.Ways) (x : X.Ways) : Bool := decide (x = z)

/-- Look whether the strands stand at z, and find the answer b. -/
def find (z : X.Ways) (b : Bool) : Step X := .read ⟨Bool⟩ (isAt z) b

theorem find_record (l : Log X) (z : X.Ways) (b : Bool) (x : X.Ways) : ((find z b).on l).record x = if isAt z x = b then l.record x else 0 := rfl

theorem find_splits (o : LocalShares K) (l : Log X) (z : X.Ways) : o.share ((find z true).on l) + o.share ((find z false).on l) = o.share l := by
  have : o.share ((find z false).on l) + (o.share ((find z true).on l) + 0) = o.share l := o.splits l ⟨Bool⟩ (isAt z)
  rw [← this]; constructive_ring

/-- **Steps that wipe out every record are never taken.** Ask one more question after them: both answers wipe out every record too, so each leaves the share of the whole. Twice the share is the share. -/
theorem wiped_out (o : LocalShares K) (l : Log X) (s : List (Step X)) (z : X.Ways) (wipes : ∀ (k : Log X) x, (Log.andThen k s).record x = 0) : o.share (Log.andThen l s) = 0 := by
  have each : ∀ b, o.share ((find z b).on (Log.andThen l s)) = o.share (Log.andThen l s) := fun b => by
    have := o.a_step_is_what_it_does l (s ++ [find z b]) s 1 1 (by decide) (by decide) fun k => ⟨fun x => by
      rw [andThen_append, wipes]; show 1 * (if isAt z x = b then (Log.andThen k s).record x else 0) = _; rw [wipes, ite_self], by rw [andThen_append]; rfl⟩
    rw [andThen_append] at this; exact this
  have two := find_splits o (Log.andThen l s) z
  rw [each, each] at two
  have : o.share (Log.andThen l s) = (o.share (Log.andThen l s) + o.share (Log.andThen l s)) - o.share (Log.andThen l s) := by constructive_ring
  rw [two] at this; rw [this]; constructive_ring

/-- **Rest is found at rest.**
Plain words: suppose some runs looked at strands at rest and found them elsewhere. Their record would be empty. An empty record looks the same from every place, so from then on they would find every place equally often. They never find z, which wipes the record out. So they find no place at all, and there are no such runs.
Formal: if no share but 0 has square 0, looking whether strands at rest at z stand at z finds "yes" in every run. -/
theorem rest_reads_as_rest (o : LocalShares K) (reduced : ∀ u : K, u * u = 0 → u = 0) (z : X.Ways) : o.share ((find z true).on (.rest z)) = 1 := by
  let a : Log X := (find z false).on (.rest z)
  have empty : ∀ x, a.record x = 0 := fun x => by
    show (if isAt z x = false then unit z x else 0) = 0
    unfold isAt unit; by_cases e : x = z
    · exact ite_eq_right (by rw [decide_eq_true e]; decide)
    · rw [ite_eq_right e, ite_self]
  have never : o.share ((find z true).on a) = 0 := wiped_out o (.rest z) [find z false, find z true] z fun k x => by
    show (if isAt z x = true then if isAt z x = false then k.record x else 0 else 0) = 0
    cases isAt z x <;> rfl
  have alike : ∀ y, o.share (a.read X id y) * o.share a = 0 := fun y => by
    let swap : Step X := .turn (renamed (exchange y z) still) 1 (still_turns.renamed (exchange_back y z))
    have moved : ∀ (k : Log X) x, (swap.on k).record x = k.record (exchange y z x) := fun k x => by
      show (total fun w => unit w (exchange y z x) * k.record w) = _
      exact (total_congr fun w => (Int.mul_comm ..).trans (by rw [unit_comm])).trans (total_unit k.record _)
    have same : SameRecord (swap.on a) a := ⟨fun x => (moved a x).trans ((empty _).trans (empty x).symm), Int.one_mul _⟩
    have to_z : exchange y z z = y := by unfold exchange; by_cases e : z = y
                                         · exact (ite_eq_left e).trans e
                                         · exact (ite_eq_right e).trans (ite_eq_left rfl)
    have from_y : exchange y z y = z := ite_eq_left rfl
    have trade : o.share (a.read X id y) = o.share ((find z true).on (swap.on a)) := by
      refine (o.turns (a.read X id y) _ 1 (still_turns.renamed (exchange_back y z))).symm.trans ?_
      refine o.a_step_is_what_it_does a [.read X id y, swap] [swap, find z true] 1 1 (by decide) (by decide) fun k => ⟨fun x => congrArg (1 * ·) ?_, rfl⟩
      show (swap.on (k.read X id y)).record x = if isAt z x = true then (swap.on k).record x else 0
      rw [moved, moved]; show (if exchange y z x = y then _ else 0) = _
      unfold isAt; by_cases e : x = z
      · rw [ite_eq_left (decide_eq_true e), ite_eq_left (by rw [e, to_z])]
      · rw [ite_eq_right fun h => e (of_decide_eq_true h), ite_eq_right fun h => e (by rw [← exchange_back y z x, h]; exact from_y)]
    have := o.next_reads_the_record _ _ [find z true] same
    rw [trade]; refine this.trans ?_
    show o.share ((find z true).on a) * _ = 0
    rw [never]; exact Lean.Grind.Semiring.zero_mul _
  have none : o.share a = 0 := reduced _ (by
    have : ∀ l : List X.Ways, ((l.map fun y => o.share (a.read X id y)).foldr (· + ·) 0) * o.share a = 0 := fun l => by
      induction l with
      | nil => exact Lean.Grind.Semiring.zero_mul _
      | cons y l ih => rw [List.map_cons, List.foldr_cons, Lean.Grind.Semiring.right_distrib, alike, ih]; constructive_ring
    have all := this Entries.list
    rwa [show ((Entries.list.map fun y => o.share (a.read X id y)).foldr (· + ·) 0) = o.share a from o.splits a X id] at all)
  have := find_splits o (.rest z) z
  rw [show o.share ((find z false).on (.rest z)) = 0 from none, o.starts] at this
  rw [← this]; constructive_ring

/-! ## D. Only the record counts -/

/-- **Look, and the past is gone.** Two runs of steps from one start at rest, that leave the same record there, have the same share. For put a look before each: it finds rest, always, and changes nothing. After that look, the two would do the same to any record. So they are the same steps. -/
theorem from_one_start (o : LocalShares K) (reduced : ∀ u : K, u * u = 0 → u = 0) (z : X.Ways) (s r : List (Step X)) (m n : Int) (hm : 0 < m) (hn : 0 < n) (same : ∀ x, m * (Log.andThen (.rest z) s).record x = n * (Log.andThen (.rest z) r).record x)
    (fit : m * m * (Log.andThen (.rest z) s).scale = n * n * (Log.andThen (.rest z) r).scale) : o.share (Log.andThen (.rest z) s) = o.share (Log.andThen (.rest z) r) := by
  have look : ∀ s, o.share (Log.andThen (.rest z) s) = o.share (Log.andThen (.rest z) (find z true :: s)) := fun s => by
    have := o.next_reads_the_record (.rest z) ((find z true).on (.rest z)) s ⟨fun x => by
      rw [find_record]; show unit z x = if isAt z x = true then unit z x else 0
      unfold isAt unit; by_cases e : x = z
      · rw [ite_eq_left (decide_eq_true e)]
      · rw [ite_eq_right e, ite_self], rfl⟩
    rw [rest_reads_as_rest o reduced, o.starts] at this
    exact (Lean.Grind.Semiring.mul_one _).symm.trans (this.trans (Lean.Grind.Semiring.mul_one _))
  rw [look s, look r]
  refine o.a_step_is_what_it_does _ _ _ m n hm hn fun k => ?_
  have after : ∀ s x, (Log.andThen k (find z true :: s)).record x = k.record z * (Log.andThen (.rest z) s).record x := fun s => andThen_record (k.record z) s fun x => by
    rw [find_record]; show _ = k.record z * unit z x
    unfold isAt unit; by_cases e : x = z
    · rw [ite_eq_left (decide_eq_true e), ite_eq_left e, e, Int.mul_one]
    · rw [ite_eq_right fun h => e (of_decide_eq_true h), ite_eq_right e, Int.mul_zero]
  have grows : ∀ s, (Log.andThen k (find z true :: s)).scale = k.scale * (Log.andThen (.rest z) s).scale := fun s => (Int.one_mul _).symm.trans (andThen_scale s ((find z true).on k) (.rest z))
  refine ⟨fun x => ?_, ?_⟩
  · rw [after, after, Int.mul_left_comm, same, Int.mul_left_comm]
  · rw [grows, grows, Int.mul_left_comm, fit, Int.mul_left_comm]

/-- Every log is some steps put on strands at rest. -/
theorem steps_from_rest : ∀ l : Log X, ∃ (z : X.Ways) (s : List (Step X)), l = Log.andThen (.rest z) s
  | .rest z => ⟨z, [], rfl⟩
  | .turn l M q t => by
    obtain ⟨z, s, e⟩ := steps_from_rest l
    exact ⟨z, s ++ [.turn M q t], by rw [andThen_append, ← e]; rfl⟩
  | .read l A ask a => by
    obtain ⟨z, s, e⟩ := steps_from_rest l
    exact ⟨z, s ++ [.read A ask a], by rw [andThen_append, ← e]; rfl⟩

/-- **Only the record counts.**
Plain words: two logs that leave the same record come equally often, whatever else was done or written along the way. Nothing that was given compares two pasts: only that what comes next reads the record, that a step is what it does, that idle strands change nothing, and that runs are counted.
Shape: two paths to one place. Look at the start, where both stand at rest: from there on the look has wiped out all but the place they reach.
Formal: for local shares in a commutative ring where only 0 has square 0, logs with m·record = n·record' and m²·scale = n²·scale' (m, n positive) have equal shares. -/
theorem only_the_record_counts (o : LocalShares K) (reduced : ∀ u : K, u * u = 0 → u = 0) (l l' : Log X) (m n : Int) (hm : 0 < m) (hn : 0 < n) (same : ∀ x, m * l.record x = n * l'.record x) (fit : m * m * l.scale = n * n * l'.scale) : o.share l = o.share l' := by
  obtain ⟨z, s, rfl⟩ := steps_from_rest l
  obtain ⟨z', r, rfl⟩ := steps_from_rest l'
  -- carry the strands from z to z' first
  let carry : Step X := .turn (renamed (exchange z z') still) 1 (still_turns.renamed (exchange_back z z'))
  have there : SameRecord (carry.on (.rest z)) (.rest z') := ⟨fun x => by
    refine Eq.trans ?_ (unit_renamed (exchange_back z z') x z')
    show (total fun w => unit w (exchange z z' x) * unit z w) = unit (exchange z z' z') (exchange z z' x)
    refine (total_congr fun w => by rw [unit_comm w]).trans ((total_congr fun w => Int.mul_comm ..).trans ((total_unit (fun w => unit z w) _).trans ?_))
    have : exchange z z' z' = z := by
      unfold exchange; by_cases e : z' = z
      · exact (ite_eq_left e).trans e
      · exact (ite_eq_right e).trans (ite_eq_left rfl)
    rw [this], Int.one_mul _⟩
  have moved : o.share (Log.andThen (.rest z') r) = o.share (Log.andThen (.rest z) (carry :: r)) := by
    have := o.next_reads_the_record _ _ r there
    rw [o.starts, show o.share (carry.on (.rest z)) = 1 from (o.turns ..).trans (o.starts z)] at this
    exact (Lean.Grind.Semiring.mul_one _).symm.trans (this.symm.trans (Lean.Grind.Semiring.mul_one _))
  have record : ∀ x, (Log.andThen (.rest z) (carry :: r)).record x = (Log.andThen (.rest z') r).record x := fun x => (andThen_record 1 r (l := carry.on (.rest z)) (k := .rest z') (fun x => (there.1 x).trans (Int.one_mul _).symm) x).trans (Int.one_mul _)
  have scale : (Log.andThen (.rest z) (carry :: r)).scale = (Log.andThen (.rest z') r).scale := by
    have := andThen_scale r (carry.on (.rest z)) (.rest z')
    rw [there.2] at this; exact (Int.one_mul _).symm.trans (this.trans (Int.one_mul _))
  rw [moved]
  exact from_one_start o reduced z s _ m n hm hn (fun x => by rw [same, record]) (by rw [fit, scale])

/-- **So local shares are shares** in the sense of 3.3.3.4.14, and everything proved there and on 3.3.3.4.15 holds for them: the squares, the fair coin, the hidden order. -/
def LocalShares.shares (o : LocalShares K) (reduced : ∀ u : K, u * u = 0 → u = 0) : Shares K where
  share := o.share
  splits := o.splits
  turns := o.turns
  waits := o.idle
  only_the_record := only_the_record_counts o reduced

/-- **The squares, from local rules.** Scale times share is the sum of the squared arrows. -/
theorem odds_from_local_rules (o : LocalShares K) (reduced : ∀ u : K, u * u = 0 → u = 0) (l : Log X) : (l.scale : K) * o.share l = (l.squares : K) := by
  have := odds_are_squares (o.shares reduced) l
  rw [show (o.shares reduced).share (.rest l.origin) = 1 from o.starts _, Lean.Grind.Semiring.mul_one] at this
  exact this

/-- **The local rules aren't empty:** with fractions, squares over scale obey them all. -/
def squares_are_local_shares : LocalShares Moves.Fraction where
  share := squares_are_shares.share
  starts z := by
    show ((Log.rest z).squares : Moves.Fraction) * ((1 : Int) : Moves.Fraction)⁻¹ = 1
    rw [show (Log.rest z).squares = 1 from unread_squares (.rest z)]; rfl
  splits := squares_are_shares.splits
  turns := squares_are_shares.turns
  idle := squares_are_shares.waits
  next_reads_the_record {Z} l l' s h := by
    have one : ∀ {l l' : Log Z}, (∀ x, l.record x = l'.record x) → l.scale = l'.scale → squares_are_shares.share l = squares_are_shares.share l' := fun a b =>
      squares_are_shares.only_the_record _ _ 1 1 (by decide) (by decide) (fun x => congrArg (1 * ·) (a x)) (congrArg (1 * 1 * ·) b)
    have scale : (Log.andThen l s).scale = (Log.andThen l' s).scale := by
      have := andThen_scale s l l'; rw [h.2] at this
      exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (scale_positive l')) this
    rw [one h.1 h.2, one (fun x => (andThen_record 1 s (fun x => (h.1 x).trans (Int.one_mul _).symm) x).trans (Int.one_mul _)) scale]
  a_step_is_what_it_does l s r m n hm hn h := squares_are_shares.only_the_record _ _ m n hm hn (h l).1 (h l).2

end WhyOnlyTheRecord
