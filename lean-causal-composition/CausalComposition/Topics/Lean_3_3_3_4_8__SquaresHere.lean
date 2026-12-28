/-
  3.3.3.4.8 Split far away, squares here
  ======================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_8__split-far-away-squares-here/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. Lists for pairs, either-or and cells.
  B. `turn_onto`: one formula for a far turn that carries arrows at right angles onto others of the same lengths. `a_split_exists`: so an arrow of length x can become x² unit arrows.
  C. `squares_here`: if the order never shows, only the table counts and a zero arrow never happens, then the counts here are as the squares of the arrows.

  Known: Zurek (2003), and Barnum (2003) for the form without signalling. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_7__EvenHere
import FusedAlgebra.Foundations.Lean_9_2_5_2__RoucheZeros

namespace SquaresHere

open WriteOrder HiddenOrderForcesAdding AnyNumberOfSteps EvenHere

variable {A B S σ : Type}

/-! ## A. Lists for pairs, either-or and cells -/

instance {n : Nat} : Entries (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

instance [Entries A] [Entries B] : Entries (A ⊕ B) where
  list := Entries.list.map Sum.inl ++ Entries.list.map Sum.inr
  once := List.nodup_append.2 ⟨List.pairwise_map.2 (Entries.once.imp fun h e => h (Sum.inl.inj e)), List.pairwise_map.2 (Entries.once.imp fun h e => h (Sum.inr.inj e)), fun _ ha _ hb e => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; cases e⟩
  all
    | .inl a => List.mem_append_left _ (List.mem_map_of_mem (Entries.all a))
    | .inr b => List.mem_append_right _ (List.mem_map_of_mem (Entries.all b))

instance {B : A → Type} [Entries A] [∀ a, Entries (B a)] : Entries ((a : A) × B a) where
  list := Entries.list.flatMap fun a => Entries.list.map (Sigma.mk a)
  once := List.pairwise_flatMap.2 ⟨fun a _ => List.pairwise_map.2 (Entries.once.imp fun h e => h (eq_of_heq (Sigma.mk.inj e).2)), Entries.once.imp fun h _ hx _ hy e => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact h (Sigma.mk.inj e).1⟩
  all c := List.mem_flatMap.2 ⟨c.1, Entries.all _, List.mem_map_of_mem (Entries.all c.2)⟩

instance [Entries A] [Entries B] : Entries (A × B) where
  list := Entries.list.flatMap fun a => Entries.list.map (Prod.mk a)
  once := List.pairwise_flatMap.2 ⟨fun a _ => List.pairwise_map.2 (Entries.once.imp fun h e => h (Prod.mk.inj e).2), Entries.once.imp fun h _ hx _ hy e => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact h (Prod.mk.inj e).1⟩
  all c := List.mem_flatMap.2 ⟨c.1, Entries.all _, List.mem_map_of_mem (Entries.all c.2)⟩

/-- A sum over the ends of an either-or. -/
theorem total_sum [Entries A] [Entries B] (f : A ⊕ B → Int) : total f = total (fun a => f (.inl a)) + total fun b => f (.inr b) := by
  show ((List.map Sum.inl _ ++ List.map Sum.inr _).map f).sum = _
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]; rfl

theorem sum_flatMap (l : List A) (g : A → List B) (f : B → Int) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

theorem total_sigma {B : A → Type} [Entries A] [∀ a, Entries (B a)] (f : ((a : A) × B a) → Int) : total f = total fun a => total fun b => f ⟨a, b⟩ :=
  (sum_flatMap ..).trans (total_congr fun _ => by rw [List.map_map]; rfl)

/-- A single live entry. -/
theorem total_unit [Entries A] [DecidableEq A] (f : A → Int) (c : A) : total (fun a => f a * unit c a) = f c := by
  have := congrFun (congrFun (times_still fun (_ : Unit) a => f a) ()) c; exact this

/-- Weighing by a single live entry picks it out. -/
theorem total_unit_mul [Entries A] [DecidableEq A] (c : A) (f : A → Int) : (total fun a => unit c a * f a) = f c := (total_congr fun _ => Int.mul_comm _ _).trans (total_unit f c)

/-- A sum that never changes. -/
theorem total_const {n : Nat} (c : Int) : total (fun _ : Fin n => c) = n * c := by
  have : ∀ l : List (Fin n), (l.map fun _ => c).sum = l.length * c := fun l => by
    induction l with
    | nil => exact (Int.zero_mul c).symm
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_succ]; constructive_ring
  exact (this _).trans (by show ((List.finRange n).length : Int) * c = n * c; rw [List.length_finRange])

/-! ## B. The far turn that splits -/

variable [Entries S] [DecidableEq S] [Entries B] [DecidableEq B]

/-- Arrows at right angles to each other, w s being the squared length of arrow s. -/
def Square (a : Tab S B) (w : S → Int) : Prop := ∀ s r, times a (transpose a) s r = w s * unit r s

/-- **One turn carries arrows onto arrows.**
Plain words: two sets of arrows, each at right angles, matched in length, and the sets at right angles to each other. One turn takes the first onto the second. Shape: a mirror halfway between each arrow and its partner.
Formal: with v = a − b and k s · w s = L, the table L·1 − Σₛ kₛ vₛ vₛᵀ is a turn of scale L², and takes each aₛ to L·bₛ. -/
theorem turn_onto {a b : Tab S B} {w k : S → Int} {L : Int} (pos : 0 < L) (ha : Square a w) (hb : Square b w) (apart : ∀ s r, times a (transpose b) s r = 0) (common : ∀ s, k s * w s = L) :
    ∃ F : Tab B B, Turn F (L * L) ∧ times a (transpose F) = scaled L b := by
  let v : Tab S B := fun s p => a s p - b s p
  let Q : Tab B B := fun p q => total fun s => k s * v s p * v s q
  have apart' : ∀ s r, times b (transpose a) s r = 0 := fun s r => (total_congr fun _ => Int.mul_comm ..).trans (apart r s)
  have diff : ∀ (f g : B → Int), total (fun p => f p - g p) = total f - total g := fun f g => by
    have e : ∀ l : List B, (l.map fun p => f p - g p).sum = (l.map f).sum - (l.map g).sum := fun l => by
      induction l with
      | nil => rfl
      | cons p l ih => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]; constructive_ring
    exact e _
  have av : ∀ s r, (total fun p => a s p * v r p) = w s * unit r s := fun s r => by
    rw [total_congr fun p => show a s p * v r p = a s p * a r p - a s p * b r p from Int.mul_sub .., diff]
    exact (congr (congrArg HSub.hSub (ha s r)) (apart s r)).trans (Int.sub_zero _)
  have bv : ∀ s r, (total fun p => b s p * v r p) = -(w s * unit r s) := fun s r => by
    rw [total_congr fun p => show b s p * v r p = b s p * a r p - b s p * b r p from Int.mul_sub .., diff]
    exact (congr (congrArg HSub.hSub (apart' s r)) (hb s r)).trans (Int.zero_sub _)
  have vv : ∀ s r, (total fun p => v s p * v r p) = 2 * (w s * unit r s) := fun s r => by
    rw [total_congr fun p => show v s p * v r p = a s p * v r p - b s p * v r p from Int.sub_mul .., diff, av, bv]; constructive_ring
  -- each arrow of a set, dotted with Q
  have dot : ∀ (c : Tab S B) (m : Int), (∀ s r, (total fun p => c s p * v r p) = m * (w s * unit r s)) → ∀ s q, (total fun p => c s p * Q q p) = m * (L * v s q) := fun c m h s q => by
    rw [total_congr fun p => show c s p * Q q p = total fun r => (k r * v r q) * (c s p * v r p) from (total_times _ _).symm.trans (total_congr fun r => by constructive_ring), total_swap,
      total_congr fun r => (total_times _ _).trans (congrArg _ (h s r)), ← common s,
      total_congr fun r => show k r * v r q * (m * (w s * unit r s)) = (k r * v r q * (m * w s)) * unit s r by rw [unit_comm r s]; constructive_ring, total_unit]
    constructive_ring
  have sym : ∀ p q, Q p q = Q q p := fun p q => total_congr fun s => by constructive_ring
  have QQ : ∀ p q, (total fun r => Q p r * Q q r) = 2 * L * Q p q := fun p q => by
    rw [total_congr fun r => show Q p r * Q q r = total fun s => (k s * v s p) * (v s r * Q q r) from
      (Int.mul_comm _ _).trans ((total_times _ _).symm.trans (total_congr fun s => by constructive_ring)), total_swap,
      total_congr fun s => (total_times _ _).trans (congrArg _ (dot v 2 vv s q)), ← total_times]
    exact total_congr fun s => by constructive_ring
  let F : Tab B B := fun p q => L * unit q p - Q p q
  have rows : times F (transpose F) = scaled (L * L) still := funext fun p => funext fun q => by
    show (total fun r => (L * unit r p - Q p r) * (L * unit r q - Q q r)) = L * L * unit q p
    rw [total_congr fun r => show (L * unit r p - Q p r) * (L * unit r q - Q q r) = (L * L * unit r q - L * Q q r) * unit p r - (L * Q p r * unit q r - Q p r * Q q r) by
      rw [unit_comm r p, unit_comm r q]; constructive_ring, diff, diff, total_unit, total_unit, QQ, sym q p, unit_comm p q]
    constructive_ring
  have same : transpose F = F := funext fun p => funext fun q => by show L * unit p q - Q q p = L * unit q p - Q p q; rw [sym q p, unit_comm p q]
  refine ⟨F, ⟨Int.mul_pos pos pos, rows, by rw [same] at rows ⊢; exact rows⟩, funext fun s => funext fun p => ?_⟩
  show (total fun q => a s q * (L * unit q p - Q p q)) = L * b s p
  rw [total_congr fun q => show a s q * (L * unit q p - Q p q) = L * a s q * unit p q - a s q * Q p q by rw [unit_comm q p]; constructive_ring, diff, total_unit,
    dot a 1 (fun s r => (av s r).trans (Int.one_mul _).symm) s p]
  show L * a s p - 1 * (L * (a s p - b s p)) = L * b s p
  constructive_ring

omit [Entries S] in
/-- A common multiple. -/
theorem common_multiple {w : S → Int} (h : ∀ s, 0 < w s) (l : List S) : ∃ L : Int, 0 < L ∧ ∃ k : S → Int, ∀ s ∈ l, k s * w s = L := by
  induction l with
  | nil => exact ⟨1, by decide, fun _ => 1, fun _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨L, pos, k, hk⟩ := ih
    refine ⟨L * w a, Int.mul_pos pos (h a), fun s => if s = a then L else k s * w a, fun s hs => ?_⟩
    show (if s = a then L else k s * w a) * w s = _
    by_cases e : s = a
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e, ← hk s ((List.mem_cons.1 hs).resolve_left e)]; constructive_ring

/-- The cells of answer s: as many as the square of its arrow. -/
abbrev Cell (x : S → Int) := (s : S) × Fin ((x s).natAbs * (x s).natAbs)

/-- What a far place can hold: the answer as first recorded, or one of the cells. -/
abbrev Place (x : S → Int) := S ⊕ Cell x

/-- The table before the split: answer s, recorded at both far places, with its arrow x s. -/
def whole (x : S → Int) : Tab S (Place x × Place x) := fun s p => x s * (unit (.inl s) p.1 * unit (.inl s) p.2)

/-- The table after the split: a unit arrow for each cell, recorded at both far places, beside the answer it belongs to. -/
def split (x : S → Int) : Tab S (Place x × Place x) := fun s p => match p.1 with
  | .inl _ => 0
  | .inr c => unit c.1 s * unit (.inr c) p.2

variable {x : S → Int}

omit [DecidableEq B] in
theorem total_pair [Entries A] (f : A × B → Int) : total f = total fun a => total fun b => f (a, b) :=
  (sum_flatMap ..).trans (total_congr fun _ => by rw [List.map_map]; rfl)

theorem whole_meets (a : Tab S (Place x × Place x)) (s r : S) : times (whole x) (transpose a) s r = x s * a r (.inl s, .inl s) := by
  show (total fun p => x s * (unit (Sum.inl s) p.1 * unit (Sum.inl s) p.2) * a r p) = _
  rw [total_pair, total_congr fun e => (total_congr fun c => show _ = (x s * unit (Sum.inl s) e * a r (e, c)) * unit (Sum.inl s) c by constructive_ring).trans (total_unit ..),
    total_congr fun e => show _ = (x s * a r (e, Sum.inl s)) * unit (Sum.inl s) e by constructive_ring, total_unit]

theorem whole_square : Square (whole x) fun s => x s * x s := fun s r => by
  rw [whole_meets]
  show x s * (x r * (unit (Sum.inl r) (Sum.inl s) * unit (Sum.inl r) (Sum.inl s))) = x s * x s * unit r s
  unfold unit; by_cases e : s = r
  · rw [e, ite_eq_left rfl, ite_eq_left rfl]; constructive_ring
  · rw [ite_eq_right e, ite_eq_right fun h => e (Sum.inl.inj h)]; constructive_ring

theorem whole_split_apart (s r : S) : times (whole x) (transpose (split x)) s r = 0 := (whole_meets ..).trans (Int.mul_zero _)

theorem split_square : Square (split x) fun s => x s * x s := fun s r => by
  show (total fun p => split x s p * split x r p) = _
  rw [total_pair, total_sum, total_congr fun a => (total_congr fun c => show split x s (Sum.inl a, c) * split x r (Sum.inl a, c) = 0 * 0 from rfl).trans (total_times ..), total_times, Int.zero_mul, Int.zero_add,
    total_congr fun d => (total_congr fun c => show split x s (Sum.inr d, c) * split x r (Sum.inr d, c) = (unit d.1 s * unit d.1 r * unit (Sum.inr d) c) * unit (Sum.inr d) c by
      show unit d.1 s * unit (Sum.inr d) c * (unit d.1 r * unit (Sum.inr d) c) = _; constructive_ring).trans (total_unit ..), total_sigma,
    total_congr fun t => (total_congr fun j => show _ = unit t s * unit t r by
      show unit t s * unit t r * unit (Sum.inr (⟨t, j⟩ : Cell x)) (Sum.inr ⟨t, j⟩) = _
      rw [show unit (Sum.inr (⟨t, j⟩ : Cell x) : Place x) (Sum.inr ⟨t, j⟩) = 1 from ite_eq_left rfl, Int.mul_one]).trans (total_const ..),
    total_congr fun t => show _ = (x t * x t * unit t r) * unit s t by rw [Int.natAbs_mul_self, unit_comm t s]; constructive_ring, total_unit, unit_comm]

/-- **A long arrow splits into its square of short ones.** Formal: if no arrow is zero, some turn of the two far places takes every arrow x s to (x s)² unit arrows, all at once, up to one scale. -/
theorem a_split_exists (live : ∀ s, x s ≠ 0) : ∃ F : Setting (Place x × Place x), ∃ L : Int, 0 < L ∧ times (whole x) (transpose F.1) = scaled L (split x) := by
  obtain ⟨L, pos, k, hk⟩ := common_multiple (w := fun s => x s * x s) (fun s => by
    rw [← Int.natAbs_mul_self]; exact Int.natCast_pos.2 (Nat.mul_pos (Int.natAbs_pos.2 (live s)) (Int.natAbs_pos.2 (live s)))) (Entries.list : List S)
  obtain ⟨F, turn, onto⟩ := turn_onto pos (whole_square (x := x)) split_square whole_split_apart fun s => hk s (Entries.all s)
  exact ⟨⟨F, _, turn⟩, L, pos, onto⟩

/-! ## C. Counting equal cells -/

/-- The three places cut the other way: from (here, E and C) to (E, here and C). -/
def recut (s : S) (p : Place x × Place x) : Place x × (S × Place x) := (p.1, (s, p.2))

/-- The answer that a cell belongs to. -/
def source : Place x → Option S
  | .inl _ => none
  | .inr c => some c.1

/-- A zero arrow never happens: where the table holds a zero, no run gives that pair of answers. -/
def NoZeroHappens [Entries A] [DecidableEq A] (r : TiedLog σ A B) (runs : List σ) : Prop :=
  ∀ g f a b, r.menu g → r.farMenu f → r.table g f a b = 0 → r.count runs g f (fun a' b' => decide (a' = a ∧ b' = b)) = 0

/-- What the menus must hold for the argument. Of the three places, `home` cuts here from E with C, `away` cuts E from here with C. -/
structure Enough (home : TiedLog σ S (Place x × Place x)) (away : TiedLog σ (Place x) (S × Place x)) : Prop where
  homeRests : home.menu rest ∧ home.farMenu rest
  awayRests : away.menu rest ∧ away.farMenu rest
  /-- a far turn that splits every arrow -/
  splits : ∃ F, home.farMenu F ∧ ∃ L : Int, 0 < L ∧ times (whole x) (transpose F.1) = scaled L (split x)
  /-- exchanging two cells at E, or at here and C -/
  exchanges : ∀ c d : Cell x, away.menu (rest.exchange (.inr c) (.inr d)) ∧ away.farMenu (rest.exchange (c.1, .inr c) (d.1, .inr d))

/-- **Paired by the table.** If the live entries of the table match a property of the answer here with one of the far answer, the two are counted equally often. -/
theorem paired [Entries A] [DecidableEq A] {r : TiedLog σ A B} {runs : List σ} (zeros : NoZeroHappens r runs) {g : Setting A} {f : Setting B} (hg : r.menu g) (hf : r.farMenu f) {P : A → Prop} {Q : B → Prop} [DecidablePred P] [DecidablePred Q]
    (match_up : ∀ a b, r.table g f a b ≠ 0 → (P a ↔ Q b)) : r.count runs g f (fun a _ => decide (P a)) = r.count runs g f fun _ b => decide (Q b) := by
  refine List.countP_congr fun s hs => ?_
  generalize hw : (r.clock g f).foldl (r.write g f s) (none, none) = w
  obtain ⟨_ | ⟨_, a⟩, _ | ⟨_, b⟩⟩ := w
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · have same := match_up a b fun h => by
      have no := Moves.RoucheZeros.countP_zero_all_false _ runs (zeros g f a b hg hf h) s hs
      rw [hw] at no
      exact absurd (decide_eq_true (⟨rfl, rfl⟩ : a = a ∧ b = b)) (Bool.eq_false_iff.1 no)
    show decide (P a) = true ↔ decide (Q b) = true
    exact ⟨fun h => decide_eq_true (same.1 (of_decide_eq_true h)), fun h => decide_eq_true (same.2 (of_decide_eq_true h))⟩

omit [Entries S] in
/-- Exchange two cells at E, and exchange them again at here and C: the split table is as before. -/
theorem cells_traded_twice (c d : Cell x) (e : Place x) (p : S × Place x) :
    split x (exchange (c.1, .inr c) (d.1, .inr d) p).1 (exchange (.inr c) (.inr d) e, (exchange (c.1, .inr c) (d.1, .inr d) p).2) = split x p.1 (e, p.2) := by
  let place : Cell x → S × Place x := fun c => (c.1, .inr c)
  have pair : ∀ (a : Cell x) (q : S × Place x), split x q.1 (.inr a, q.2) = unit (place a) q := fun a q => by
    show unit a.1 q.1 * unit (Sum.inr a) q.2 = unit (place a) q
    unfold unit; by_cases h : q.1 = a.1
    · by_cases k : q.2 = .inr a
      · rw [ite_eq_left h, ite_eq_left k, ite_eq_left (Prod.ext h k)]; rfl
      · rw [ite_eq_right k, ite_eq_right fun e => k (congrArg Prod.snd e), Int.mul_zero]
    · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg Prod.fst e), Int.zero_mul]
  have inside : ∀ (f : Cell x → S × Place x) (_ : ∀ a b, f a = f b → a = b) (a : Cell x), exchange (f c) (f d) (f a) = f (exchange c d a) := fun f inj a => by
    unfold exchange; by_cases h : a = c
    · rw [ite_eq_left h, ite_eq_left (congrArg f h)]
    · rw [ite_eq_right h, ite_eq_right fun e => h (inj _ _ e)]
      by_cases k : a = d
      · rw [ite_eq_left k, ite_eq_left (congrArg f k)]
      · rw [ite_eq_right k, ite_eq_right fun e => k (inj _ _ e)]
  cases e with
  | inl a => rfl
  | inr a =>
    have moved : (exchange (.inr c) (.inr d) (.inr a) : Place x) = .inr (exchange c d a) := by
      unfold exchange; by_cases h : a = c
      · rw [ite_eq_left h, ite_eq_left (congrArg Sum.inr h)]
      · rw [ite_eq_right h, ite_eq_right fun e => h (Sum.inr.inj e)]
        by_cases k : a = d
        · rw [ite_eq_left k, ite_eq_left (congrArg Sum.inr k)]
        · rw [ite_eq_right k, ite_eq_right fun e => k (Sum.inr.inj e)]
    rw [moved, pair, pair, ← inside place (fun _ _ e => Sum.inr.inj (congrArg Prod.snd e)) a]
    exact unit_renamed (exchange_back _ _) _ _

omit [Entries S] in
/-- The split table is live only where a cell meets its own two records. -/
theorem live_split {e : Place x} {p : S × Place x} (h : split x p.1 (e, p.2) ≠ 0) : ∃ a : Cell x, e = .inr a ∧ p = (a.1, .inr a) := by
  cases e with
  | inl _ => exact absurd rfl h
  | inr a =>
    have h : unit a.1 p.1 * unit (Sum.inr a) p.2 ≠ 0 := h
    refine ⟨a, rfl, Prod.ext (Decidable.byContradiction fun k => h ?_) (Decidable.byContradiction fun k => h ?_)⟩
    · rw [show unit a.1 p.1 = 0 from ite_eq_right k, Int.zero_mul]
    · rw [show unit (Sum.inr a) p.2 = 0 from ite_eq_right k, Int.mul_zero]

/-- **Every cell gets the same count.**
Plain words: trade two cells at E. That can't show at here and C, and trading back there makes the table as before. So the count of cell d at E is what it was; but d now always comes with c's record, and that has c's count.
Formal: with the split table as tie, neither end behind the other, the order hidden, only the table counting and no zero arrow happening, `first` is the same for any two cells. -/
theorem cells_equal {away : TiedLog σ (Place x) (S × Place x)} (tie : away.tie = fun e p => split x p.1 (e, p.2)) (free : ¬ away.before .there .here) (free' : ¬ away.before .here .there) {runs : List σ} (hidden : away.OrderNeverShows runs)
    (table : OnlyTheTableCounts away away Prod.mk runs) (zeros : NoZeroHappens away runs) (rests : away.menu rest ∧ away.farMenu rest)
    (exchanges : ∀ c d : Cell x, away.menu (rest.exchange (.inr c) (.inr d)) ∧ away.farMenu (rest.exchange (c.1, .inr c) (d.1, .inr d))) (c d : Cell x) :
    away.first runs rest (.inr c) = away.first runs rest (.inr d) := by
  obtain ⟨hX, hU⟩ := exchanges c d
  have both : ∀ (π : Place x → Place x) (ρ : S × Place x → S × Place x), times (times (renamed π still) away.tie) (transpose (renamed ρ still)) = fun e p => split x (ρ p).1 (π e, (ρ p).2) := fun π ρ => by
    have h : times (renamed π still) away.tie = renamed π away.tie := funext fun e => congrFun (still_times away.tie) (π e)
    rw [h, tie]
    exact funext fun e => funext fun p => (total_congr fun _ => Int.mul_comm ..).trans (congrFun (congrFun (still_times (transpose (renamed π fun e (p : S × Place x) => split x p.1 (e, p.2)))) (ρ p)) e)
  have cell : ∀ {a b : Cell x}, (((a.1, .inr a) : S × Place x) = (b.1, .inr b)) ↔ a = b := ⟨fun h => Sum.inr.inj (congrArg Prod.snd h), fun h => by rw [h]⟩
  -- d's count at E after the trade is d's count before
  have back := table (rest.exchange (.inr c) (.inr d)) (rest.exchange (c.1, .inr c) (d.1, .inr d)) rest rest 1 1 hX hU rests.1 rests.2 (by decide) (by decide)
    (fun e p => congrArg (1 * ·) ((congrFun (congrFun (both _ _) e) p).trans ((cells_traded_twice c d e p).trans (congrFun (congrFun (both id id) e) p).symm))) fun e _ => decide (e = .inr d)
  rw [TiedLog.far_never_shows free hidden hX hU fun e => decide (e = .inr d), ← TiedLog.far_never_shows free hidden hX rests.2 fun e => decide (e = .inr d), TiedLog.far_never_shows free hidden rests.1 rests.2 fun e => decide (e = .inr d)] at back
  -- after the trade d comes with c's record; before it, c does
  have after := paired zeros hX rests.2 (P := (· = .inr d)) (Q := (· = (c.1, .inr c))) fun e p h => by
    obtain ⟨a, ha, (hp : p = _)⟩ := live_split (fun k => h ((congrFun (congrFun (both _ id) e) p).trans k))
    have ha : e = exchange (.inr c) (.inr d) (.inr a) := by rw [← ha]; exact (exchange_back _ _ e).symm
    rw [hp, cell, ha]
    refine ⟨fun h => ?_, fun h => by rw [h]; exact ite_eq_left rfl⟩
    have back := congrArg (exchange (Sum.inr c) (Sum.inr d)) h
    rw [exchange_back] at back
    refine Sum.inr.inj (back.trans ?_)
    unfold exchange; by_cases k : (Sum.inr d : Place x) = .inr c
    · rw [ite_eq_left k, k]
    · rw [ite_eq_right k, ite_eq_left rfl]
  have before := paired zeros rests.1 rests.2 (P := (· = .inr c)) (Q := (· = (c.1, .inr c))) fun e p h => by
    obtain ⟨a, (ha : e = _), (hp : p = _)⟩ := live_split (fun k => h ((congrFun (congrFun (both id id) e) p).trans k))
    rw [hp, cell, ha]; exact ⟨Sum.inr.inj, congrArg _⟩
  rw [TiedLog.near_never_shows free' hidden hX rests.2 fun p => decide (p = (c.1, .inr c)), ← TiedLog.near_never_shows free' hidden rests.1 rests.2 fun p => decide (p = (c.1, .inr c)), ← before,
    TiedLog.far_never_shows free hidden rests.1 rests.2 fun e => decide (e = .inr c)] at after
  exact after.symm.trans back

theorem cast_sum (l : List A) (f : A → Nat) : (((l.map f).sum : Nat) : Int) = (l.map fun a => (f a : Int)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, Int.natCast_add, ih]; rfl

/-- The count of answer r is the size of its square of cells, times what one cell gets. -/
theorem square_of_cells {away : TiedLog σ (Place x) (S × Place x)} (tie : away.tie = fun e p => split x p.1 (e, p.2)) (free : ¬ away.before .there .here) {runs : List σ} (hidden : away.OrderNeverShows runs)
    (rests : away.menu rest ∧ away.farMenu rest) (zeros : NoZeroHappens away runs) {n : Int} (each : ∀ c : Cell x, (away.first runs rest (.inr c) : Int) = n) (r : S) :
    (away.count runs rest rest (fun _ p => decide (p.1 = r)) : Int) = x r * x r * n := by
  -- a cell always comes with the answer it belongs to
  have belongs := paired zeros rests.1 rests.2 (P := fun e => source e = some r) (Q := fun p => p.1 = r) fun e p h => by
    have at_rest : away.table rest rest e p = split x p.1 (e, p.2) := by
      show times (times still away.tie) (transpose still) e p = _
      rw [still_times, transpose_still, times_still, tie]
    obtain ⟨a, ha, hp⟩ := live_split (at_rest ▸ h)
    rw [ha, hp]; exact ⟨Option.some.inj, congrArg some⟩
  rw [← belongs, TiedLog.far_never_shows free hidden rests.1 rests.2 fun e => decide (source e = some r), ← counts_fill (fun s => away.answer s rest none) (fun e => source e = some r) runs, cast_sum]
  show (total fun e : Place x => ((if source e = some r then away.first runs rest e else 0 : Nat) : Int)) = _
  rw [total_sum, total_congr fun s => show _ = 0 * 0 from congrArg Nat.cast (ite_eq_right fun h => nomatch h), total_times, Int.zero_mul, Int.zero_add, total_sigma,
    total_congr fun t => (total_congr fun j => show _ = n * unit r t by
      show ((if some t = some r then away.first runs rest (.inr ⟨t, j⟩) else 0 : Nat) : Int) = n * if t = r then 1 else 0
      by_cases e : t = r
      · rw [ite_eq_left e, ite_eq_left (congrArg some e), each, Int.mul_one]
      · rw [ite_eq_right e, ite_eq_right fun h => e (Option.some.inj h)]; exact (Int.mul_zero n).symm).trans (total_const ..),
    total_congr fun t => show _ = (x t * x t * n) * unit r t by rw [Int.natAbs_mul_self]; constructive_ring, total_unit]

/-- **Split far away, squares here.**
Plain words: a reading whose answers come with arrows, each answer recorded at two far places. Those two places may turn a long arrow into its square of unit arrows. That can't show here, or the write order would. Among unit arrows any two can trade places and trade back elsewhere, so every cell comes up equally often. So the counts here are the numbers of cells: the squares.
Shape: one tile of side x is x² unit tiles.
Formal: x s ≠ 0 the whole-number arrow of answer s. `home` cuts the three places into here | E and C, `away` into E | here and C; in neither is the far event before the near one, and in `away` the near one isn't before the far one either. If in both the write order never shows, only the table counts across both cuts and a zero arrow never happens, then count(s) · Σ x² = x(s)² · runs, whatever is chosen far away. -/
theorem squares_here {home : TiedLog σ S (Place x × Place x)} {away : TiedLog σ (Place x) (S × Place x)} (live : ∀ s, x s ≠ 0) (tie : home.tie = whole x) (tie' : away.tie = fun e p => split x p.1 (e, p.2))
    (free : ¬ home.before .there .here) (free' : ¬ away.before .there .here) (free'' : ¬ away.before .here .there) (enough : Enough home away) {runs : List σ} (hidden : home.OrderNeverShows runs) (hidden' : away.OrderNeverShows runs)
    (table : OnlyTheTableCounts home away recut runs) (table' : OnlyTheTableCounts away away Prod.mk runs) (zeros : NoZeroHappens away runs)
    {f : Setting (Place x × Place x)} (hf : home.farMenu f) (s : S) :
    (home.count runs rest f (fun a _ => decide (a = s)) : Int) * total (fun r => x r * x r) = x s * x s * runs.length := by
  -- the split doesn't show here, and the split table may be cut the other way
  have moved : ∀ r, home.first runs rest r = away.count runs rest rest fun _ p => decide (p.1 = r) := fun r => by
    obtain ⟨F, hF, L, pos, onto⟩ := enough.splits
    refine (TiedLog.far_never_shows free hidden enough.homeRests.1 hF fun a => decide (a = r)).symm.trans
      (table rest F rest rest 1 L enough.homeRests.1 hF enough.awayRests.1 enough.awayRests.2 (by decide) pos (fun a p => ?_) fun _ p => decide (p.1 = r))
    show 1 * times (times still home.tie) (transpose F.1) a p = L * times (times still away.tie) (transpose still) p.1 (a, p.2)
    rw [still_times, still_times, transpose_still, times_still, tie, tie', onto, Int.one_mul]; rfl
  -- all cells get the same
  let one : Cell x := ⟨s, 0, Nat.mul_pos (Int.natAbs_pos.2 (live s)) (Int.natAbs_pos.2 (live s))⟩
  have squares : ∀ r, (home.first runs rest r : Int) = x r * x r * away.first runs rest (.inr one) := fun r => by
    rw [moved r]
    exact square_of_cells tie' free' hidden' enough.awayRests zeros (fun c => congrArg Nat.cast (cells_equal tie' free' free'' hidden' table' zeros enough.awayRests enough.exchanges c one)) r
  have all : total (fun r => (home.first runs rest r : Int)) = runs.length := by
    rw [← counts_total (fun s => home.answer s rest none) runs, cast_sum]; rfl
  rw [TiedLog.far_never_shows free hidden enough.homeRests.1 hf fun a => decide (a = s), ← all, total_congr squares]
  show (home.first runs rest s : Int) * _ = _
  rw [squares s, total_congr fun r => Int.mul_comm (x r * x r) _, total_times]; constructive_ring

end SquaresHere
