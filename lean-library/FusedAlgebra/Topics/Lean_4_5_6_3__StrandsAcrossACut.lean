/-
  4.5.6.3 Strands across a cut
  ============================

  Companion: topics/4__gravity/4_5_6__shared-records/4_5_6_3__strands-across-a-cut/README.md. Work in progress: not yet in the library's import list.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A finite net of strands and events. Its record gives an amplitude for the values on the strands still running. The tie between two sides is the number of products the record is a sum of.

  1. `same_record_in_every_order`: the record doesn't depend on the order in which the events are written.
  2. `same_edge_same_tie`: two nows whose differing events each stay on one side, and lose nothing, are tied by the same number of products. `tie_never_grows`: without the undo it can only fall.
  3. `tied_by_what_crosses`: that number is at most the product of the sizes of the strands across any cut. `every_slice_limits_the_tie`: any slice with the same edge gives such a limit.
  4. `crossing_count`: strands out of a region less strands into it is births less ends inside.
  5. `full_pairs_need_all`: full pairs of any sizes need every product, over any commutative ring in which 1 isn't 0.

  Known: 3 is the cut bound for networks of tables; that steps on one side don't change a tie is standard; 5 is the rank of a perfect match. See the page.
-/
import FusedAlgebra.Topics.Lean_4_5_6__SharedRecords
import FusedAlgebra.Topics.Lean_7_1_2__SquareTables
import FusedAlgebra.Topics.Lean_3_3_3_4_3__OrderNeverShows

namespace StrandsAcrossACut

open Lean.Grind CircleOp.E Moves.Limits.SeriesProduct

variable {R : Type} [CommRing R] {Strand Event ι : Type}

/-! ## Small tools: is it in the list, multiply along a list, add along a list -/

/-- Is a in the list? A yes or no that needs no choice. -/
def within [DecidableEq ι] (l : List ι) (a : ι) : Bool := l.any fun b => decide (b = a)

theorem within_iff [DecidableEq ι] {l : List ι} {a : ι} : within l a = true ↔ a ∈ l := by
  unfold within
  rw [List.any_eq_true]
  exact ⟨fun ⟨b, hb, e⟩ => (_root_.of_decide_eq_true e : b = a) ▸ hb, fun h => ⟨a, h, decide_eq_true rfl⟩⟩

theorem not_within [DecidableEq ι] {l : List ι} {a : ι} (h : within l a = false) : ¬ a ∈ l := fun m => by
  rw [within_iff.2 m] at h; cases h

/-- Two lists without repeats and with the same members are one list in two orders. -/
theorem same_members_perm : ∀ {a b : List ι}, a.Nodup → b.Nodup → (∀ i, i ∈ a ↔ i ∈ b) → a.Perm b
  | [], b, _, _, h => by
    cases b with
    | nil => exact .nil
    | cons i _ => exact absurd ((h i).2 (List.mem_cons_self ..)) (List.not_mem_nil)
  | i :: a, b, ha, hb, h => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((h i).1 (List.mem_cons_self ..))
    have p : (u ++ i :: v).Perm (i :: (u ++ v)) := List.perm_middle
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 ha
    obtain ⟨m1, m2⟩ := List.nodup_cons.1 (p.nodup_iff.1 hb)
    refine .trans (.cons i (same_members_perm n2 m2 fun j => ?_)) p.symm
    constructor
    · intro hj
      exact (List.mem_cons.1 (p.mem_iff.1 ((h j).1 (List.mem_cons_of_mem _ hj)))).resolve_left fun e => n1 (e ▸ hj)
    · intro hj
      exact (List.mem_cons.1 ((h j).2 (p.mem_iff.2 (List.mem_cons_of_mem _ hj)))).resolve_left fun e => m1 (e ▸ hj)

/-- Multiply g along the list. -/
def multiplyOver (g : ι → R) : List ι → R
  | [] => 1
  | m :: ms => g m * multiplyOver g ms

theorem multiply_append (g : ι → R) : ∀ a b : List ι, multiplyOver g (a ++ b) = multiplyOver g a * multiplyOver g b
  | [], b => by show _ = 1 * _; constructive_ring
  | m :: a, b => by show g m * multiplyOver g (a ++ b) = g m * _ * _; rw [multiply_append g a b]; constructive_ring

theorem multiply_map {κ : Type} (g : κ → R) (e : ι → κ) : ∀ a : List ι, multiplyOver g (a.map e) = multiplyOver (fun i => g (e i)) a
  | [] => rfl
  | m :: a => congrArg (g (e m) * ·) (multiply_map g e a)

theorem multiply_two (g h : ι → R) : ∀ a : List ι, multiplyOver g a * multiplyOver h a = multiplyOver (fun i => g i * h i) a
  | [] => by show (1 : R) * 1 = 1; constructive_ring
  | m :: a => by show (g m * _) * (h m * _) = (g m * h m) * _; rw [← multiply_two g h a]; constructive_ring

theorem multiply_congr {g h : ι → R} : ∀ a : List ι, (∀ i ∈ a, g i = h i) → multiplyOver g a = multiplyOver h a
  | [], _ => rfl
  | m :: a, e => by
    show g m * _ = h m * _
    rw [e m (List.mem_cons_self ..), multiply_congr a fun i hi => e i (List.mem_cons_of_mem _ hi)]

theorem multiply_perm (g : ι → R) {a b : List ι} (p : a.Perm b) : multiplyOver g a = multiplyOver g b := by
  induction p with
  | nil => rfl
  | cons m _ ih => exact congrArg (g m * ·) ih
  | swap m n l => show g n * (g m * _) = g m * (g n * _); constructive_ring
  | trans _ _ h k => exact h.trans k

/-- The list's numbers added up. -/
def addUp : List R → R
  | [] => 0
  | r :: t => r + addUp t

theorem addUp_append : ∀ a b : List R, addUp (a ++ b) = addUp a + addUp b
  | [], b => by show _ = 0 + _; constructive_ring
  | r :: a, b => by show r + addUp (a ++ b) = r + addUp a + _; rw [addUp_append a b]; constructive_ring

/-! ## A net of strands and events -/

/-- **A finite history of strands and events.** A strand runs from the event that starts it to the event that ends it, and can carry `size` values. An event has an amplitude for the
values on its own strands, coming in and going out, and looks at no others. The events may be anything at all: any number of strands in and out, reversible or not. -/
structure Net (R Strand Event : Type) where
  size : Strand → Nat
  ins : Event → List Strand
  outs : Event → List Strand
  amp : Event → (Strand → Nat) → R
  looks_at_its_own : ∀ e σ σ', (∀ s, s ∈ ins e ∨ s ∈ outs e → σ s = σ' s) → amp e σ = amp e σ'
  ins_nodup : ∀ e, (ins e).Nodup
  outs_nodup : ∀ e, (outs e).Nodup
  ends_once : ∀ s e e', s ∈ ins e → s ∈ ins e' → e = e'
  starts_once : ∀ s e e', s ∈ outs e → s ∈ outs e' → e = e'

/-- A value on every strand. -/
abbrev Setting (Strand : Type) := Strand → Nat

/-- f looks only at the strands in W. -/
def Sees (W : Strand → Prop) (f : Setting Strand → R) : Prop := ∀ σ σ', (∀ s, W s → σ s = σ' s) → f σ = f σ'

variable [DecidableEq Strand]

/-- Give strand s the value b. -/
def put (s : Strand) (b : Nat) (σ : Setting Strand) : Setting Strand := fun t => if t = s then b else σ t

theorem put_at (s : Strand) (b : Nat) (σ : Setting Strand) : put s b σ s = b := ite_eq_left rfl

theorem put_off {s t : Strand} (h : t ≠ s) (b : Nat) (σ : Setting Strand) : put s b σ t = σ t := ite_eq_right h

theorem put_comm {s t : Strand} (h : s ≠ t) (b c : Nat) (σ : Setting Strand) : put s b (put t c σ) = put t c (put s b σ) := by
  funext r; unfold put
  by_cases hs : r = s
  · rw [ite_eq_left hs, ite_eq_right fun e => h (hs.symm.trans e), ite_eq_left hs]
  · rw [ite_eq_right hs]; by_cases ht : r = t
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right hs]

/-- Add f up over every value of every strand in the list. -/
def over (size : Strand → Nat) : List Strand → (Setting Strand → R) → Setting Strand → R
  | [], f, σ => f σ
  | s :: ss, f, σ => rsum (fun b => over size ss f (put s b σ)) (size s)

variable {size : Strand → Nat}

theorem rsum_swap_two (F : Nat → Nat → R) (m : Nat) : ∀ n, rsum (fun a => rsum (fun b => F a b) m) n = rsum (fun b => rsum (fun a => F a b) n) m
  | 0 => (rsum_zero m).symm
  | n + 1 => by
    show rsum _ n + rsum _ m = rsum (fun b => rsum (fun a => F a b) n + F n b) m
    rw [rsum_swap_two F m n, rsum_add]

theorem over_append (f : Setting Strand → R) : ∀ a b σ, over size (a ++ b) f σ = over size a (over size b f) σ
  | [], _, _ => rfl
  | s :: a, b, σ => rsum_congr _ fun c _ => over_append f a b (put s c σ)

theorem over_perm (f : Setting Strand → R) {a b : List Strand} (p : a.Perm b) : over size a f = over size b f := by
  induction p with
  | nil => rfl
  | cons s _ ih => funext σ; exact rsum_congr _ fun c _ => congrFun ih _
  | swap s t l =>
    funext σ
    show rsum (fun b => rsum (fun c => over size l f (put s c (put t b σ))) (size s)) (size t) =
      rsum (fun c => rsum (fun b => over size l f (put t b (put s c σ))) (size t)) (size s)
    by_cases e : s = t
    · rw [e]
    · rw [rsum_swap_two]
      exact rsum_congr _ fun c _ => rsum_congr _ fun b _ => by rw [put_comm e]
  | trans _ _ h k => exact h.trans k

theorem over_add (f g : Setting Strand → R) : ∀ ss σ, over size ss (fun τ => f τ + g τ) σ = over size ss f σ + over size ss g σ
  | [], _ => rfl
  | s :: ss, σ => by
    show rsum _ _ = rsum _ _ + rsum _ _
    rw [← rsum_add]; exact rsum_congr _ fun b _ => over_add f g ss _

theorem over_none : ∀ ss (σ : Setting Strand), over size ss (fun _ => (0 : R)) σ = 0
  | [], _ => rfl
  | s :: ss, σ => by show rsum _ _ = 0; rw [rsum_congr (g := fun _ => 0) _ fun b _ => over_none ss _, rsum_zero]

/-- A part that looks at none of the strands added over can be taken outside. -/
theorem over_outside {h : Setting Strand → R} (f : Setting Strand → R) : ∀ (ss : List Strand), (∀ s ∈ ss, ∀ b τ, h (put s b τ) = h τ) → ∀ σ,
    over size ss (fun τ => h τ * f τ) σ = h σ * over size ss f σ
  | [], _, _ => rfl
  | s :: ss, blind, σ => by
    show rsum _ _ = h σ * rsum _ _
    rw [← rsum_mul]
    exact rsum_congr _ fun b _ => by
      rw [over_outside f ss (fun t ht => blind t (List.mem_cons_of_mem _ ht)), blind s (List.mem_cons_self ..)]

/-- After adding up over ss, only the other strands are looked at. -/
theorem over_sees {W : Strand → Prop} {f : Setting Strand → R} : ∀ ss : List Strand, Sees (fun s => W s ∨ s ∈ ss) f → Sees W (over size ss f)
  | [], h => fun σ σ' e => h σ σ' fun s hs => hs.elim (e s) fun m => absurd m (List.not_mem_nil)
  | s :: ss, h => fun σ σ' e => rsum_congr _ fun b _ =>
    over_sees (W := fun t => W t ∨ t = s) ss (fun τ τ' g => h τ τ' fun t ht => g t (ht.elim (fun w => .inl (.inl w)) fun m =>
      (List.mem_cons.1 m).elim (fun q => .inl (.inr q)) .inr)) _ _ fun t ht => by
        by_cases q : t = s
        · rw [q, put_at, put_at]
        · rw [put_off q, put_off q]; exact ht.elim (e t) fun r => absurd r q

omit [CommRing R] in
theorem sees_blind {W : Strand → Prop} {f : Setting Strand → R} (h : Sees W f) {s : Strand} (hs : ¬ W s) (b : Nat) (σ : Setting Strand) : f (put s b σ) = f σ :=
  h _ _ fun t ht => put_off (fun e : t = s => hs (e ▸ ht)) b σ

theorem over_put {t : Strand} (b : Nat) (f : Setting Strand → R) : ∀ ss, ¬ t ∈ ss → ∀ σ,
    over size ss f (put t b σ) = over size ss (fun τ => f (put t b τ)) σ
  | [], _, _ => rfl
  | s :: ss, h, σ => rsum_congr _ fun c _ => by
    rw [put_comm fun e : s = t => h (e ▸ List.mem_cons_self ..)]
    exact over_put b f ss (fun m => h (List.mem_cons_of_mem _ m)) _

/-- Every strand carries one of its values. -/
def InRange (size : Strand → Nat) (σ : Setting Strand) : Prop := ∀ s, σ s < size s

theorem InRange.put {σ : Setting Strand} (h : InRange size σ) {s : Strand} {b : Nat} (hb : b < size s) : InRange size (put s b σ) := fun t => by
  by_cases e : t = s
  · rw [e, put_at]; exact hb
  · rw [put_off e]; exact h t

theorem over_congr {f g : Setting Strand → R} (e : ∀ τ, InRange size τ → f τ = g τ) : ∀ ss σ, InRange size σ → over size ss f σ = over size ss g σ
  | [], σ, h => e σ h
  | _ :: ss, _, h => rsum_congr _ fun _ hb => over_congr e ss _ (h.put hb)

/-! ## The record of a now -/

/-- The strands that end in the events l. -/
def Net.ended (N : Net R Strand Event) (l : List Event) : List Strand := l.flatMap N.ins

/-- The strands that start in the events l. -/
def Net.started (N : Net R Strand Event) (l : List Event) : List Strand := l.flatMap N.outs

/-- **The record after the events l:** an amplitude for the values on the strands still running, added up over everything the ended strands may have carried. -/
def Net.record (N : Net R Strand Event) (l : List Event) : Setting Strand → R :=
  over N.size (N.ended l) fun τ => multiplyOver (fun e => N.amp e τ) l

/-- **The record names no order.** Shape: a sum over all the ways it could have gone is a heap, not a queue. -/
theorem same_record_in_every_order (N : Net R Strand Event) {l l' : List Event} (p : l.Perm l') : N.record l = N.record l' := by
  unfold Net.record Net.ended
  rw [over_perm _ (p.flatMap_right N.ins)]
  exact congrArg (over N.size _) (funext fun τ => multiply_perm _ p)

/-- x is just before y: a strand runs from x to y. -/
def Net.before (N : Net R Strand Event) (x y : Event) : Prop := ∃ s, s ∈ N.outs x ∧ s ∈ N.ins y

/-- **A now:** a list of events, latest first, in an order that never contradicts "before", holding everything that lies behind any of its events. -/
structure Net.IsNow (N : Net R Strand Event) (l : List Event) : Prop where
  once : l.Nodup
  order : l.Pairwise fun late early => ¬ N.before late early
  closed : ∀ e ∈ l, ∀ d, N.before d e → d ∈ l

/-- **One more event:** the record after e is e's amplitude times the record before, added up over what came into e.
Formal: if none of the strands that ended before touch e, then record (e :: l) = ∑ over (ins e) of amp e · record l. -/
theorem one_more_event (N : Net R Strand Event) (e : Event) (l : List Event) (apart : ∀ s ∈ N.ended l, ¬ s ∈ N.ins e ∧ ¬ s ∈ N.outs e) (σ : Setting Strand) :
    N.record (e :: l) σ = over N.size (N.ins e) (fun τ => N.amp e τ * N.record l τ) σ := by
  unfold Net.record Net.ended
  rw [List.flatMap_cons, over_append]
  refine congrArg (fun F => over N.size (N.ins e) F σ) (funext fun τ => ?_)
  exact over_outside _ _ (fun s hs b τ => N.looks_at_its_own e _ _ fun t ht => put_off (fun q => by
    obtain ⟨h1, h2⟩ := apart s hs; rw [q] at ht; exact ht.elim h1 h2) b τ) τ

/-! ## How strongly two sides are tied: the number of products -/

/-- Take the strands of side `true` from y, and the others from x. -/
def join (side : Strand → Bool) (x y : Setting Strand) : Setting Strand := fun s => if side s then y s else x s

/-- **A record is a sum of m products** across a division of the strands: m terms, each a part that reads one side times a part that reads the other. One product is no tie at all.
Shape: a table laid down in m sheets, each sheet a plain multiplication table. -/
def TiedBy (size : Strand → Nat) (side : Strand → Bool) (m : Nat) (ψ : Setting Strand → R) : Prop :=
  ∃ sheets : List ((Setting Strand → R) × (Setting Strand → R)), sheets.length = m ∧
    ∀ x y, InRange size x → InRange size y → ψ (join side x y) = addUp (sheets.map fun p => p.1 x * p.2 y)

variable {side : Strand → Bool}

omit [DecidableEq Strand] in
theorem join_range {x y : Setting Strand} (hx : InRange size x) (hy : InRange size y) : InRange size (join side x y) := fun s => by
  unfold join; cases side s
  · exact hx s
  · exact hy s

omit [DecidableEq Strand] in
theorem join_self (σ : Setting Strand) : join side σ σ = σ := by funext s; unfold join; cases side s <;> rfl

omit [DecidableEq Strand] in
theorem TiedBy.congr {m : Nat} {ψ φ : Setting Strand → R} (h : TiedBy size side m ψ) (e : ∀ σ, InRange size σ → ψ σ = φ σ) : TiedBy size side m φ := by
  obtain ⟨sheets, hm, t⟩ := h
  exact ⟨sheets, hm, fun x y hx hy => by rw [← e _ (join_range hx hy), t x y hx hy]⟩

omit [DecidableEq Strand] in
theorem TiedBy.add {m n : Nat} {ψ φ : Setting Strand → R} (h : TiedBy size side m ψ) (k : TiedBy size side n φ) :
    TiedBy size side (m + n) fun σ => ψ σ + φ σ := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  exact ⟨a ++ b, by rw [List.length_append, ha, hb], fun x y hx hy => by
    show ψ _ + φ _ = _; rw [List.map_append, addUp_append, ea x y hx hy, eb x y hx hy]⟩

omit [DecidableEq Strand] in
/-- Empty sheets can always be added. -/
theorem TiedBy.more {m : Nat} {ψ : Setting Strand → R} (h : TiedBy size side m ψ) : ∀ n, TiedBy size side (m + n) ψ
  | 0 => h
  | n + 1 => by
    obtain ⟨a, ha, ea⟩ := h.more n
    refine ⟨(fun _ => 0, fun _ => 0) :: a, by rw [List.length_cons, ha]; rfl, fun x y hx hy => ?_⟩
    show _ = 0 * 0 + addUp _
    rw [ea x y hx hy]; constructive_ring

omit [DecidableEq Strand] in
theorem tied_rsum {m : Nat} {F : Nat → Setting Strand → R} (h : ∀ b, TiedBy size side m (F b)) : ∀ n, TiedBy size side (n * m) fun σ => rsum (fun b => F b σ) n
  | 0 => ⟨[], (Nat.zero_mul m).symm, fun _ _ _ _ => rfl⟩
  | n + 1 => by rw [Nat.succ_mul]; exact (tied_rsum h n).add (h n)

omit [DecidableEq Strand] in
/-- The two sides may change places. -/
theorem TiedBy.turn {m : Nat} {ψ : Setting Strand → R} (h : TiedBy size side m ψ) : TiedBy size (fun s => !side s) m ψ := by
  obtain ⟨sheets, hm, t⟩ := h
  refine ⟨sheets.map fun p => (p.2, p.1), by rw [List.length_map, hm], fun x y hx hy => ?_⟩
  have j : join (fun s => !side s) x y = join side y x := by
    funext s; show (if (!side s) = true then y s else x s) = if side s = true then x s else y s; cases side s <;> rfl
  rw [j, t y x hy hx, List.map_map]
  exact congrArg (fun F => addUp (List.map F sheets)) (funext fun p => by show _ = p.2 x * p.1 y; constructive_ring)

/-! ## What happens on one side -/

theorem over_join {f : Setting Strand → R} (y : Setting Strand) : ∀ (ss : List Strand), (∀ s ∈ ss, side s = false) → ∀ x,
    over size ss f (join side x y) = over size ss (fun x' => f (join side x' y)) x
  | [], _, _ => rfl
  | s :: ss, h, x => rsum_congr _ fun b _ => by
    have : put s b (join side x y) = join side (put s b x) y := by
      funext t
      by_cases e : t = s
      · rw [e, put_at]; unfold join; rw [h s (List.mem_cons_self ..)]; exact (put_at s b x).symm
      · rw [put_off e]; unfold join; rw [put_off e]
    rw [this]; exact over_join y ss (fun t ht => h t (List.mem_cons_of_mem _ ht)) _

theorem over_sheets (h : Setting Strand → R) (y : Setting Strand) (ss : List Strand) (x : Setting Strand) : ∀ sheets : List ((Setting Strand → R) × (Setting Strand → R)),
    over size ss (fun x' => h x' * addUp (sheets.map fun p => p.1 x' * p.2 y)) x =
      addUp (sheets.map fun p => over size ss (fun x' => h x' * p.1 x') x * p.2 y)
  | [] => by
    show over size ss (fun x' => h x' * 0) x = 0
    rw [show (fun x' => h x' * (0 : R)) = fun _ => 0 from funext fun _ => by constructive_ring, over_none]
  | p :: sheets => by
    show _ = over size ss (fun x' => h x' * p.1 x') x * p.2 y + addUp _
    rw [← over_sheets h y ss x sheets, show over size ss (fun x' => h x' * p.1 x') x * p.2 y = p.2 y * over size ss (fun x' => h x' * p.1 x') x from CommRing.mul_comm _ _,
      ← over_outside (h := fun _ => p.2 y) _ ss (fun _ _ _ _ => rfl), ← over_add]
    exact congrArg (fun F => over size ss F x) (funext fun x' => by
      show h x' * (p.1 x' * p.2 y + addUp _) = _; constructive_ring)

/-- **A step on one side adds no product.**
Plain words: whatever is done to the strands of one side alone, the record is still a sum of the same number of products, because the step acts inside each sheet.
Formal: if h looks only at strands of side b and ss are strands of side b, then ∑ over ss of h · ψ is a sum of m products whenever ψ is. -/
theorem one_side_adds_no_product {b : Bool} {ss : List Strand} (same : ∀ s ∈ ss, side s = b) {h : Setting Strand → R} (sees : Sees (fun s => side s = b) h) {m : Nat}
    {ψ : Setting Strand → R} (t : TiedBy size side m ψ) : TiedBy size side m fun σ => over size ss (fun τ => h τ * ψ τ) σ := by
  have low : ∀ {side : Strand → Bool}, (∀ s ∈ ss, side s = false) → Sees (fun s => side s = false) h → TiedBy size side m ψ →
      TiedBy size side m fun σ => over size ss (fun τ => h τ * ψ τ) σ := by
    intro side same sees ⟨sheets, hm, t⟩
    refine ⟨sheets.map fun p => (fun x => over size ss (fun x' => h x' * p.1 x') x, p.2), by rw [List.length_map, hm], fun x y hx hy => ?_⟩
    rw [List.map_map]
    show over size ss _ (join side x y) = addUp (sheets.map fun p => over size ss (fun x' => h x' * p.1 x') x * p.2 y)
    rw [over_join y ss same x, ← over_sheets]
    refine over_congr (fun x' hx' => ?_) ss x hx
    show h (join side x' y) * ψ (join side x' y) = _
    rw [t x' y hx' hy, sees (join side x' y) x' fun s hs => by unfold join; rw [hs]; rfl]
  cases b with
  | false => exact low same sees t
  | true =>
    have r := (low (side := fun s => !side s) (fun s hs => by show (!side s) = false; rw [same s hs]; rfl)
      (fun σ σ' e => sees σ σ' fun s hs => e s (by show (!side s) = false; rw [hs]; rfl)) t.turn).turn
    have back : (fun s => !(fun s => !side s) s) = side := funext fun s => Bool.not_not _
    rw [back] at r; exact r

/-! ## Two nows with the same edge -/

/-- All of e's strands are on one side. -/
def Net.OneSided (N : Net R Strand Event) (side : Strand → Bool) (e : Event) : Prop := ∃ b, ∀ s, s ∈ N.ins e ∨ s ∈ N.outs e → side s = b

/-- **e loses nothing:** there is an undo on e's own strands that hands back whatever record came in.
Formal: ∑ over (outs e) of undo · (∑ over (ins e) of amp e · f) = f, for every f that doesn't look at e's new strands. -/
def Net.LosesNothing (N : Net R Strand Event) (e : Event) : Prop :=
  ∃ undo : Setting Strand → R, Sees (fun s => s ∈ N.ins e ∨ s ∈ N.outs e) undo ∧
    ∀ f : Setting Strand → R, (∀ s ∈ N.outs e, ∀ b τ, f (put s b τ) = f τ) → ∀ σ, InRange N.size σ →
      over N.size (N.outs e) (fun τ => undo τ * over N.size (N.ins e) (fun ρ => N.amp e ρ * f ρ) τ) σ = f σ

/-- A strand that no event of l starts or ends isn't in the record. -/
theorem record_blind (N : Net R Strand Event) {l : List Event} {s : Strand} (h : ∀ e ∈ l, ¬ s ∈ N.ins e ∧ ¬ s ∈ N.outs e) (b : Nat) (σ : Setting Strand) :
    N.record l (put s b σ) = N.record l σ := by
  unfold Net.record
  rw [over_put b _ _ fun m => by obtain ⟨e, he, hs⟩ := List.mem_flatMap.1 m; exact (h e he).1 hs]
  refine congrArg (fun F => over N.size _ F σ) (funext fun τ => multiply_congr l fun e he => ?_)
  exact N.looks_at_its_own e _ _ fun t ht => put_off (fun q => by rw [q] at ht; exact ht.elim (h e he).1 (h e he).2) b τ

variable [DecidableEq Event]

/-- The events of l₂ that l₁ doesn't hold. -/
def added (l₁ l₂ : List Event) : List Event := l₂.filter fun e => !within l₁ e

omit [CommRing R] in
theorem mem_added {l₁ l₂ : List Event} {e : Event} : e ∈ added l₁ l₂ ↔ e ∈ l₂ ∧ ¬ e ∈ l₁ := by
  unfold added
  rw [List.mem_filter]
  constructor
  · rintro ⟨h, n⟩
    refine ⟨h, not_within ?_⟩
    cases w : within l₁ e with
    | false => rfl
    | true => rw [w] at n; cases n
  · rintro ⟨h, n⟩
    refine ⟨h, ?_⟩
    cases w : within l₁ e with
    | false => rfl
    | true => exact absurd (within_iff.1 w) n

/-- Going from one now to a later one, one event at a time, each on one side. -/
theorem later_now (N : Net R Strand Event) (side : Strand → Bool) {l₁ : List Event} (now₁ : N.IsNow l₁) {m : Nat} : ∀ l₂ : List Event, l₂.Nodup →
    (l₂.Pairwise fun late early => ¬ N.before late early) → (∀ e ∈ l₂, ¬ e ∈ l₁ → N.OneSided side e) →
    (TiedBy N.size side m (N.record l₁) → TiedBy N.size side m (N.record (added l₁ l₂ ++ l₁))) ∧
    ((∀ e ∈ l₂, ¬ e ∈ l₁ → N.LosesNothing e) → TiedBy N.size side m (N.record (added l₁ l₂ ++ l₁)) → TiedBy N.size side m (N.record l₁))
  | [], _, _, _ => ⟨id, fun _ => id⟩
  | e :: t, nd, ord, one => by
    obtain ⟨he, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨oe, ord'⟩ := List.pairwise_cons.1 ord
    obtain ⟨up, down⟩ := later_now N side now₁ (m := m) t nd' ord' fun d hd => one d (List.mem_cons_of_mem _ hd)
    cases w : within l₁ e with
    | true =>
      have : added l₁ (e :: t) = added l₁ t := List.filter_cons_of_neg (by rw [w]; decide)
      rw [this]
      exact ⟨up, fun u => down fun d hd => u d (List.mem_cons_of_mem _ hd)⟩
    | false =>
      have new : ¬ e ∈ l₁ := not_within w
      have : added l₁ (e :: t) = e :: added l₁ t := List.filter_cons_of_pos (by rw [w]; rfl)
      rw [this, List.cons_append]
      have others : ∀ d ∈ added l₁ t ++ l₁, d ≠ e ∧ ¬ N.before e d := by
        intro d hd
        rcases List.mem_append.1 hd with h | h
        · have := (mem_added.1 h).1
          exact ⟨fun q => he (q ▸ this), oe d this⟩
        · exact ⟨fun q => new (q ▸ h), fun b => new (now₁.closed d h e b)⟩
      have apart : ∀ s ∈ N.ended (added l₁ t ++ l₁), ¬ s ∈ N.ins e ∧ ¬ s ∈ N.outs e := by
        intro s hs
        obtain ⟨d, hd, hsd⟩ := List.mem_flatMap.1 hs
        exact ⟨fun h => (others d hd).1 (N.ends_once s d e hsd h), fun h => (others d hd).2 ⟨s, h, hsd⟩⟩
      obtain ⟨b, own⟩ := one e (List.mem_cons_self ..) new
      have step : N.record (e :: (added l₁ t ++ l₁)) = fun σ => over N.size (N.ins e) (fun τ => N.amp e τ * N.record (added l₁ t ++ l₁) τ) σ :=
        funext (one_more_event N e _ apart)
      constructor
      · intro h
        rw [step]
        exact one_side_adds_no_product (fun s hs => own s (.inl hs)) (fun σ σ' a => N.looks_at_its_own e σ σ' fun s hs => a s (own s hs)) (up h)
      · intro u h
        obtain ⟨undo, sees, back⟩ := u e (List.mem_cons_self ..) new
        refine down (fun d hd => u d (List.mem_cons_of_mem _ hd)) ?_
        rw [step] at h
        refine (one_side_adds_no_product (fun s hs => own s (.inr hs)) (fun σ σ' a => sees σ σ' fun s hs => a s (own s hs)) h).congr fun σ hσ => ?_
        refine back (N.record (added l₁ t ++ l₁)) (fun s hs b τ => record_blind N (fun d hd => ⟨fun h => (others d hd).2 ⟨s, hs, h⟩, fun h => ?_⟩) b τ) σ hσ
        exact (others d hd).1 (N.starts_once s d e h hs)

/-- **The tie never grows** from a now to a later one, when every event between them stays on one side of the edge. -/
theorem tie_never_grows (N : Net R Strand Event) (side : Strand → Bool) {l₁ l₂ : List Event} (now₁ : N.IsNow l₁) (now₂ : N.IsNow l₂) (later : ∀ e ∈ l₁, e ∈ l₂)
    (one : ∀ e ∈ l₂, ¬ e ∈ l₁ → N.OneSided side e) {m : Nat} (h : TiedBy N.size side m (N.record l₁)) : TiedBy N.size side m (N.record l₂) := by
  have := (later_now N side now₁ l₂ now₂.once now₂.order one).1 h
  refine this.congr fun σ _ => congrFun (same_record_in_every_order N ?_) σ
  refine same_members_perm (List.nodup_append.2 ⟨now₂.once.filter _, now₁.once, fun a ha b hb q => (mem_added.1 ha).2 (q ▸ hb)⟩) now₂.once fun e => ?_
  rw [List.mem_append, mem_added]
  constructor
  · exact fun h => h.elim (·.1) (later e)
  · intro h
    cases w : within l₁ e with
    | true => exact .inr (within_iff.1 w)
    | false => exact .inl ⟨h, not_within w⟩

/-- **Two nows with the same edge read the same tie.**
Plain words: slice a history in two ways that agree at the edge between two regions, so that each event lying between the two slices touches strands of one region only. If those events lose nothing, the regions are tied
exactly as strongly on one slice as on the other. The tie belongs to the edge, not to the choice of now.
Shape: a soap film on a wire. It may bulge up or down, and the wire stays where it is.
Formal: for nows l₁ and l₂ whose differing events are one-sided and undoable, the record of l₁ is a sum of m products if and only if that of l₂ is, for every m. -/
theorem same_edge_same_tie (N : Net R Strand Event) (side : Strand → Bool) {l₁ l₂ : List Event} (now₁ : N.IsNow l₁) (now₂ : N.IsNow l₂)
    (one₁ : ∀ e ∈ l₁, ¬ e ∈ l₂ → N.OneSided side e ∧ N.LosesNothing e) (one₂ : ∀ e ∈ l₂, ¬ e ∈ l₁ → N.OneSided side e ∧ N.LosesNothing e) (m : Nat) :
    TiedBy N.size side m (N.record l₁) ↔ TiedBy N.size side m (N.record l₂) := by
  have a := later_now N side now₁ (m := m) l₂ now₂.once now₂.order fun e h n => (one₂ e h n).1
  have b := later_now N side now₂ (m := m) l₁ now₁.once now₁.order fun e h n => (one₁ e h n).1
  have nd : ∀ {l l' : List Event}, l.Nodup → l'.Nodup → (added l l' ++ l).Nodup := fun h h' =>
    List.nodup_append.2 ⟨h'.filter _, h, fun x hx y hy q => (mem_added.1 hx).2 (q ▸ hy)⟩
  have mem : ∀ {l l' : List Event} (e : Event), e ∈ added l l' ++ l ↔ e ∈ l ∨ e ∈ l' := by
    intro l l' e
    rw [List.mem_append, mem_added]
    constructor
    · exact fun h => h.elim (fun x => .inr x.1) .inl
    · intro h
      cases w : within l e with
      | true => exact .inr (within_iff.1 w)
      | false => exact .inl ⟨h.resolve_left (not_within w), not_within w⟩
  have both : N.record (added l₁ l₂ ++ l₁) = N.record (added l₂ l₁ ++ l₂) := same_record_in_every_order N <|
    same_members_perm (nd now₁.once now₂.once) (nd now₂.once now₁.once) fun e => by rw [mem, mem]; exact Or.comm
  rw [both] at a
  exact ⟨fun h => b.2 (fun e h n => (one₁ e h n).2) (a.1 h), fun h => a.2 (fun e h n => (one₂ e h n).2) (b.1 h)⟩

/-! ## The limit: what crosses a cut -/

/-- How many ways the strands of a list can be held: the product of their sizes. For two-valued strands, 2 to their number. -/
def room (size : Strand → Nat) : List Strand → Nat
  | [] => 1
  | s :: ss => size s * room size ss

omit [DecidableEq Strand] in
theorem room_append : ∀ a b : List Strand, room size (a ++ b) = room size a * room size b
  | [], b => (Nat.one_mul _).symm
  | s :: a, b => by show size s * room size (a ++ b) = size s * room size a * _; rw [room_append a b, Nat.mul_assoc]

omit [DecidableEq Strand] in
theorem room_same {d : Nat} : ∀ ss : List Strand, (∀ s ∈ ss, size s = d) → room size ss = d ^ ss.length
  | [], _ => rfl
  | s :: ss, h => by
    show size s * room size ss = _
    rw [h s (List.mem_cons_self ..), room_same ss fun t ht => h t (List.mem_cons_of_mem _ ht), List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem over_nothing (h ψ : Setting Strand → R) (σ : Setting Strand) : over size [] (fun τ => h τ * ψ τ) σ = h σ * ψ σ := rfl

/-- Picking one value out of a sum. -/
theorem rsum_pick (F : Nat → R) {a : Nat} : ∀ n, a < n → rsum (fun b => (if a = b then 1 else 0) * F b) n = F a
  | 0, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h => by
    show rsum _ n + (if a = n then (1 : R) else 0) * F n = F a
    by_cases e : a = n
    · rw [ite_eq_left e, rsum_congr (g := fun _ => 0) n fun b hb => by
        rw [ite_eq_right fun q : a = b => Nat.lt_irrefl b (by rw [← q, e, ← e, q] at hb; exact absurd hb (by rw [← q, e]; exact Nat.lt_irrefl n))]; constructive_ring, rsum_zero, e]; constructive_ring
    · rw [ite_eq_right e, rsum_pick F n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)]; constructive_ring

/-- **Hold one strand still.** If the record is a sum of m products for each value of strand s, it is a sum of (size of s) · m products. -/
theorem hold_a_strand {m : Nat} {ψ : Setting Strand → R} (s : Strand) (h : ∀ b, TiedBy size side m fun σ => ψ (put s b σ)) : TiedBy size side (size s * m) ψ := by
  have each : ∀ b, TiedBy size side m fun σ => (if σ s = b then (1 : R) else 0) * ψ (put s b σ) := fun b =>
    one_side_adds_no_product (b := side s) (ss := []) (fun _ m => absurd m (List.not_mem_nil)) (h := fun σ => if σ s = b then (1 : R) else 0)
      (fun σ σ' e => by show (if σ s = b then (1 : R) else 0) = if σ' s = b then 1 else 0; rw [e s rfl]) (h b)
  refine (tied_rsum each (size s)).congr fun σ hσ => ?_
  rw [rsum_pick (fun b => ψ (put s b σ)) (size s) (hσ s)]
  exact congrArg ψ (funext fun t => by
    by_cases e : t = s
    · rw [e, put_at]
    · exact put_off e _ σ)

/-- Strands added over: each doubles, or trebles, the number of products, by its size. -/
theorem products_from_ended : ∀ (C : List Strand), C.Nodup → ∀ P Q : Setting Strand → R, Sees (fun s => s ∈ C ∨ side s = false) P → Sees (fun s => s ∈ C ∨ side s = true) Q →
    TiedBy size side (room size C) (over size C fun τ => P τ * Q τ)
  | [], _, P, Q, hP, hQ => ⟨[(P, Q)], rfl, fun x y _ _ => by
      show P (join side x y) * Q (join side x y) = P x * Q y + 0
      rw [hP (join side x y) x fun s h => h.elim (fun m => absurd m (List.not_mem_nil)) fun e => by unfold join; rw [e]; rfl,
        hQ (join side x y) y fun s h => h.elim (fun m => absurd m (List.not_mem_nil)) fun e => by unfold join; rw [e]; rfl]
      constructive_ring⟩
  | s :: C, nd, P, Q, hP, hQ => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have seen : ∀ {b c} {F : Setting Strand → R}, Sees (fun t => t ∈ s :: C ∨ side t = c) F → Sees (fun t => t ∈ C ∨ side t = c) fun τ => F (put s b τ) :=
      fun hF σ σ' e => hF _ _ fun t ht => by
        by_cases q : t = s
        · rw [q, put_at, put_at]
        · rw [put_off q, put_off q]; exact e t (ht.elim (fun m => .inl ((List.mem_cons.1 m).resolve_left q)) .inr)
    refine (tied_rsum (F := fun b σ => over size C (fun τ => P τ * Q τ) (put s b σ)) (fun b => ?_) (size s))
    exact (products_from_ended C nd' _ _ (seen (b := b) hP) (seen (b := b) hQ)).congr fun σ _ => (over_put b (fun τ => P τ * Q τ) C hs σ).symm

/-- Strands still running that start on one side and are read on the other are held still first. -/
theorem products_from_running {C : List Strand} (nd : C.Nodup) : ∀ (M : List Strand), (∀ s ∈ M, ¬ s ∈ C) → ∀ P Q : Setting Strand → R,
    Sees (fun s => s ∈ M ∨ s ∈ C ∨ side s = false) P → Sees (fun s => s ∈ M ∨ s ∈ C ∨ side s = true) Q →
    TiedBy size side (room size M * room size C) (over size C fun τ => P τ * Q τ)
  | [], _, P, Q, hP, hQ => by
    show TiedBy size side (1 * room size C) _
    rw [Nat.one_mul]
    exact products_from_ended C nd P Q (fun σ σ' e => hP σ σ' fun s h => h.elim (fun m => absurd m (List.not_mem_nil)) (e s))
      fun σ σ' e => hQ σ σ' fun s h => h.elim (fun m => absurd m (List.not_mem_nil)) (e s)
  | s :: M, off, P, Q, hP, hQ => by
    show TiedBy size side (size s * room size M * room size C) _
    rw [Nat.mul_assoc]
    have seen : ∀ {b c} {F : Setting Strand → R}, Sees (fun t => t ∈ s :: M ∨ t ∈ C ∨ side t = c) F → Sees (fun t => t ∈ M ∨ t ∈ C ∨ side t = c) fun τ => F (put s b τ) :=
      fun hF σ σ' e => hF _ _ fun t ht => by
        by_cases q : t = s
        · rw [q, put_at, put_at]
        · rw [put_off q, put_off q]; exact e t (ht.elim (fun m => .inl ((List.mem_cons.1 m).resolve_left q)) .inr)
    refine hold_a_strand s fun b => ?_
    exact (products_from_running nd M (fun t ht => off t (List.mem_cons_of_mem _ ht)) _ _ (seen (b := b) hP) (seen (b := b) hQ)).congr
      fun σ _ => (over_put b (fun τ => P τ * Q τ) C (off s (List.mem_cons_self ..)) σ).symm

/-- Let f see only strands with p, and g only strands with q. Adding f · g up over all strands is: hold the values of the strands that both see, add f up over its
own strands and g over the rest, and multiply. Shape: once the shared strands are held still, the history falls into two pieces. -/
theorem hold_the_shared {p q : Strand → Bool} {f g : Setting Strand → R} (hf : ∀ s, p s = false → ∀ b σ, f (put s b σ) = f σ)
    (hg : ∀ s, q s = false → ∀ b σ, g (put s b σ) = g σ) : ∀ ss : List Strand, ss.Nodup → ∀ σ,
    over size ss (fun τ => f τ * g τ) σ =
      over size (ss.filter fun s => p s && q s)
        (fun τ => over size (ss.filter fun s => p s && !q s) f τ * over size (ss.filter fun s => !p s) g τ) σ
  | [], _, _ => rfl
  | s :: ss, nd, σ => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have ih := hold_the_shared hf hg ss nd'
    have out : ∀ r : Strand → Bool, ¬ s ∈ ss.filter r := fun r h => hs (List.mem_filter.1 h).1
    have blind : ∀ {F : Setting Strand → R}, (∀ b σ, F (put s b σ) = F σ) → ∀ r b σ, over size (ss.filter r) F (put s b σ) = over size (ss.filter r) F σ := fun h r b σ => by
      rw [over_put b _ _ (out r)]; exact congrArg (fun F => over size _ F σ) (funext fun τ => h b τ)
    have inside : ∀ F : Setting Strand → R, rsum (fun b => over size (ss.filter fun s => p s && q s) F (put s b σ)) (size s) =
        over size (ss.filter fun s => p s && q s) (fun τ => rsum (fun b => F (put s b τ)) (size s)) σ := by
      intro F
      have : ∀ n, rsum (fun b => over size (ss.filter fun s => p s && q s) F (put s b σ)) n =
          over size (ss.filter fun s => p s && q s) (fun τ => rsum (fun b => F (put s b τ)) n) σ := by
        intro n
        induction n with
        | zero => exact (over_none _ σ).symm
        | succ n il => show rsum _ n + over size _ F (put s n σ) = over size _ (fun τ => rsum _ n + F (put s n τ)) σ; rw [il, over_add, over_put _ _ _ (out _)]
      exact this _
    show rsum (fun b => over size ss (fun τ => f τ * g τ) (put s b σ)) (size s) = _
    rw [rsum_congr _ fun b _ => ih (put s b σ)]
    cases hp : p s with
    | true =>
      cases hq : q s with
      | true =>
        rw [List.filter_cons_of_pos (by rw [hp, hq]; rfl), List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_neg (by rw [hp]; decide)]
        rfl
      | false =>
        rw [List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_pos (p := fun s => p s && !q s) (by rw [hp, hq]; rfl),
          List.filter_cons_of_neg (p := fun s => !p s) (by rw [hp]; decide), inside]
        refine congrArg (fun F => over size _ F σ) (funext fun τ => ?_)
        show rsum (fun b => _ * over size _ g (put s b τ)) (size s) = rsum _ _ * _
        rw [rsum_congr _ fun b _ => by rw [blind (hg s hq)], rsum_mul_right]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp, Bool.false_and]; decide), List.filter_cons_of_neg (p := fun s => p s && !q s) (by rw [hp, Bool.false_and]; decide),
        List.filter_cons_of_pos (p := fun s => !p s) (by rw [hp]; rfl), inside]
      refine congrArg (fun F => over size _ F σ) (funext fun τ => ?_)
      show rsum (fun b => over size _ f (put s b τ) * _) (size s) = _ * rsum _ _
      rw [rsum_congr _ fun b _ => by rw [blind (hf s hp)], rsum_mul]

/-- Is s a strand of e? -/
def Net.touches (N : Net R Strand Event) (e : Event) (s : Strand) : Bool := within (N.ins e) s || within (N.outs e) s

omit [CommRing R] [DecidableEq Event] in
theorem touches_iff (N : Net R Strand Event) {e : Event} {s : Strand} : N.touches e s = true ↔ s ∈ N.ins e ∨ s ∈ N.outs e := by
  unfold Net.touches; rw [Bool.or_eq_true, within_iff, within_iff]

/-- The strands still running after the events l. -/
def Net.running (N : Net R Strand Event) (l : List Event) : List Strand := (N.started l).filter fun s => !within (N.ended l) s

/-- The strands coming in from outside the events l. -/
def Net.entering (N : Net R Strand Event) (l : List Event) : List Strand := (N.ended l).filter fun s => !within (N.started l) s

/-- Does s touch an event on side b of the cut? -/
def Net.reaches (N : Net R Strand Event) (cut : Event → Bool) (l : List Event) (b : Bool) (s : Strand) : Bool :=
  l.any fun e => decide (cut e = b) && N.touches e s

/-- **The strands that cross:** those between two events of l on different sides, and those still running that start on one side and are read on the other. -/
def Net.crossing (N : Net R Strand Event) (side : Strand → Bool) (cut : Event → Bool) (l : List Event) : List Strand :=
  ((N.running l).filter fun s => N.reaches cut l (!side s) s) ++ (N.ended l).filter fun s => N.reaches cut l false s && N.reaches cut l true s

/-- The amplitudes of the events on side b, multiplied; the others count as 1. -/
def Net.sidePart (N : Net R Strand Event) (cut : Event → Bool) (l : List Event) (b : Bool) (σ : Setting Strand) : R :=
  multiplyOver (fun e => if cut e = b then N.amp e σ else 1) l

omit [DecidableEq Strand] [DecidableEq Event] in
theorem sides_multiply (N : Net R Strand Event) (cut : Event → Bool) (l : List Event) (σ : Setting Strand) :
    multiplyOver (fun e => N.amp e σ) l = N.sidePart cut l false σ * N.sidePart cut l true σ := by
  unfold Net.sidePart
  rw [multiply_two]
  refine multiply_congr l fun e _ => ?_
  cases cut e
  · rw [ite_eq_left (c := false = false) rfl, ite_eq_right (c := false = true) (by decide)]; constructive_ring
  · rw [ite_eq_right (c := true = false) (by decide), ite_eq_left (c := true = true) rfl]; constructive_ring

theorem side_sees (N : Net R Strand Event) (cut : Event → Bool) (l : List Event) (b : Bool) : Sees (fun s => N.reaches cut l b s = true) (N.sidePart cut l b) := by
  intro σ σ' h
  refine multiply_congr l fun e he => ?_
  by_cases c : cut e = b
  · rw [ite_eq_left c, ite_eq_left c]
    refine N.looks_at_its_own e σ σ' fun s hs => h s ?_
    exact List.any_eq_true.2 ⟨e, he, Bool.and_eq_true_iff.2 ⟨decide_eq_true c, (touches_iff N).2 hs⟩⟩
  · rw [ite_eq_right c, ite_eq_right c]

omit [DecidableEq Strand] [DecidableEq Event] in
theorem nodup_flatMap {f : Event → List Strand} (each : ∀ e, (f e).Nodup) (once : ∀ s e e', s ∈ f e → s ∈ f e' → e = e') : ∀ {l : List Event}, l.Nodup → (l.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | e :: l, nd => by
    obtain ⟨he, nd'⟩ := List.nodup_cons.1 nd
    rw [List.flatMap_cons]
    refine List.nodup_append.2 ⟨each e, nodup_flatMap each once nd', fun a ha b hb q => ?_⟩
    obtain ⟨d, hd, hbd⟩ := List.mem_flatMap.1 hb
    exact he (once a e d ha (q ▸ hbd) ▸ hd)

/-- **Two regions are tied by at most what crosses between them.**
Plain words: take any finite history and any split of its events into two sides, and divide the strands still running in two as well. The tie across that division fits in as many products as there are ways to hold the
strands that cross: the product of their sizes. Hold them still, and the history falls apart in two pieces. No order is used, and the history may even have loops.
Formal: the record of l is a sum of room (crossing) products. -/
theorem tied_by_what_crosses (N : Net R Strand Event) (side : Strand → Bool) (cut : Event → Bool) {l : List Event} (once : l.Nodup) :
    TiedBy N.size side (room N.size (N.crossing side cut l)) (N.record l) := by
  have nd : (N.ended l).Nodup := nodup_flatMap N.ins_nodup N.ends_once once
  have split := hold_the_shared (size := N.size) (p := N.reaches cut l false) (q := N.reaches cut l true) (f := N.sidePart cut l false) (g := N.sidePart cut l true)
    (fun s h => sees_blind (side_sees N cut l false) (by rw [h]; decide)) (fun s h => sees_blind (side_sees N cut l true) (by rw [h]; decide)) (N.ended l) nd
  have place : ∀ (b : Bool) s, N.reaches cut l b s = true → s ∈ N.ended l ∨ s ∈ (N.running l).filter (fun s => N.reaches cut l (!side s) s) ∨ side s = b := by
    intro b s h
    cases w : within (N.ended l) s with
    | true => exact .inl (within_iff.1 w)
    | false =>
      by_cases c : side s = b
      · exact .inr (.inr c)
      · refine .inr (.inl (List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, by rw [w]; rfl⟩, ?_⟩))
        · obtain ⟨e, he, t⟩ := List.any_eq_true.1 h
          have own := (touches_iff N).1 (Bool.and_eq_true_iff.1 t).2
          exact List.mem_flatMap.2 ⟨e, he, own.resolve_left fun i => not_within w (List.mem_flatMap.2 ⟨e, he, i⟩)⟩
        · have : (!side s) = b := by cases hs : side s <;> cases b <;> first | rfl | exact absurd hs c
          rw [this]; exact h
  have whole : N.record l = over N.size (N.ended l) fun τ => N.sidePart cut l false τ * N.sidePart cut l true τ := by
    unfold Net.record; exact congrArg (over N.size (N.ended l)) (funext (sides_multiply N cut l))
  rw [whole, funext split]
  unfold Net.crossing
  rw [room_append]
  refine products_from_running (nd.filter _) _ (fun s hs hc => ?_) _ _ ?_ ?_
  · have h1 := (List.mem_filter.1 (List.mem_filter.1 hs).1).2
    rw [within_iff.2 (List.mem_filter.1 hc).1] at h1; cases h1
  · refine over_sees _ fun σ σ' h => side_sees N cut l false σ σ' fun s hs => h s ?_
    rcases place false s hs with e | m | c
    · cases t : N.reaches cut l true s with
      | true => exact .inl (.inr (.inl (List.mem_filter.2 ⟨e, by rw [hs, t]; rfl⟩)))
      | false => exact .inr (List.mem_filter.2 ⟨e, by rw [hs, t]; rfl⟩)
    · exact .inl (.inl m)
    · exact .inl (.inr (.inr c))
  · refine over_sees _ fun σ σ' h => side_sees N cut l true σ σ' fun s hs => h s ?_
    rcases place true s hs with e | m | c
    · cases t : N.reaches cut l false s with
      | true => exact .inl (.inr (.inl (List.mem_filter.2 ⟨e, by rw [hs, t]; rfl⟩)))
      | false => exact .inr (List.mem_filter.2 ⟨e, by rw [t]; rfl⟩)
    · exact .inl (.inl m)
    · exact .inl (.inr (.inr c))

/-- **Every slice with the edge limits the same tie,** by any cut through its own past. -/
theorem every_slice_limits_the_tie (N : Net R Strand Event) (side : Strand → Bool) {l₁ l₂ : List Event} (now₁ : N.IsNow l₁) (now₂ : N.IsNow l₂)
    (one₁ : ∀ e ∈ l₁, ¬ e ∈ l₂ → N.OneSided side e ∧ N.LosesNothing e) (one₂ : ∀ e ∈ l₂, ¬ e ∈ l₁ → N.OneSided side e ∧ N.LosesNothing e) (cut : Event → Bool) :
    TiedBy N.size side (room N.size (N.crossing side cut l₂)) (N.record l₁) :=
  (same_edge_same_tie N side now₁ now₂ one₁ one₂ _).2 (tied_by_what_crosses N side cut now₂.once)

/-! ## The count through an edge -/

/-- Two lists without repeats: each length plus what only the other holds is the same total. -/
theorem lengths_balance {a b : List Strand} (ha : a.Nodup) (hb : b.Nodup) :
    a.length + (b.filter fun s => !within a s).length = b.length + (a.filter fun s => !within b s).length := by
  have cut : ∀ (c : List Strand) (p : Strand → Bool), c.length = (c.filter p).length + (c.filter fun s => !p s).length := by
    intro c p
    induction c with
    | nil => rfl
    | cons s c ih =>
      cases h : p s with
      | true => rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (p := fun s => !p s) (by rw [h]; decide), List.length_cons, List.length_cons, ih, Nat.succ_add]
      | false => rw [List.filter_cons_of_neg (by rw [h]; decide), List.filter_cons_of_pos (p := fun s => !p s) (by rw [h]; rfl), List.length_cons, List.length_cons, ih]; rfl
  have common : (a.filter (within b)).length = (b.filter (within a)).length :=
    (same_members_perm (ha.filter _) (hb.filter _) fun s => by
      rw [List.mem_filter, List.mem_filter, within_iff, within_iff]; exact And.comm).length_eq
  rw [cut a (within b), cut b (within a), common, Nat.add_right_comm]

omit [CommRing R] in
/-- **What crosses the edge of a region is births less ends inside.**
Formal: strands out of l + ∑ (strands into each event of l) = strands into l + ∑ (strands out of each event of l). -/
theorem crossing_count (N : Net R Strand Event) {l : List Event} (once : l.Nodup) :
    (N.running l).length + (l.map fun e => (N.ins e).length).sum = (N.entering l).length + (l.map fun e => (N.outs e).length).sum := by
  have h := lengths_balance (nodup_flatMap N.ins_nodup N.ends_once once) (nodup_flatMap N.outs_nodup N.starts_once once)
  rw [List.length_flatMap, List.length_flatMap] at h
  show (List.filter _ (l.flatMap N.outs)).length + _ = (List.filter _ (l.flatMap N.ins)).length + _
  rw [Nat.add_comm, Nat.add_comm (List.filter _ (l.flatMap N.ins)).length]
  exact h

/-! ## The limit is met -/

section Met

open LinearAlgebraCirc.SquareTables

/-- The table with 1 where the two readings match and 0 elsewhere. -/
def matching (i j : Nat) : R := if i = j then 1 else 0

theorem det_matching : ∀ n, det n (matching : Table R) = 1
  | 0 => rfl
  | n + 1 => by
    show rsum (fun i => (-1 : R) ^ i * matching i 0 * det n (strikeOut i matching)) (n + 1) = 1
    rw [rsum_shift, rsum_congr (g := fun _ => 0) n fun i _ => by
      show (-1 : R) ^ (i + 1) * (if i + 1 = 0 then 1 else 0) * _ = 0
      rw [ite_eq_right (Nat.succ_ne_zero i)]; constructive_ring, rsum_zero]
    have rest : det n (strikeOut 0 (matching : Table R)) = 1 := by
      rw [← det_matching n]
      refine det_congr n fun i j _ _ => ?_
      show (if (if i < 0 then i else i + 1) = j + 1 then (1 : R) else 0) = if i = j then 1 else 0
      rw [ite_eq_right (Nat.not_lt_zero i)]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left (congrArg Nat.succ h)]
      · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.succ.inj e)]
    rw [rest]
    show (-1 : R) ^ 0 * (if 0 = 0 then 1 else 0) * 1 + 0 = 1
    rw [ite_eq_left rfl, Semiring.pow_zero]; constructive_ring

/-- **A perfect match of n values needs n products.** With fewer, the table is a product of two n × n tables, one with an empty column, so its signed volume is 0; but the perfect match has volume 1.
Shape: a box with a flat side has no volume. -/
theorem match_needs_all {n m : Nat} (one : (1 : R) ≠ 0) (few : m < n) {f g : Nat → Nat → R}
    (h : ∀ i j, i < n → j < n → matching i j = rsum (fun l => f i l * g l j) m) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), (Nat.add_sub_cancel' few).symm⟩
  let A : Table R := fun i l => match l with | 0 => 0 | l + 1 => if l < m then f i l else 0
  let B : Table R := fun l j => match l with | 0 => 0 | l + 1 => g l j
  have cut : ∀ (F : Nat → R) k, rsum (fun l => if l < m then F l else 0) (m + k) = rsum F m := by
    intro F k
    induction k with
    | zero => exact rsum_congr m fun l hl => ite_eq_left hl
    | succ k ih =>
      show rsum _ (m + k) + (if m + k < m then _ else (0 : R)) = _
      rw [ih, ite_eq_right (Nat.not_lt.2 (Nat.le_add_right m k))]; constructive_ring
  have prod : ∀ i j, i < m + 1 + k → j < m + 1 + k → matching i j = mulTable (m + 1 + k) A B i j := by
    intro i j hi hj
    rw [h i j hi hj, ← cut _ k]
    show _ = rsum (fun l => A i l * B l j) (m + 1 + k)
    rw [show m + 1 + k = m + k + 1 from Nat.succ_add m k, rsum_shift]
    show _ = (0 : R) * 0 + rsum (fun l => (if l < m then f i l else 0) * g l j) (m + k)
    have same : rsum (fun l => (if l < m then f i l else 0) * g l j) (m + k) = rsum (fun l => if l < m then f i l * g l j else 0) (m + k) :=
      rsum_congr (m + k) fun l _ => by
        by_cases e : l < m
        · simp only [ite_eq_left e]
        · simp only [ite_eq_right e]; constructive_ring
    rw [same]; constructive_ring
  have flat : det (m + 1 + k) A = 0 := by
    rw [show m + 1 + k = m + k + 1 from Nat.succ_add m k]
    show rsum (fun i => (-1 : R) ^ i * 0 * _) (m + k + 1) = 0
    rw [rsum_congr (g := fun _ => 0) _ fun i _ => by constructive_ring, rsum_zero]
  apply one
  rw [← det_matching (R := R) (m + 1 + k), det_congr _ prod, det_mulTable, flat]
  constructive_ring

/-- Setting number i of a list of cells: the digits of i, each in its own cell's size. -/
def digits (d : Strand → Nat) : List Strand → Nat → Strand → Nat
  | [], _ => fun _ => 0
  | s :: ss, i => fun t => if t = s then i % d s else digits d ss (i / d s) t

theorem digits_range {d : Strand → Nat} (pos : ∀ s, 0 < d s) : ∀ ss i s, digits d ss i s < d s
  | [], _, s => pos s
  | r :: ss, i, s => by
    unfold digits
    by_cases e : s = r
    · rw [ite_eq_left e, e]; exact Nat.mod_lt _ (pos r)
    · rw [ite_eq_right e]; exact digits_range pos ss _ s

theorem digits_tell {d : Strand → Nat} (pos : ∀ s, 0 < d s) : ∀ ss : List Strand, ss.Nodup → ∀ i j, i < room d ss → j < room d ss →
    (∀ s ∈ ss, digits d ss i s = digits d ss j s) → i = j
  | [], _, i, j, hi, hj, _ => (Nat.lt_one_iff.1 hi).trans (Nat.lt_one_iff.1 hj).symm
  | s :: ss, nd, i, j, hi, hj, h => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have down : ∀ {a}, a < room d (s :: ss) → a / d s < room d ss := fun {a} ha =>
      (Nat.div_lt_iff_lt_mul (pos s)).2 (by rw [Nat.mul_comm]; exact ha)
    have up := digits_tell pos ss nd' (i / d s) (j / d s) (down hi) (down hj) fun t ht => by
      have := h t (List.mem_cons_of_mem _ ht)
      have ne : t ≠ s := fun e => hs (e ▸ ht)
      unfold digits at this; rw [ite_eq_right ne, ite_eq_right ne] at this; exact this
    have low : i % d s = j % d s := by
      have := h s (List.mem_cons_self ..)
      unfold digits at this; rw [ite_eq_left rfl, ite_eq_left rfl] at this; exact this
    rw [← Nat.div_add_mod i (d s), ← Nat.div_add_mod j (d s), up, low]

/-- Full pairs: cell s has two ends, (s, false) and (s, true), that always hold the same value. -/
def fullPairs (R : Type) [CommRing R] (cells : List Strand) (σ : Setting (Strand × Bool)) : R :=
  multiplyOver (fun s => if σ (s, false) = σ (s, true) then 1 else 0) cells

omit [DecidableEq Strand] in
theorem multiply_match (x y : Strand → Nat) : ∀ ss : List Strand,
    (multiplyOver (fun s => if x s = y s then (1 : R) else 0) ss) = if ∀ s ∈ ss, x s = y s then 1 else 0
  | [] => by rw [ite_eq_left fun _ h => absurd h (List.not_mem_nil)]; rfl
  | s :: ss => by
    show (if x s = y s then (1 : R) else 0) * _ = _
    rw [multiply_match x y ss]
    have both : (∀ t ∈ s :: ss, x t = y t) ↔ x s = y s ∧ ∀ t ∈ ss, x t = y t := List.forall_mem_cons
    by_cases a : x s = y s
    · by_cases b : ∀ t ∈ ss, x t = y t
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left (both.2 ⟨a, b⟩)]; constructive_ring
      · rw [ite_eq_left a, ite_eq_right b, ite_eq_right fun c => b (both.1 c).2]; constructive_ring
    · rw [ite_eq_right a, ite_eq_right fun c => a (both.1 c).1]; constructive_ring

/-- Sheet number i of a list, or z past its end. -/
def sheet (z : ι) : List ι → Nat → ι
  | [], _ => z
  | p :: _, 0 => p
  | _ :: l, i + 1 => sheet z l i

theorem addUp_as_rsum (F : ι → R) (z : ι) : ∀ l : List ι, addUp (l.map F) = rsum (fun i => F (sheet z l i)) l.length
  | [] => rfl
  | p :: l => by
    show F p + addUp (l.map F) = _
    rw [List.length_cons, rsum_shift, addUp_as_rsum F z l]; rfl

/-- **The limit is met.** Full pairs with one end on each side need every product, whatever their sizes, over any commutative ring in which 1 isn't 0. -/
theorem full_pairs_need_all (one : (1 : R) ≠ 0) {d : Strand → Nat} (pos : ∀ s, 0 < d s) {cells : List Strand} (once : cells.Nodup) {m : Nat}
    (h : TiedBy (fun s : Strand × Bool => d s.1) Prod.snd m (fullPairs R cells)) : room d cells ≤ m := by
  rcases Nat.lt_or_ge m (room d cells) with few | ok
  · obtain ⟨sheets, hm, e⟩ := h
    let z : (Setting (Strand × Bool) → R) × (Setting (Strand × Bool) → R) := (fun _ => 0, fun _ => 0)
    refine (match_needs_all (R := R) one few (f := fun i l => (sheet z sheets l).1 fun s => digits d cells i s.1)
      (g := fun l j => (sheet z sheets l).2 fun s => digits d cells j s.1) fun i j hi hj => ?_).elim
    have t := e (fun s => digits d cells i s.1) (fun s => digits d cells j s.1) (fun s => digits_range pos _ _ _) fun s => digits_range pos _ _ _
    rw [addUp_as_rsum _ z, hm] at t
    refine Eq.trans ?_ t
    show _ = multiplyOver (fun s => if digits d cells i s = digits d cells j s then (1 : R) else 0) cells
    rw [multiply_match]
    unfold matching
    by_cases q : i = j
    · rw [ite_eq_left q, ite_eq_left fun s _ => by rw [q]]
    · rw [ite_eq_right q, ite_eq_right fun c => q (digits_tell pos cells once i j hi hj c)]
  · exact ok

end Met

end StrandsAcrossACut
