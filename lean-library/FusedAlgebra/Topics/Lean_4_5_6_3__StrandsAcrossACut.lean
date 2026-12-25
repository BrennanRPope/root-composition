/-
  4.5.6.3 Strands across a cut
  ============================

  Companion: topics/4__gravity/4_5_6__shared-records/4_5_6_3__strands-across-a-cut/README.md. Work in progress: not yet in the library's import list.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  `tied_by_strands_across`: divide the meetings of any finite history into two sides with n strands between them; its table is a sum of 2ⁿ products, over any commutative ring.
  `tied_by_the_cheapest_cut`: when only some meetings are read, every division behind the readings gives such a limit.
  `full_pairs_need_all`: n full pairs across the cut need all 2ⁿ, wherever 1 isn't 0.

  Known: this is the cut bound for networks of tables (matrix product states and tensor networks), and the rank of a perfect match. See the page.
-/
import FusedAlgebra.Topics.Lean_4_5_6__SharedRecords
import FusedAlgebra.Topics.Lean_7_1_2__SquareTables

namespace StrandsAcrossACut

open Lean.Grind SharedRecords

variable {R : Type} [CommRing R] {Strand Meeting O X Y : Type}

/-! ## How strongly two sides are tied: the number of products -/

/-- The list's numbers added up. -/
def addUp : List R → R
  | [] => 0
  | r :: t => r + addUp t

theorem addUp_append : ∀ a b : List R, addUp (a ++ b) = addUp a + addUp b
  | [], b => by show _ = 0 + _; constructive_ring
  | r :: a, b => by show r + addUp (a ++ b) = r + addUp a + _; rw [addUp_append a b]; constructive_ring

/-- **T is a sum of m products**: m terms, each a part that reads one side times a part that reads the other. One term is no tie at all.
Shape: a table laid down in m sheets, each sheet a plain multiplication table. -/
def SumOfProducts (m : Nat) (T : X → Y → R) : Prop :=
  ∃ sheets : List ((X → R) × (Y → R)), sheets.length = m ∧ ∀ x y, T x y = addUp (sheets.map fun p => p.1 x * p.2 y)

theorem one_product (f : X → R) (g : Y → R) : SumOfProducts 1 fun x y => f x * g y :=
  ⟨[(f, g)], rfl, fun x y => by show f x * g y = f x * g y + 0; constructive_ring⟩

theorem SumOfProducts.add {m n : Nat} {T U : X → Y → R} (h : SumOfProducts m T) (k : SumOfProducts n U) :
    SumOfProducts (m + n) fun x y => T x y + U x y := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  exact ⟨a ++ b, by rw [List.length_append, ha, hb], fun x y => by
    show T x y + U x y = _; rw [List.map_append, addUp_append, ea, eb]⟩

/-- Empty sheets can always be added. -/
theorem SumOfProducts.more {m : Nat} {T : X → Y → R} (h : SumOfProducts m T) : ∀ n, SumOfProducts (m + n) T
  | 0 => h
  | n + 1 => by
    obtain ⟨a, ha, ea⟩ := h.more n
    refine ⟨(fun _ => 0, fun _ => 0) :: a, by rw [List.length_cons, ha]; rfl, fun x y => ?_⟩
    show _ = 0 * 0 + addUp _
    rw [ea]; constructive_ring

/-! ## A history: strands and meetings -/

/-- **A finite history.** Each strand carries one of two values. A meeting has an amplitude for the values on the strands it joins and for what is read off it, and looks at no
other strand. The meetings may be anything at all: reversible or not, any number of strands in and out, in any arrangement. -/
structure History (R Strand Meeting O : Type) where
  strands : List Strand
  once : strands.Nodup
  meetings : List Meeting
  joins : Meeting → Strand → Bool
  amp : Meeting → (Strand → Bool) → O → R
  looks_at_its_own : ∀ m σ σ' o, (∀ s, joins m s = true → σ s = σ' s) → amp m σ o = amp m σ' o

variable [DecidableEq Strand]

/-- Give strand s the value b. -/
def put (s : Strand) (b : Bool) (σ : Strand → Bool) : Strand → Bool := fun t => if t = s then b else σ t

/-- Add f up over both values of every strand in the list. -/
def overStrands : List Strand → ((Strand → Bool) → R) → (Strand → Bool) → R
  | [], f, σ => f σ
  | s :: ss, f, σ => overStrands ss f (put s false σ) + overStrands ss f (put s true σ)

/-- Multiply g over the list. -/
def multiplyOver {ι : Type} (g : ι → R) : List ι → R
  | [] => 1
  | m :: ms => g m * multiplyOver g ms

/-- **The history's table:** the amplitude of the readings x, added up over everything the strands may have carried. -/
def History.table (H : History R Strand Meeting O) (x : Meeting → O) : R :=
  overStrands H.strands (fun σ => multiplyOver (fun m => H.amp m σ (x m)) H.meetings) fun _ => false

/-- Does the strand join a meeting on side b of the cut? -/
def History.reaches (H : History R Strand Meeting O) (cut : Meeting → Bool) (b : Bool) (s : Strand) : Bool :=
  H.meetings.any fun m => (cut m == b) && H.joins m s

/-- **How many strands run between the two sides**: those that join a meeting on each. In 4.5.6's words, the entries the two sides share. -/
def History.across (H : History R Strand Meeting O) (cut : Meeting → Bool) : Nat :=
  shared H.strands (H.reaches cut false) (H.reaches cut true)

/-! ## Adding up over the strands -/

theorem put_put (s : Strand) (b c : Bool) (σ : Strand → Bool) : put s c (put s b σ) = put s c σ := by
  funext t; unfold put; by_cases h : t = s <;> simp only [h, ite_true, ite_false]

theorem put_comm {s t : Strand} (h : s ≠ t) (b c : Bool) (σ : Strand → Bool) : put s b (put t c σ) = put t c (put s b σ) := by
  funext r; unfold put
  by_cases hs : r = s
  · rw [ite_eq_left hs, ite_eq_right fun e => h (hs.symm.trans e), ite_eq_left hs]
  · rw [ite_eq_right hs]; by_cases ht : r = t
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right hs]

theorem over_add (f g : (Strand → Bool) → R) : ∀ ss σ, overStrands ss (fun τ => f τ + g τ) σ = overStrands ss f σ + overStrands ss g σ
  | [], _ => rfl
  | s :: ss, σ => by
    show overStrands ss _ _ + overStrands ss _ _ = (_ + _) + (_ + _)
    rw [over_add f g ss, over_add f g ss]; constructive_ring

theorem over_scale (c : R) (f : (Strand → Bool) → R) : ∀ ss σ, overStrands ss (fun τ => c * f τ) σ = c * overStrands ss f σ
  | [], _ => rfl
  | s :: ss, σ => by
    show overStrands ss _ _ + overStrands ss _ _ = c * (_ + _)
    rw [over_scale c f ss, over_scale c f ss]; constructive_ring

/-- A value given before adding up, to a strand not in the list, can be given inside. -/
theorem over_put {t : Strand} (b : Bool) (f : (Strand → Bool) → R) : ∀ ss, ¬ t ∈ ss → ∀ σ,
    overStrands ss f (put t b σ) = overStrands ss (fun τ => f (put t b τ)) σ
  | [], _, _ => rfl
  | s :: ss, h, σ => by
    have hs : s ≠ t := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := over_put b f ss fun m => h (List.mem_cons_of_mem _ m)
    show overStrands ss _ _ + overStrands ss _ _ = overStrands ss _ _ + overStrands ss _ _
    rw [put_comm hs, put_comm hs, ih, ih]

/-- What f doesn't see, its sum doesn't see. -/
theorem over_blind {t : Strand} {f : (Strand → Bool) → R} (h : ∀ b σ, f (put t b σ) = f σ) (b : Bool) : ∀ ss σ,
    overStrands ss f (put t b σ) = overStrands ss f σ
  | [], σ => h b σ
  | s :: ss, σ => by
    show overStrands ss _ _ + overStrands ss _ _ = overStrands ss _ _ + overStrands ss _ _
    by_cases e : s = t
    · subst e; rw [put_put, put_put]
    · rw [put_comm e, put_comm e, over_blind h b ss, over_blind h b ss]

/-- **The one step.** Let f see only strands with p, and g only strands with q. Adding f · g up over all strands is: hold the values of the strands that both see, add f up over its
own strands and g over the rest, and multiply. Shape: once the shared strands are held still, the history falls into two pieces.
Formal: ∑ over ss of f·g = ∑ over (p and q) of (∑ over (p, not q) of f) · (∑ over (not p) of g). -/
theorem hold_the_shared {p q : Strand → Bool} {f g : (Strand → Bool) → R} (hf : ∀ s, p s = false → ∀ b σ, f (put s b σ) = f σ)
    (hg : ∀ s, q s = false → ∀ b σ, g (put s b σ) = g σ) : ∀ ss : List Strand, ss.Nodup → ∀ σ,
    overStrands ss (fun τ => f τ * g τ) σ =
      overStrands (ss.filter fun s => p s && q s)
        (fun τ => overStrands (ss.filter fun s => p s && !q s) f τ * overStrands (ss.filter fun s => !p s) g τ) σ
  | [], _, _ => rfl
  | s :: ss, nd, σ => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have ih := hold_the_shared hf hg ss nd'
    have out : ∀ r : Strand → Bool, ¬ s ∈ ss.filter r := fun r h => hs (List.mem_filter.1 h).1
    show overStrands ss _ (put s false σ) + overStrands ss _ (put s true σ) = _
    rw [ih, ih]
    cases hp : p s with
    | true =>
      cases hq : q s with
      | true =>
        rw [List.filter_cons_of_pos (by rw [hp, hq]; rfl), List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_neg (by rw [hp]; decide)]
        rfl
      | false =>
        rw [List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_pos (p := fun s => p s && !q s) (by rw [hp, hq]; rfl),
          List.filter_cons_of_neg (p := fun s => !p s) (by rw [hp]; decide), over_put _ _ _ (out _), over_put _ _ _ (out _), ← over_add]
        refine congrArg (fun F => overStrands _ F σ) (funext fun τ => ?_)
        show _ * overStrands _ g (put s false τ) + _ * overStrands _ g (put s true τ) = (_ + _) * _
        rw [over_blind (hg s hq), over_blind (hg s hq)]; constructive_ring
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp, Bool.false_and]; decide), List.filter_cons_of_neg (p := fun s => p s && !q s) (by rw [hp, Bool.false_and]; decide),
        List.filter_cons_of_pos (p := fun s => !p s) (by rw [hp]; rfl), over_put _ _ _ (out _), over_put _ _ _ (out _), ← over_add]
      refine congrArg (fun F => overStrands _ F σ) (funext fun τ => ?_)
      show overStrands _ f (put s false τ) * _ + overStrands _ f (put s true τ) * _ = _ * (_ + _)
      rw [over_blind (hf s hp), over_blind (hf s hp)]; constructive_ring

/-- Each strand held still doubles the number of products. -/
theorem products_from_strands (f : X → (Strand → Bool) → R) (g : Y → (Strand → Bool) → R) : ∀ (ss : List Strand) σ,
    SumOfProducts (2 ^ ss.length) fun x y => overStrands ss (fun τ => f x τ * g y τ) σ
  | [], σ => one_product (fun x => f x σ) fun y => g y σ
  | s :: ss, σ => by
    have := (products_from_strands f g ss (put s false σ)).add (products_from_strands f g ss (put s true σ))
    rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ] at this
    exact this

/-! ## The limit -/

/-- The meetings on side b, multiplied; the others count as 1. -/
def History.sidePart (H : History R Strand Meeting O) (cut : Meeting → Bool) (b : Bool) (x : Meeting → O) (σ : Strand → Bool) : R :=
  multiplyOver (fun m => if cut m = b then H.amp m σ (x m) else 1) H.meetings

omit [DecidableEq Strand] in
theorem sides_multiply (H : History R Strand Meeting O) (cut : Meeting → Bool) (x y : Meeting → O) (σ : Strand → Bool) :
    multiplyOver (fun m => H.amp m σ (if cut m then y m else x m)) H.meetings = H.sidePart cut false x σ * H.sidePart cut true y σ := by
  unfold History.sidePart
  induction H.meetings with
  | nil => show (1 : R) = 1 * 1; constructive_ring
  | cons m ms ih =>
    show H.amp m σ (if cut m then y m else x m) * _ = ((if cut m = false then H.amp m σ (x m) else 1) * _) * ((if cut m = true then H.amp m σ (y m) else 1) * _)
    rw [ih]
    cases cut m
    · rw [ite_eq_left (c := false = false) rfl, ite_eq_right (c := false = true) (by decide), ite_eq_right (c := false = true) (by decide)]; constructive_ring
    · rw [ite_eq_left (c := true = true) rfl, ite_eq_left (c := true = true) rfl, ite_eq_right (c := true = false) (by decide)]; constructive_ring

/-- A side doesn't see a strand that joins none of its meetings. -/
theorem side_blind (H : History R Strand Meeting O) (cut : Meeting → Bool) (b : Bool) (x : Meeting → O) (s : Strand) (h : H.reaches cut b s = false)
    (c : Bool) (σ : Strand → Bool) : H.sidePart cut b x (put s c σ) = H.sidePart cut b x σ := by
  unfold History.reaches at h
  unfold History.sidePart
  revert h
  induction H.meetings with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 (List.any_cons.symm.trans h)
    show (if cut m = b then _ else _) * _ = (if cut m = b then _ else _) * _
    rw [ih h2]
    by_cases e : cut m = b
    · have j : H.joins m s = false := by
        rw [e] at h1; cases b <;> exact h1
      rw [ite_eq_left e, ite_eq_left e, H.looks_at_its_own m (put s c σ) σ (x m) fun t ht => by
        unfold put; exact ite_eq_right fun q => by rw [q, j] at ht; cases ht]
    · rw [ite_eq_right e, ite_eq_right e]

/-- **Two regions are tied by at most the strands between them.**
Plain words: divide the meetings of any finite history into two sides. If n strands run between them, everything the readings on the two sides have in common fits in 2ⁿ products. Hold those n strands still and the
history falls apart; there are 2ⁿ ways to hold them.
Formal: with x read on one side and y on the other, the history's table is a sum of 2^(H.across cut) products, over any commutative ring. -/
theorem tied_by_strands_across (H : History R Strand Meeting O) (cut : Meeting → Bool) :
    SumOfProducts (2 ^ H.across cut) fun x y : Meeting → O => H.table fun m => if cut m then y m else x m := by
  have split : ∀ x y : Meeting → O, H.table (fun m => if cut m then y m else x m) =
      overStrands (H.strands.filter fun s => H.reaches cut false s && H.reaches cut true s) (fun τ =>
        overStrands (H.strands.filter fun s => H.reaches cut false s && !H.reaches cut true s) (H.sidePart cut false x) τ *
        overStrands (H.strands.filter fun s => !H.reaches cut false s) (H.sidePart cut true y) τ) fun _ => false := fun x y => by
    unfold History.table
    rw [show (fun σ => multiplyOver (fun m => H.amp m σ (if cut m then y m else x m)) H.meetings) =
      fun σ => H.sidePart cut false x σ * H.sidePart cut true y σ from funext (sides_multiply H cut x y)]
    exact hold_the_shared (side_blind H cut false x) (side_blind H cut true y) H.strands H.once _
  simp only [split]
  have n : H.across cut = (H.strands.filter fun s => H.reaches cut false s && H.reaches cut true s).length := List.countP_eq_length_filter
  rw [n]
  exact products_from_strands _ _ _ _

/-- **The cheapest cut.** Let only some meetings be read, and divide those readings into two regions. Any way to divide the meetings behind them that keeps the readings on their
own sides gives a limit; so the fewest strands does. Shape: a net pulled apart at its narrowest place. -/
theorem tied_by_the_cheapest_cut (H : History R Strand Meeting O) (read : Meeting → Bool) (silent : ∀ m, read m = false → ∀ σ o o', H.amp m σ o = H.amp m σ o')
    (region cut : Meeting → Bool) (keeps : ∀ m, read m = true → cut m = region m) :
    SumOfProducts (2 ^ H.across cut) fun x y : Meeting → O => H.table fun m => if region m then y m else x m := by
  have same : ∀ x y : Meeting → O, H.table (fun m => if region m then y m else x m) = H.table fun m => if cut m then y m else x m := fun x y => by
    unfold History.table
    refine congrArg (fun F => overStrands H.strands F _) (funext fun σ => ?_)
    refine congrArg (fun F => multiplyOver F H.meetings) (funext fun m => ?_)
    cases h : read m with
    | true => show H.amp m σ (if region m then _ else _) = H.amp m σ (if cut m then _ else _); rw [keeps m h]
    | false => exact silent m h _ _ _
  simp only [same]
  exact tied_by_strands_across H cut

/-! ## The limit is met -/

section Met

open LinearAlgebraCirc.SquareTables Moves.Limits.SeriesProduct CircleOp.E

/-- The table with 1 where the two readings match and 0 elsewhere. -/
def matching (i j : Nat) : R := if i = j then 1 else 0

omit [DecidableEq Strand] in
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

/-- **n full pairs.** Strand s is made on one side and read there, and read on the other side too: both readings show its value. -/
def fullPairs (R : Type) [CommRing R] (ss : List Strand) (once : ss.Nodup) : History R Strand (Strand × Bool) Bool where
  strands := ss
  once := once
  meetings := ss.map (·, false) ++ ss.map (·, true)
  joins m s := decide (m.1 = s)
  amp m σ o := if σ m.1 = o then 1 else 0
  looks_at_its_own m σ σ' o h := by rw [h m.1 (decide_eq_true rfl)]

omit [DecidableEq Strand] in
theorem multiply_append {ι : Type} (g : ι → R) : ∀ a b : List ι, multiplyOver g (a ++ b) = multiplyOver g a * multiplyOver g b
  | [], b => by show _ = 1 * _; constructive_ring
  | m :: a, b => by show g m * multiplyOver g (a ++ b) = g m * _ * _; rw [multiply_append g a b]; constructive_ring

omit [DecidableEq Strand] in
theorem multiply_map {ι κ : Type} (g : κ → R) (e : ι → κ) : ∀ a : List ι, multiplyOver g (a.map e) = multiplyOver (fun i => g (e i)) a
  | [] => rfl
  | m :: a => congrArg (g (e m) * ·) (multiply_map g e a)

omit [DecidableEq Strand] in
theorem multiply_two {ι : Type} (g h : ι → R) : ∀ a : List ι, multiplyOver g a * multiplyOver h a = multiplyOver (fun i => g i * h i) a
  | [] => by show (1 : R) * 1 = 1; constructive_ring
  | m :: a => by show (g m * _) * (h m * _) = (g m * h m) * _; rw [← multiply_two g h a]; constructive_ring

/-- Strands that each have a factor of their own add up one at a time. -/
theorem over_each_its_own (g : Strand → Bool → R) : ∀ ss : List Strand, ss.Nodup → ∀ σ,
    overStrands ss (fun τ => multiplyOver (fun s => g s (τ s)) ss) σ = multiplyOver (fun s => g s false + g s true) ss
  | [], _, _ => rfl
  | s :: ss, nd, σ => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have rest : ∀ b τ, multiplyOver (fun t => g t (put s b τ t)) ss = multiplyOver (fun t => g t (τ t)) ss := by
      intro b τ
      have : ∀ l : List Strand, (∀ t ∈ l, t ≠ s) → multiplyOver (fun t => g t (put s b τ t)) l = multiplyOver (fun t => g t (τ t)) l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons t l il =>
          intro h
          show g t (put s b τ t) * _ = g t (τ t) * _
          rw [il fun r hr => h r (List.mem_cons_of_mem _ hr)]
          unfold put; rw [ite_eq_right (h t (List.mem_cons_self ..))]
      exact this ss fun t ht e => hs (e ▸ ht)
    have each : ∀ b, overStrands ss (fun τ => g s (τ s) * multiplyOver (fun t => g t (τ t)) ss) (put s b σ) =
        g s b * multiplyOver (fun s => g s false + g s true) ss := by
      intro b
      rw [over_put b _ ss hs, ← over_each_its_own g ss nd' σ, ← over_scale]
      refine congrArg (fun F => overStrands ss F σ) (funext fun τ => ?_)
      rw [rest b τ]; unfold put; rw [ite_eq_left rfl]
    show overStrands ss (fun τ => g s (τ s) * multiplyOver (fun t => g t (τ t)) ss) _ + overStrands ss (fun τ => g s (τ s) * multiplyOver (fun t => g t (τ t)) ss) _ = (g s false + g s true) * _
    rw [each, each]; constructive_ring

/-- The readings of n full pairs match, pair by pair. -/
theorem full_pairs_table (ss : List Strand) (once : ss.Nodup) (x y : Strand → Bool) :
    (fullPairs R ss once).table (fun m => if m.2 then y m.1 else x m.1) = multiplyOver (fun s => if x s = y s then 1 else 0) ss := by
  show overStrands ss (fun σ => multiplyOver _ (ss.map (·, false) ++ ss.map (·, true))) _ = _
  have one : (fun σ : Strand → Bool => multiplyOver (fun m : Strand × Bool => (fullPairs R ss once).amp m σ (if m.2 then y m.1 else x m.1)) (ss.map (·, false) ++ ss.map (·, true))) =
      fun σ => multiplyOver (fun s => (if σ s = x s then (1 : R) else 0) * (if σ s = y s then 1 else 0)) ss := by
    funext σ
    rw [multiply_append, multiply_map, multiply_map]
    exact multiply_two (fun s => if σ s = x s then (1 : R) else 0) (fun s => if σ s = y s then 1 else 0) ss
  rw [one, over_each_its_own (fun s b => (if b = x s then (1 : R) else 0) * (if b = y s then 1 else 0)) ss once]
  refine congrArg (fun F => multiplyOver F ss) (funext fun s => ?_)
  cases x s <;> cases y s <;> simp <;> constructive_ring

/-- Setting number i of the strands: i's binary digits. -/
def digits : List Strand → Nat → Strand → Bool
  | [], _ => fun _ => false
  | s :: ss, i => put s (decide (i % 2 = 1)) (digits ss (i / 2))

/-- Two numbers below 2ⁿ with the same digits are the same number. -/
theorem digits_tell : ∀ ss : List Strand, ss.Nodup → ∀ i j, i < 2 ^ ss.length → j < 2 ^ ss.length → (∀ s ∈ ss, digits ss i s = digits ss j s) → i = j
  | [], _, i, j, hi, hj, _ => (Nat.lt_one_iff.1 hi).trans (Nat.lt_one_iff.1 hj).symm
  | s :: ss, nd, i, j, hi, hj, h => by
    obtain ⟨hs, nd'⟩ := List.nodup_cons.1 nd
    have half : ∀ {a}, a < 2 ^ (s :: ss).length → a / 2 < 2 ^ ss.length := fun {a} ha =>
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_succ]; exact ha)
    have up := digits_tell ss nd' (i / 2) (j / 2) (half hi) (half hj) fun t ht => by
      have := h t (List.mem_cons_of_mem _ ht)
      have ne : t ≠ s := fun e => hs (e ▸ ht)
      unfold digits put at this; rw [ite_eq_right ne, ite_eq_right ne] at this; exact this
    have low : i % 2 = j % 2 := by
      have := h s (List.mem_cons_self ..)
      unfold digits put at this; rw [ite_eq_left rfl, ite_eq_left rfl] at this
      rcases Nat.mod_two_eq_zero_or_one i with a | a <;> rcases Nat.mod_two_eq_zero_or_one j with b | b <;> rw [a, b] at this ⊢ <;> exact absurd this (by decide)
    rw [← Nat.div_add_mod i 2, ← Nat.div_add_mod j 2, up, low]

omit [DecidableEq Strand] in
theorem multiply_match (x y : Strand → Bool) : ∀ ss : List Strand,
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
def sheet {ι : Type} (z : ι) : List ι → Nat → ι
  | [], _ => z
  | p :: _, 0 => p
  | _ :: l, i + 1 => sheet z l i

omit [DecidableEq Strand] in
theorem addUp_as_rsum (F : ((X → R) × (Y → R)) → R) (z : (X → R) × (Y → R)) : ∀ l : List ((X → R) × (Y → R)),
    addUp (l.map F) = rsum (fun i => F (sheet z l i)) l.length
  | [] => rfl
  | p :: l => by
    show F p + addUp (l.map F) = _
    rw [List.length_cons, rsum_shift, addUp_as_rsum F z l]; rfl

/-- **The limit is met.** n full pairs across a cut can't be written with fewer than 2ⁿ products, over any commutative ring in which 1 isn't 0. -/
theorem full_pairs_need_all (one : (1 : R) ≠ 0) (ss : List Strand) (once : ss.Nodup) {m : Nat}
    (h : SumOfProducts m fun x y : Strand × Bool → Bool => (fullPairs R ss once).table fun e => if e.2 then y e else x e) : 2 ^ ss.length ≤ m := by
  rcases Nat.lt_or_ge m (2 ^ ss.length) with few | ok
  · obtain ⟨sheets, hm, e⟩ := h
    let z : ((Strand × Bool → Bool) → R) × ((Strand × Bool → Bool) → R) := (fun _ => 0, fun _ => 0)
    refine (match_needs_all (R := R) one few (f := fun i l => (sheet z sheets l).1 fun e => digits ss i e.1)
      (g := fun l j => (sheet z sheets l).2 fun e => digits ss j e.1) fun i j hi hj => ?_).elim
    have t := e (fun e => digits ss i e.1) fun e => digits ss j e.1
    rw [addUp_as_rsum _ z, hm] at t
    refine Eq.trans ?_ t
    show _ = (fullPairs R ss once).table fun e => if e.2 then digits ss j e.1 else digits ss i e.1
    rw [full_pairs_table, multiply_match]
    unfold matching
    by_cases q : i = j
    · rw [ite_eq_left q, ite_eq_left fun s _ => by rw [q]]
    · rw [ite_eq_right q, ite_eq_right fun c => q (digits_tell ss once i j hi hj c)]
  · exact ok

end Met

end StrandsAcrossACut
