/-
# A curve builds one set of layer aggregates (9.2.5.9.1.1)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_1__curved-edges/

  A walk of straight steps composes to its layer aggregates: lengths, faces, boxes and so on (page 9.2.5.9.1). Here a
  curve gets them too. Cut the curve anywhere, compose the steps, and the layer aggregates barely depend on the cut: two cuts whose steps
  are at most δ wide give entries within a fixed multiple of δ (`walkSum_two_cuts_close`). That is where the corners are
  handled, once, for every layer. So finer cuts close in on one set of constructive reals, `Curve.layerAggregates`, and
  length, face and box are read off it as fields.

  Composing curves composes their layer aggregates (`Curve.yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point`), with no new
  estimate: cut each part, join the cuts, and the finite layer aggregates compose.

  Known math: the signature of a path of bounded speed, its shuffle relation in degree two and its composition rule
  (Chen). Ours: the route by comparing two cuts directly, the values as constructive reals over any ordered field, in
  core Lean with no real numbers and no choice.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_14__Integral

-- The even grid's `boxPoint` facts, declared on page 9.2.5.4.14 under these names.
namespace Moves.Limits.BoxAreas
end Moves.Limits.BoxAreas

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. Reading a walk's layer aggregates one letter at a time -/

section Finite
variable {R ι : Type} [CommRing R]

/-- Composing with one more straight step touches only the last letter. -/
theorem cutSum_step (v : ι → R) (j : ι) : ∀ (a : List ι → R) (w : List ι), cutSum a (step v).entry (w ++ [j]) = a w * v j
  | a, [] => by show a [] * v j + a [j] * 0 = a [] * v j; constructive_ring
  | a, i :: w => by
    have z : (step v).entry (i :: (w ++ [j])) = 0 := by
      match w with
      | [] => rfl
      | _ :: _ => rfl
    show a [] * (step v).entry (i :: (w ++ [j])) + cutSum (fun u => a (i :: u)) (step v).entry (w ++ [j]) = _
    rw [z, cutSum_step v j (fun u => a (i :: u)) w]; constructive_ring

/-- **The running sums of a walk**, one letter at a time: the sum for the letters so far, times the next step in the new
    letter's direction, added up over the walk. The word is read last letter first. -/
def walkSum (P : Nat → ι → R) : List ι → Nat → R
  | [], _ => 1
  | j :: w, m => rsum (fun s => walkSum P w s * (P (s + 1) j - P s j)) m

/-- **Every layer of a walk's aggregates is an area under the layer before it**: the entry at a word ending in j adds up the
    entry without j, so far, times the next step along j. -/
theorem entry_layerAggregatesThroughCorners (P : Nat → ι → R) (j : ι) : ∀ (w : List ι) (m : Nat),
    (layerAggregatesThroughCorners 1 P m).entry (w.reverse ++ [j]) = walkSum P (j :: w) m
  | w, 0 => by
    show (0 : R) = 0; rfl
  | w, m + 1 => by
    have ih := entry_layerAggregatesThroughCorners P j w m
    rw [layerAggregatesThroughCorners_succ]
    show (layerAggregatesThroughCorners 1 P m).entry (w.reverse ++ [j]) + (step fun i => P (m + 1) i - P m i).entry (w.reverse ++ [j])
      + 1 * cutSum (layerAggregatesThroughCorners 1 P m).entry (step fun i => P (m + 1) i - P m i).entry (w.reverse ++ [j]) = _
    rw [cutSum_step, ih]
    show _ = walkSum P (j :: w) m + walkSum P w m * (P (m + 1) j - P m j)
    match w with
    | [] =>
      show walkSum P [j] m + (P (m + 1) j - P m j) + 1 * ((layerAggregatesThroughCorners 1 P m).entry [] * (P (m + 1) j - P m j)) = walkSum P [j] m + 1 * (P (m + 1) j - P m j)
      rw [LayerAggregates.empty]; constructive_ring
    | i :: u =>
      have z : (step fun i => P (m + 1) i - P m i).entry ((i :: u).reverse ++ [j]) = 0 := by
        rw [List.reverse_cons]
        match u.reverse with
        | [] => rfl
        | [_] => rfl
        | _ :: _ :: _ => rfl
      have e := entry_layerAggregatesThroughCorners P i u m
      rw [z, List.reverse_cons, e]; constructive_ring

/-- A walk's running sums only look at the corners reached so far. -/
theorem walkSum_congr {P Q : Nat → ι → R} : ∀ (w : List ι) (m : Nat), (∀ t, t ≤ m → P t = Q t) → walkSum P w m = walkSum Q w m
  | [], _, _ => rfl
  | j :: w, m, h => by
    unfold walkSum
    exact rsum_congr m fun s hs => by
      rw [walkSum_congr w s fun t ht => h t (Nat.le_trans ht (Nat.le_of_lt hs)), h s (Nat.le_of_lt hs), h (s + 1) hs]

/-- Where a walk stands doesn't matter to its running sums. -/
theorem walkSum_shift (P : Nat → ι → R) (s : ι → R) : ∀ (w : List ι) (m : Nat), walkSum (fun t i => P t i + s i) w m = walkSum P w m
  | [], _ => rfl
  | j :: w, m => rsum_congr m fun t _ => by
      rw [walkSum_shift P s w t]; show _ * (P (t + 1) j + s j - (P t j + s j)) = _; constructive_ring

/-! ### Putting one letter into a word -/

/-- **insertedSum f j w**: put the letter j into the word w at every place, one place at a time, and add up what f holds.
    Plain words: for the word "up, across" and the letter "back": back up across, up back across, up across back.
    Formal: insertedSum f j [] = f [j] and insertedSum f j (i :: w) = f (j :: i :: w) + insertedSum (f ∘ (i :: ·)) j w.
    Standard terms: the shuffle product with a single letter. -/
def insertedSum (f : List ι → R) (j : ι) : List ι → R
  | [] => f [j]
  | i :: w => f (j :: i :: w) + insertedSum (fun u => f (i :: u)) j w

/-- A letter put into a word with i at the end goes in before that i, or after it. -/
theorem insertedSum_append (j i : ι) : ∀ (f : List ι → R) (w : List ι),
    insertedSum f j (w ++ [i]) = insertedSum (fun u => f (u ++ [i])) j w + f (w ++ [i, j])
  | _, [] => rfl
  | f, h :: w => by
    show f (j :: h :: (w ++ [i])) + insertedSum (fun u => f (h :: u)) j (w ++ [i])
      = (f (j :: h :: (w ++ [i])) + insertedSum (fun u => f (h :: (u ++ [i]))) j w) + f (h :: (w ++ [i, j]))
    rw [insertedSum_append j i (fun u => f (h :: u)) w]; constructive_ring

/-- Read every word backwards and nothing changes. -/
theorem insertedSum_reverse (j : ι) : ∀ (w : List ι) (f : List ι → R),
    insertedSum (fun u => f u.reverse) j w = insertedSum f j w.reverse
  | [], _ => rfl
  | i :: w, f => by
    rw [List.reverse_cons, insertedSum_append]
    show f ((j :: i :: w).reverse) + insertedSum (fun u => f (i :: u).reverse) j w = _
    simp only [List.reverse_cons]
    rw [insertedSum_reverse j w (fun u => f (u ++ [i])), List.append_assoc]
    show f (w.reverse ++ [i, j]) + _ = _; constructive_ring

/-- Putting a letter in and adding along a walk may be done in either order. -/
theorem insertedSum_rsum (j : ι) (c : Nat → R) (m : Nat) : ∀ (w : List ι) (F : Nat → List ι → R),
    insertedSum (fun u => rsum (fun s => F s u * c s) m) j w = rsum (fun s => insertedSum (F s) j w * c s) m
  | [], _ => rfl
  | i :: w, F => by
    show rsum _ m + insertedSum (fun u => rsum (fun s => F s (i :: u) * c s) m) j w = _
    rw [insertedSum_rsum j c m w (fun s u => F s (i :: u)), ← rsum_add]
    exact rsum_congr m fun s _ => by
      show _ = (F s (j :: i :: w) + insertedSum (fun u => F s (i :: u)) j w) * c s; constructive_ring

/-- What the corners of a stepped walk add when j is put into the word w. -/
def insertCorners (P : Nat → ι → R) (j : ι) : List ι → Nat → R
  | [], _ => 0
  | i :: w, m => rsum (fun s => (insertCorners P j w s + walkSum P w s * (P (s + 1) j - P s j)) * (P (s + 1) i - P s i)) m

/-- **A walk's sum times its length in j puts j into the word at every place, and adds the corners** where j and a letter
    move in one step. Summation by parts, once for each letter. Standard terms: the quasi-shuffle relation with one letter. -/
theorem walkSum_mul_length (P : Nat → ι → R) (j : ι) : ∀ (w : List ι) (m : Nat),
    walkSum P w m * (P m j - P 0 j) = insertedSum (fun u => walkSum P u m) j w + insertCorners P j w m
  | [], m => by
    show 1 * (P m j - P 0 j) = rsum (fun s => 1 * (P (s + 1) j - P s j)) m + 0
    rw [rsum_mul, rsum_telescope (fun s => P s j)]; constructive_ring
  | i :: w, m => by
    have e : insertedSum (fun u => walkSum P u m) j (i :: w)
        = rsum (fun s => walkSum P (i :: w) s * (P (s + 1) j - P s j)) m
          + rsum (fun s => insertedSum (fun u => walkSum P u s) j w * (P (s + 1) i - P s i)) m := by
      rw [← insertedSum_rsum j (fun s => P (s + 1) i - P s i) m w (fun s u => walkSum P u s)]; rfl
    rw [e]
    show _ = _ + rsum (fun s => (insertCorners P j w s + walkSum P w s * (P (s + 1) j - P s j)) * (P (s + 1) i - P s i)) m
    have t := rsum_telescope (fun s => walkSum P (i :: w) s * (P s j - P 0 j)) m
    have z : walkSum P (i :: w) 0 = 0 := rfl
    rw [z] at t
    have t' : walkSum P (i :: w) m * (P m j - P 0 j)
        = rsum (fun k => walkSum P (i :: w) (k + 1) * (P (k + 1) j - P 0 j) - walkSum P (i :: w) k * (P k j - P 0 j)) m := by
      rw [t]; constructive_ring
    rw [t', ← rsum_add, ← rsum_add]
    refine rsum_congr m fun s _ => ?_
    have ih := walkSum_mul_length P j w s
    have up : walkSum P (i :: w) (s + 1) = walkSum P (i :: w) s + walkSum P w s * (P (s + 1) i - P s i) := rfl
    rw [up]
    calc _ = walkSum P (i :: w) s * (P (s + 1) j - P s j) + (walkSum P w s * (P s j - P 0 j)) * (P (s + 1) i - P s i)
          + walkSum P w s * (P (s + 1) j - P s j) * (P (s + 1) i - P s i) := by constructive_ring
      _ = _ := by rw [ih]; constructive_ring

/-! ### Undo -/

/-- Two cut sums agree when their products agree at every cut of the word. -/
theorem cutSum_congr_cuts {b b' : List ι → R} : ∀ (w : List ι) (a a' : List ι → R),
    (∀ u v, u ++ v = w → a u * b v = a' u * b' v) → cutSum a b w = cutSum a' b' w
  | [], _, _, h => h [] [] rfl
  | i :: w, a, a', h => by
    show a [] * b (i :: w) + cutSum (fun u => a (i :: u)) b w = a' [] * b' (i :: w) + cutSum (fun u => a' (i :: u)) b' w
    rw [h [] (i :: w) rfl, cutSum_congr_cuts w (fun u => a (i :: u)) (fun u => a' (i :: u)) fun u v e => h (i :: u) v (congrArg (i :: ·) e)]

theorem cutSum_congr_right {b b' : List ι → R} (a : List ι → R) (w : List ι) (h : ∀ u, u.length ≤ w.length → b u = b' u) :
    cutSum a b w = cutSum a b' w :=
  cutSum_congr_cuts w a a fun u v e => by rw [h v (by rw [← e, List.length_append]; exact Nat.le_add_left _ _)]

/-- Because layer aggregates hold nothing for the empty word, composing after it looks only at strictly shorter words. -/
theorem cutSum_congr_shorter (a : LayerAggregates R ι) {b b' : List ι → R} (w : List ι) (h : ∀ u, u.length < w.length → b u = b' u) :
    cutSum a.entry b w = cutSum a.entry b' w := by
  match w with
  | [] => simp only [cutSum]; rw [a.empty]; constructive_ring
  | i :: w =>
    simp only [cutSum]
    rw [a.empty, cutSum_congr_right (fun u => a.entry (i :: u)) w fun u hu => h u (Nat.lt_succ_of_le hu)]; constructive_ring

theorem compose_rest (k : R) (a : LayerAggregates R ι) : compose k a rest = a := by
  apply LayerAggregates.ext; funext w
  show a.entry w + 0 + k * cutSum a.entry (fun _ => 0) w = a.entry w
  rw [cutSum_zero_right]; constructive_ring

/-- The undo, worked out for words of up to n letters. -/
def undoUpTo (k : R) (a : LayerAggregates R ι) : Nat → List ι → R
  | 0, _ => 0
  | n + 1, w => -a.entry w - k * cutSum a.entry (undoUpTo k a n) w

theorem undoUpTo_succ (k : R) (a : LayerAggregates R ι) : ∀ (n : Nat) (w : List ι), w.length ≤ n → undoUpTo k a (n + 1) w = undoUpTo k a n w
  | 0, [], _ => by simp only [undoUpTo, cutSum]; rw [a.empty]; constructive_ring
  | n + 1, w, h => by
    show -a.entry w - k * cutSum a.entry (undoUpTo k a (n + 1)) w = -a.entry w - k * cutSum a.entry (undoUpTo k a n) w
    rw [cutSum_congr_shorter a w fun u hu => undoUpTo_succ k a n u (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hu h))]

theorem undoUpTo_length (k : R) (a : LayerAggregates R ι) (w : List ι) : ∀ d, undoUpTo k a (w.length + d) w = undoUpTo k a w.length w
  | 0 => rfl
  | d + 1 => (undoUpTo_succ k a (w.length + d) w (Nat.le_add_right _ _)).trans (undoUpTo_length k a w d)

/-- **undo**: the layer aggregates that take a walk's back to rest.
    Plain words: walk out, then compose with this, and every length, area and volume is gone. Every set of layer aggregates has an
    undo, on every dial: unlike a single number, it has no slope that could be 0.
    Formal: the entries solve undo w = −a w − k·(the cut sum of a with undo), one layer at a time, since only shorter words
    enter. Standard terms: the inverse in the group of signatures (rough paths); for a walk, the walk run backwards. -/
def LayerAggregates.undo (k : R) (a : LayerAggregates R ι) : LayerAggregates R ι where
  entry w := undoUpTo k a w.length w
  empty := rfl

theorem compose_undo (k : R) (a : LayerAggregates R ι) : compose k a (a.undo k) = rest := by
  apply LayerAggregates.ext; funext w
  show a.entry w + undoUpTo k a w.length w + k * cutSum a.entry (fun u => undoUpTo k a u.length u) w = 0
  have c : cutSum a.entry (fun u => undoUpTo k a u.length u) w = cutSum a.entry (undoUpTo k a w.length) w :=
    cutSum_congr_shorter a w fun u hu => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hu)
      rw [hd]; exact (undoUpTo_length k a u d).symm
  rw [c, ← undoUpTo_succ k a w.length w (Nat.le_refl _)]
  show a.entry w + (-a.entry w - k * cutSum a.entry (undoUpTo k a w.length) w) + k * cutSum a.entry (undoUpTo k a w.length) w = 0
  constructive_ring

theorem undo_compose (k : R) (a : LayerAggregates R ι) : compose k (a.undo k) a = rest := by
  rw [← compose_rest k (compose k (a.undo k) a), ← compose_undo k (a.undo k), compose_assoc, ← compose_assoc k a,
    compose_undo, rest_compose]

end Finite

/-! ## 2. Curves and cuts -/

section Curves
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Curve**: a moving point with a top speed.
    Plain words: at each time between a and b the curve has a place in every direction, and it never moves faster than
    `speed`.
    Formal: coordinates `place i : α → α` with |place i y − place i x| ≤ speed·(y − x) for a ≤ x ≤ y ≤ b.
    Standard terms: a Lipschitz path (analysis); a parametrised curve of bounded velocity (physics, graphics). -/
structure Curve (ι : Type) (a b : α) where
  le : a ≤ b
  /-- **place**: where the curve is, in each direction, at each time. Formal: place i t, the i-th coordinate at t. -/
  place : ι → α → α
  /-- **speed**: a bound on how fast any coordinate moves. Formal: the constant L in |Δ place| ≤ L·Δt. -/
  speed : α
  speed_nonneg : 0 ≤ speed
  steady : ∀ i, SlopeBound (place i) a b speed

/-- **A cut of [a, b]**: times p 0 = a ≤ p 1 ≤ … ≤ p m = b with every step at most δ. Standard terms: a partition of mesh
    at most δ. -/
structure IsCut (p : Nat → α) (m : Nat) (a b δ : α) : Prop where
  start : p 0 = a
  stop : p m = b
  rises : ∀ t, t < m → p t ≤ p (t + 1)
  narrow : ∀ t, t < m → p (t + 1) - p t ≤ δ

/-- A cut with steps at most δ also has steps at most anything wider. -/
theorem IsCut.widen {p : Nat → α} {m : Nat} {a b δ δ' : α} (h : IsCut p m a b δ) (hd : δ ≤ δ') : IsCut p m a b δ' :=
  ⟨h.start, h.stop, h.rises, fun t ht => OrderedFieldFacts.le_trans (h.narrow t ht) hd⟩

theorem IsCut.inside {p : Nat → α} {m : Nat} {a b δ : α} (h : IsCut p m a b δ) : ∀ t, t ≤ m → a ≤ p t ∧ p t ≤ b := by
  have up : ∀ t, t ≤ m → a ≤ p t := fun t => by
    induction t with
    | zero => intro _; rw [h.start]; exact OrderedFieldFacts.le_refl
    | succ t ih => intro ht; exact OrderedFieldFacts.le_trans (ih (Nat.le_of_lt ht)) (h.rises t ht)
  have down : ∀ d t, t + d = m → p t ≤ b := fun d => by
    induction d with
    | zero => intro t ht; rw [← h.stop, ← ht]; exact OrderedFieldFacts.le_refl
    | succ d ih => intro t ht; exact OrderedFieldFacts.le_trans (h.rises t (by constructive_linarith)) (ih (t + 1) (by constructive_linarith))
  exact fun t ht => ⟨up t ht, down (m - t) t (Nat.add_sub_cancel' ht)⟩

/-! ### Holding a time inside a step -/

/-- **clamp**: the time c, held between lo and hi. Standard terms: clamp (graphics, programming). -/
def clamp (lo hi c : α) : α := if c ≤ lo then lo else if hi ≤ c then hi else c

theorem clamp_of_le {lo hi c : α} (h : c ≤ lo) : clamp lo hi c = lo := by unfold clamp; rw [ite_eq_left h]

theorem clamp_of_ge {lo hi c : α} (h0 : lo ≤ hi) (h : hi ≤ c) : clamp lo hi c = hi := by
  unfold clamp
  by_cases h1 : c ≤ lo
  · rw [ite_eq_left h1]; constructive_linarith
  · rw [ite_eq_right h1, ite_eq_left h]

theorem clamp_of_between {lo hi c : α} (h1 : lo ≤ c) (h2 : c ≤ hi) : clamp lo hi c = c := by
  unfold clamp
  by_cases h : c ≤ lo
  · rw [ite_eq_left h]; constructive_linarith
  · by_cases h' : hi ≤ c
    · rw [ite_eq_right h, ite_eq_left h']; constructive_linarith
    · rw [ite_eq_right h, ite_eq_right h']

theorem clamp_inside {lo hi : α} (h0 : lo ≤ hi) (c : α) : lo ≤ clamp lo hi c ∧ clamp lo hi c ≤ hi := by
  rcases OrderedFieldFacts.le_total (a := c) (b := lo) with h | h
  · rw [clamp_of_le h]; exact ⟨OrderedFieldFacts.le_refl, h0⟩
  · rcases OrderedFieldFacts.le_total (a := c) (b := hi) with h' | h'
    · rw [clamp_of_between h h']; exact ⟨h, h'⟩
    · rw [clamp_of_ge h0 h']; exact ⟨h0, OrderedFieldFacts.le_refl⟩

/-- **The overlap of two steps, read from either side.** Hold the ends of [u, v] inside [lo, hi], or the ends of [lo, hi]
    inside [u, v]: any quantity changes by the same amount. And either nothing is left of the overlap, or some time lies in
    both steps. -/
theorem overlap_either_way (Y : α → α) {lo hi u v : α} (h : lo ≤ hi) (h' : u ≤ v) :
    Y (clamp u v hi) - Y (clamp u v lo) = Y (clamp lo hi v) - Y (clamp lo hi u) ∧ clamp lo hi u ≤ clamp lo hi v ∧
      (clamp lo hi u = clamp lo hi v ∨ ∃ x, (lo ≤ x ∧ x ≤ hi) ∧ (u ≤ x ∧ x ≤ v)) := by
  rcases OrderedFieldFacts.le_total (a := v) (b := lo) with c | c
  · rw [clamp_of_le c, clamp_of_le (OrderedFieldFacts.le_trans h' c), clamp_of_ge h' c, clamp_of_ge h' (OrderedFieldFacts.le_trans c h)]
    exact ⟨by constructive_ring, OrderedFieldFacts.le_refl, Or.inl rfl⟩
  rcases OrderedFieldFacts.le_total (a := hi) (b := u) with d | d
  · rw [clamp_of_le d, clamp_of_le (OrderedFieldFacts.le_trans h d), clamp_of_ge h d, clamp_of_ge h (OrderedFieldFacts.le_trans d h')]
    exact ⟨by constructive_ring, OrderedFieldFacts.le_refl, Or.inl rfl⟩
  rcases OrderedFieldFacts.le_total (a := v) (b := hi) with e | e <;> rcases OrderedFieldFacts.le_total (a := u) (b := lo) with f | f
  · rw [clamp_of_between c e, clamp_of_le f, clamp_of_ge h' e, clamp_of_between f c]
    exact ⟨rfl, c, Or.inr ⟨lo, ⟨OrderedFieldFacts.le_refl, h⟩, f, c⟩⟩
  · rw [clamp_of_between c e, clamp_of_between f d, clamp_of_ge h' e, clamp_of_le f]
    exact ⟨rfl, h', Or.inr ⟨u, ⟨f, d⟩, OrderedFieldFacts.le_refl, h'⟩⟩
  · rw [clamp_of_ge h e, clamp_of_le f, clamp_of_between d e, clamp_of_between f c]
    exact ⟨rfl, h, Or.inr ⟨lo, ⟨OrderedFieldFacts.le_refl, h⟩, f, c⟩⟩
  · rw [clamp_of_ge h e, clamp_of_between f d, clamp_of_between d e, clamp_of_le f]
    exact ⟨rfl, d, Or.inr ⟨u, ⟨f, d⟩, OrderedFieldFacts.le_refl, h'⟩⟩

/-- A cut stopped at time x inside its step s. -/
def stopAt (p : Nat → α) (s : Nat) (x : α) : Nat → α := fun t => if t ≤ s then p t else x

theorem IsCut.stopAt {p : Nat → α} {m s : Nat} {a u δ x : α} (h : IsCut p m a u δ) (hs : s < m) (h1 : p s ≤ x) (h2 : x ≤ p (s + 1)) :
    IsCut (stopAt p s x) (s + 1) a x δ where
  start := by unfold Layers.stopAt; rw [ite_eq_left (Nat.zero_le s)]; exact h.start
  stop := by unfold Layers.stopAt; rw [ite_eq_right (Nat.not_succ_le_self s)]
  rises t ht := by
    unfold Layers.stopAt
    rcases Nat.lt_or_ge t s with c | c
    · rw [ite_eq_left (Nat.le_of_lt c), ite_eq_left (show t + 1 ≤ s from c)]; exact h.rises t (Nat.lt_trans c hs)
    · have e : t = s := Nat.le_antisymm (Nat.le_of_lt_succ ht) c
      subst e; rw [ite_eq_left (Nat.le_refl _), ite_eq_right (Nat.not_succ_le_self _)]; exact h1
  narrow t ht := by
    unfold Layers.stopAt
    rcases Nat.lt_or_ge t s with c | c
    · rw [ite_eq_left (Nat.le_of_lt c), ite_eq_left (show t + 1 ≤ s from c)]; exact h.narrow t (Nat.lt_trans c hs)
    · have e : t = s := Nat.le_antisymm (Nat.le_of_lt_succ ht) c
      subst e; rw [ite_eq_left (Nat.le_refl _), ite_eq_right (Nat.not_succ_le_self _)]
      have := h.narrow t hs; constructive_linarith

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-- The corners of the stairs that a cut makes along the curve. -/
def corners (p : Nat → α) : Nat → ι → α := fun t i => C.place i (p t)

/-- How far the curve can go in all, in one direction. -/
def reach : α := C.speed * (b - a)

/-- A bound on the running sums: one factor of `reach` for each letter. -/
def size : List ι → α
  | [] => 1
  | _ :: w => size w * C.reach

/-- How much one more step of width 1 can add to a running sum. -/
def lastStep : List ι → α
  | [] => 0
  | _ :: w => C.size w * C.speed

/-- How far apart two cuts with steps of width 1 can leave a running sum. -/
def spread : List ι → α
  | [] => 0
  | _ :: w => (spread w + 2 * C.lastStep w) * C.reach

theorem reach_nonneg : 0 ≤ C.reach := OrderedFieldFacts.mul_nonneg C.speed_nonneg (by have := C.le; constructive_linarith)

theorem size_nonneg : ∀ w : List ι, 0 ≤ C.size w
  | [] => OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  | _ :: w => OrderedFieldFacts.mul_nonneg (size_nonneg w) (C.reach_nonneg)

theorem lastStep_nonneg : ∀ w : List ι, 0 ≤ C.lastStep w
  | [] => OrderedFieldFacts.le_refl
  | _ :: w => OrderedFieldFacts.mul_nonneg (C.size_nonneg w) C.speed_nonneg

theorem spread_nonneg : ∀ w : List ι, 0 ≤ C.spread w
  | [] => OrderedFieldFacts.le_refl
  | _ :: w => OrderedFieldFacts.mul_nonneg
    (by have := spread_nonneg w; have := C.lastStep_nonneg w; constructive_linarith) (C.reach_nonneg)

/-- A running sum is at most `size`. -/
theorem walkSum_within_size {p : Nat → α} {m : Nat} {u δ : α} (h : IsCut p m a u δ) (hu : u ≤ b) : ∀ (w : List ι) (s : Nat), s ≤ m →
    -(C.size w) ≤ walkSum (C.corners p) w s ∧ walkSum (C.corners p) w s ≤ C.size w
  | [], s, _ => by show -(1 : α) ≤ 1 ∧ (1 : α) ≤ 1; constructor <;> constructive_linarith
  | j :: w, s, hs => by
    have S := C.size_nonneg w
    have r := rsum_within_total_rise (c := fun t => walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t)))
      (V := fun t => C.size w * C.speed * p t) (m := s) fun t ht => by
        have hm : t < m := Nat.lt_of_lt_of_le ht hs
        have k := C.steady j (p t) (p (t + 1)) (h.inside t (Nat.le_of_lt hm)).1 (h.rises t hm)
          (OrderedFieldFacts.le_trans (h.inside (t + 1) hm).2 hu)
        have q := Limits.SeriesProduct.mul_within (walkSum_within_size h hu w t (Nat.le_of_lt hm))
          (v := C.place j (p (t + 1)) - C.place j (p t)) (V := C.speed * (p (t + 1) - p t)) ⟨by constructive_linarith, k.1⟩
        constructor <;> (try dsimp only at *) <;> constructive_linarith
    have e := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show p s - p 0 ≤ b - a by
      have := (h.inside s hs).2; rw [h.start]; constructive_linarith) (OrderedFieldFacts.mul_nonneg S C.speed_nonneg)
    show -(C.size w * (C.speed * (b - a))) ≤ rsum (fun t => walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t))) s ∧
      rsum (fun t => walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t))) s ≤ C.size w * (C.speed * (b - a))
    constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- Stopping a cut at a time inside its next step moves a running sum by at most `lastStep`·δ. -/
theorem walkSum_stopAt_close {p : Nat → α} {m s : Nat} {u δ x : α} (h : IsCut p m a u δ) (hu : u ≤ b) (hs : s < m)
    (h1 : p s ≤ x) (h2 : x ≤ p (s + 1)) : ∀ w : List ι,
    -(C.lastStep w * δ) ≤ walkSum (C.corners (stopAt p s x)) w (s + 1) - walkSum (C.corners p) w s ∧
      walkSum (C.corners (stopAt p s x)) w (s + 1) - walkSum (C.corners p) w s ≤ C.lastStep w * δ
  | [] => by show -(0 * δ) ≤ (1 : α) - 1 ∧ (1 : α) - 1 ≤ 0 * δ; constructor <;> constructive_linarith
  | j :: w => by
    have same : ∀ t, t ≤ s → C.corners (stopAt p s x) t = C.corners p t := fun t ht => by
      unfold corners stopAt; rw [ite_eq_left ht]
    have e : walkSum (C.corners (stopAt p s x)) (j :: w) (s + 1)
        = walkSum (C.corners p) (j :: w) s + walkSum (C.corners p) w s * (C.place j x - C.place j (p s)) := by
      show walkSum (C.corners (stopAt p s x)) (j :: w) s + walkSum (C.corners (stopAt p s x)) w s *
        (C.corners (stopAt p s x) (s + 1) j - C.corners (stopAt p s x) s j) = _
      rw [walkSum_congr _ s same, walkSum_congr _ s same, same s (Nat.le_refl s)]
      unfold corners stopAt; rw [ite_eq_right (Nat.not_succ_le_self s)]
    have hx := OrderedFieldFacts.le_trans h2 (OrderedFieldFacts.le_trans (h.inside (s + 1) hs).2 hu)
    have k := C.steady j (p s) x (h.inside s (Nat.le_of_lt hs)).1 h1 hx
    have q := Limits.SeriesProduct.mul_within (C.walkSum_within_size h hu w s (Nat.le_of_lt hs))
      (v := C.place j x - C.place j (p s)) (V := C.speed * (x - p s)) ⟨by constructive_linarith, k.1⟩
    have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show x - p s ≤ δ by have := h.narrow s hs; constructive_linarith)
      (OrderedFieldFacts.mul_nonneg (C.size_nonneg w) C.speed_nonneg)
    rw [e]; show -(C.size w * C.speed * δ) ≤ _ ∧ _ ≤ C.size w * C.speed * δ
    constructor <;> constructive_linarith

/-- **Two cuts of one curve agree up to their widest step, in every layer.**
    Plain words: cut the curve twice, any way you like, with no step wider than δ. The lengths, areas, volumes and so on
    that the two walks make differ by at most a fixed amount times δ. This is the one place where corners are handled.
    Formal: for cuts p and q of [a, u] with steps at most δ, and any word w, the running sums differ by at most
    `spread w`·δ. Proof by one induction on the word: lay the two cuts over each other; on each overlap the layer below
    differs by at most its own spread plus two last steps, and the overlaps add up to the whole length. -/
theorem walkSum_two_cuts_close {δ : α} (hδ : 0 ≤ δ) : ∀ (w : List ι) (u : α), u ≤ b → ∀ (p : Nat → α) (m : Nat) (q : Nat → α) (n : Nat),
    IsCut p m a u δ → IsCut q n a u δ →
    -(C.spread w * δ) ≤ walkSum (C.corners p) w m - walkSum (C.corners q) w n ∧
      walkSum (C.corners p) w m - walkSum (C.corners q) w n ≤ C.spread w * δ
  | [], u, _, p, m, q, n, _, _ => by show -(0 * δ) ≤ (1 : α) - 1 ∧ (1 : α) - 1 ≤ 0 * δ; constructor <;> constructive_linarith
  | j :: w, u, hu, p, m, q, n, hp, hq => by
    let D := (C.spread w + 2 * C.lastStep w) * δ
    have hD : 0 ≤ D := OrderedFieldFacts.mul_nonneg
      (by have := C.spread_nonneg w; have := C.lastStep_nonneg w; constructive_linarith) hδ
    have hDs : 0 ≤ D * C.speed := OrderedFieldFacts.mul_nonneg hD C.speed_nonneg
    let Y := C.place j
    let cell : Nat → Nat → α := fun s r => Y (clamp (p s) (p (s + 1)) (q (r + 1))) - Y (clamp (p s) (p (s + 1)) (q r))
    have ov := fun s r (hs : s < m) (hr : r < n) => overlap_either_way Y (hp.rises s hs) (hq.rises r hr)
    -- both sums, over the overlaps
    have ep : walkSum (C.corners p) (j :: w) m = rsum (fun s => rsum (fun r => walkSum (C.corners p) w s * cell s r) n) m :=
      rsum_congr m fun s hs => by
        rw [rsum_mul, rsum_telescope (fun r => Y (clamp (p s) (p (s + 1)) (q r))), hq.stop, hq.start,
          clamp_of_ge (hp.rises s hs) (hp.inside (s + 1) hs).2, clamp_of_le (hp.inside s (Nat.le_of_lt hs)).1]; rfl
    have eq : walkSum (C.corners q) (j :: w) n = rsum (fun s => rsum (fun r => walkSum (C.corners q) w r * cell s r) n) m := by
      rw [rsum_swap]
      exact rsum_congr n fun r hr => by
        rw [rsum_congr (g := fun s => walkSum (C.corners q) w r *
            (Y (clamp (q r) (q (r + 1)) (p (s + 1))) - Y (clamp (q r) (q (r + 1)) (p s)))) m
            (fun s hs => by rw [(ov s r hs hr).1]),
          rsum_mul, rsum_telescope (fun s => Y (clamp (q r) (q (r + 1)) (p s))), hp.stop, hp.start,
          clamp_of_ge (hq.rises r hr) (hq.inside (r + 1) hr).2, clamp_of_le (hq.inside r (Nat.le_of_lt hr)).1]; rfl
    have ed : walkSum (C.corners p) (j :: w) m - walkSum (C.corners q) (j :: w) n
        = rsum (fun s => rsum (fun r => walkSum (C.corners p) w s * cell s r - walkSum (C.corners q) w r * cell s r) n) m := by
      rw [ep, eq, ← rsum_sub]; exact rsum_congr m fun s _ => by rw [← rsum_sub]
    -- one overlap
    have one : ∀ s, s < m → ∀ r, r < n →
        -(D * C.speed * clamp (p s) (p (s + 1)) (q (r + 1)) - D * C.speed * clamp (p s) (p (s + 1)) (q r))
            ≤ walkSum (C.corners p) w s * cell s r - walkSum (C.corners q) w r * cell s r ∧
          walkSum (C.corners p) w s * cell s r - walkSum (C.corners q) w r * cell s r
            ≤ D * C.speed * clamp (p s) (p (s + 1)) (q (r + 1)) - D * C.speed * clamp (p s) (p (s + 1)) (q r) := by
      intro s hs r hr
      obtain ⟨_, up, h⟩ := ov s r hs hr
      rcases h with h | ⟨x, ⟨x1, x2⟩, x3, x4⟩
      · show _ ≤ _ * (Y _ - Y _) - _ * (Y _ - Y _) ∧ _ * (Y _ - Y _) - _ * (Y _ - Y _) ≤ _
        rw [h]; constructor <;> constructive_linarith
      · have ih := walkSum_two_cuts_close hδ w x (OrderedFieldFacts.le_trans x2 (OrderedFieldFacts.le_trans (hp.inside (s + 1) hs).2 hu))
          _ _ _ _ (hp.stopAt hs x1 x2) (hq.stopAt hr x3 x4)
        have tp := C.walkSum_stopAt_close hp hu hs x1 x2 w
        have tq := C.walkSum_stopAt_close hq hu hr x3 x4 w
        have near : -D ≤ walkSum (C.corners p) w s - walkSum (C.corners q) w r ∧ walkSum (C.corners p) w s - walkSum (C.corners q) w r ≤ D := by
          show -((C.spread w + 2 * C.lastStep w) * δ) ≤ _ ∧ _ ≤ (C.spread w + 2 * C.lastStep w) * δ
          constructor <;> constructive_linarith
        have i1 := clamp_inside (hp.rises s hs) (q r)
        have i2 := clamp_inside (hp.rises s hs) (q (r + 1))
        have k := C.steady j _ _ (OrderedFieldFacts.le_trans (hp.inside s (Nat.le_of_lt hs)).1 i1.1) up
          (OrderedFieldFacts.le_trans i2.2 (OrderedFieldFacts.le_trans (hp.inside (s + 1) hs).2 hu))
        have g := Limits.SeriesProduct.mul_within near (v := cell s r)
          (V := C.speed * (clamp (p s) (p (s + 1)) (q (r + 1)) - clamp (p s) (p (s + 1)) (q r)))
          ⟨by show _ ≤ C.place j _ - C.place j _; constructive_linarith, k.1⟩
        constructor <;> constructive_linarith
    have row : ∀ s, s < m → -(D * C.speed * p (s + 1) - D * C.speed * p s)
          ≤ rsum (fun r => walkSum (C.corners p) w s * cell s r - walkSum (C.corners q) w r * cell s r) n ∧
        rsum (fun r => walkSum (C.corners p) w s * cell s r - walkSum (C.corners q) w r * cell s r) n
          ≤ D * C.speed * p (s + 1) - D * C.speed * p s := fun s hs => by
      have t := rsum_within_total_rise (V := fun r => D * C.speed * clamp (p s) (p (s + 1)) (q r)) (one s hs)
      rw [hq.stop, hq.start, clamp_of_ge (hp.rises s hs) (hp.inside (s + 1) hs).2, clamp_of_le (hp.inside s (Nat.le_of_lt hs)).1] at t
      exact t
    have all := rsum_within_total_rise (V := fun s => D * C.speed * p s) row
    rw [hp.stop, hp.start] at all
    have wide := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show u - a ≤ b - a by constructive_linarith) hDs
    have hS : C.spread (j :: w) * δ = D * C.speed * (b - a) := by
      show (C.spread w + 2 * C.lastStep w) * (C.speed * (b - a)) * δ = (C.spread w + 2 * C.lastStep w) * δ * C.speed * (b - a)
      constructive_ring
    rw [ed, hS]
    constructor <;> constructive_linarith

end Curve

/-! ## 3. Numbers that a sequence of cuts closes in on -/

/-- **ClosesOn**: the number x is what the fractions S 0, S 1, … close in on. Formal: some bracket of x holds S n at every
    step n. Such numbers add, multiply and are unique, so an identity between finite layer aggregates passes to the limit as it
    stands. -/
def ClosesOn (x : BracketConstructiveReal α) (S : Nat → α) : Prop :=
  ∃ X : Bracket α, BracketConstructiveReal.mk X = x ∧ ∀ n, X.Holds n (S n)

namespace ClosesOn
variable {x y : BracketConstructiveReal α} {S T : Nat → α}

theorem const (q : α) : ClosesOn (BracketConstructiveReal.ofQ q) (fun _ => q) := ⟨ofRat q, rfl, fun n => ofRat_holds q n⟩

theorem add (hx : ClosesOn x S) (hy : ClosesOn y T) : ClosesOn (x + y) (fun n => S n + T n) := by
  obtain ⟨X, rfl, h⟩ := hx; obtain ⟨Y, rfl, h'⟩ := hy
  exact ⟨Bracket.add X Y, rfl, fun n => add_holds (h n) (h' n)⟩

theorem mul (hx : ClosesOn x S) (hy : ClosesOn y T) : ClosesOn (x * y) (fun n => S n * T n) := by
  obtain ⟨X, rfl, h⟩ := hx; obtain ⟨Y, rfl, h'⟩ := hy
  exact ⟨Bracket.mul X Y, rfl, fun n => mul_holds (h n) (h' n)⟩

/-- Two numbers whose sequences come together, at the rate of the shrinking box width, are the same number. -/
theorem eq_of_near {a b K : α} (hab : a ≤ b) (hK : 0 ≤ K) (hx : ClosesOn x S) (hy : ClosesOn y T)
    (h : ∀ n, -(K * boxWidth a b n) ≤ S n - T n ∧ S n - T n ≤ K * boxWidth a b n) : x = y := by
  obtain ⟨X, rfl, hX⟩ := hx; obtain ⟨Y, rfl, hY⟩ := hy
  refine BracketConstructiveReal.sound (yield_equal_by_close_points_at_every_step X Y fun n ε hε => ?_)
  obtain ⟨m0, hm0⟩ := halving_to_zero (fun j => K * boxWidth a b j)
    (fun j => by simp only [boxWidth]; constructive_linarith) ε hε
  have down := OrderedFieldFacts.mul_le_mul_of_nonneg_left (boxWidth_anti hab (Nat.le_add_left m0 n)) hK
  have := h (n + m0)
  refine ⟨S (n + m0), T (n + m0), ?_, ?_, ?_, ?_⟩
  · exact ⟨OrderedFieldFacts.le_trans (X.lo_mono (Nat.le_add_right n m0)) (hX _).1, OrderedFieldFacts.le_trans (hX _).2 (X.hi_anti (Nat.le_add_right n m0))⟩
  · exact ⟨OrderedFieldFacts.le_trans (Y.lo_mono (Nat.le_add_right n m0)) (hY _).1, OrderedFieldFacts.le_trans (hY _).2 (Y.hi_anti (Nat.le_add_right n m0))⟩
  all_goals constructive_linarith

theorem unique (hx : ClosesOn x S) (hy : ClosesOn y S) : x = y :=
  eq_of_near (a := (0 : α)) (b := 0) (K := 0) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl hx hy
    fun n => by constructor <;> constructive_linarith

/-- The product that keeps directions apart passes to the limit. -/
theorem cutSum {A B : List ι → BracketConstructiveReal α} : ∀ {SA SB : List ι → Nat → α} (w : List ι),
    (∀ u, ClosesOn (A u) (SA u)) → (∀ u, ClosesOn (B u) (SB u)) →
    ClosesOn (Layers.cutSum A B w) (fun n => Layers.cutSum (fun u => SA u n) (fun u => SB u n) w) := by
  intro SA SB w
  induction w generalizing A SA with
  | nil => intro hA hB; exact (hA []).mul (hB [])
  | cons i w ih => intro hA hB; exact ((hA []).mul (hB (i :: w))).add (ih (fun u => hA (i :: u)) hB)

/-- Composing passes to the limit: chain finite layer aggregates whose entries close in, and the composite's entries close in on
    the composite. -/
theorem compose {A B : LayerAggregates (BracketConstructiveReal α) ι} {SA SB : Nat → LayerAggregates α ι}
    (hA : ∀ w, ClosesOn (A.entry w) fun n => (SA n).entry w) (hB : ∀ w, ClosesOn (B.entry w) fun n => (SB n).entry w) (w : List ι) :
    ClosesOn ((LayerAggregates.compose 1 A B).entry w) fun n => (LayerAggregates.compose 1 (SA n) (SB n)).entry w :=
  ((hA w).add (hB w)).add ((ClosesOn.const 1).mul (ClosesOn.cutSum w hA hB))

theorem insertedSum (j : ι) : ∀ (w : List ι) {A : List ι → BracketConstructiveReal α} {SA : List ι → Nat → α},
    (∀ u, ClosesOn (A u) (SA u)) → ClosesOn (Layers.insertedSum A j w) (fun n => Layers.insertedSum (fun u => SA u n) j w)
  | [], _, _, h => h [j]
  | i :: w, _, _, h => (h (j :: i :: w)).add (insertedSum j w fun u => h (i :: u))

end ClosesOn

/-- The even grid is a cut. -/
theorem boxPoint_isCut {a b : α} (hab : a ≤ b) (n : Nat) : IsCut (boxPoint a b n) (boxCount n) a b (boxWidth a b n) where
  start := boxPoint_zero a b n
  stop := boxPoint_count a b n
  rises t _ := by have := boxWidth_nonneg hab n; rw [boxPoint_succ]; constructive_linarith
  narrow t _ := by rw [boxPoint_succ]; constructive_linarith

/-! ## 4. The layer aggregates of a curve -/

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-- The layer aggregates of the stairs that a cut makes along the curve. -/
def stairs (p : Nat → α) (m : Nat) : LayerAggregates α ι := layerAggregatesThroughCorners 1 (C.corners p) m

theorem stairs_entry (p : Nat → α) (m : Nat) (i : ι) (w : List ι) :
    (C.stairs p m).entry (i :: w) = walkSum (C.corners p) (i :: w).reverse m := by
  have e : (i :: w).reverse.reverse = i :: w := List.reverse_reverse _
  match h : (i :: w).reverse with
  | [] => rw [h] at e; exact absurd e (List.cons_ne_nil i w).symm
  | j :: u =>
    rw [h, List.reverse_cons] at e
    rw [← e]; exact entry_layerAggregatesThroughCorners (C.corners p) j u m

/-- One entry of the curve's layer aggregates, as a bracket: the entry of the even stairs, give or take twice what another cut could
    change. -/
def entryBracket (w : List ι) : Bracket α where
  lo n := walkSum (C.corners (boxPoint a b n)) w (boxCount n) - 2 * (C.spread w * boxWidth a b n)
  hi n := walkSum (C.corners (boxPoint a b n)) w (boxCount n) + 2 * (C.spread w * boxWidth a b n)
  lo_le_hi n := by have := OrderedFieldFacts.mul_nonneg (C.spread_nonneg w) (boxWidth_nonneg C.le n); constructive_linarith
  lo_up n := by
    have h := C.walkSum_two_cuts_close (boxWidth_nonneg C.le n) w b OrderedFieldFacts.le_refl _ _ _ _
      (boxPoint_isCut C.le n) ((boxPoint_isCut C.le (n + 1)).widen (boxWidth_anti C.le (Nat.le_succ n)))
    have e : C.spread w * boxWidth a b (n + 1) = C.spread w * boxWidth a b n / 2 := by simp only [boxWidth]; constructive_linarith
    rw [e]; constructive_linarith
  hi_down n := by
    have h := C.walkSum_two_cuts_close (boxWidth_nonneg C.le n) w b OrderedFieldFacts.le_refl _ _ _ _
      (boxPoint_isCut C.le n) ((boxPoint_isCut C.le (n + 1)).widen (boxWidth_anti C.le (Nat.le_succ n)))
    have e : C.spread w * boxWidth a b (n + 1) = C.spread w * boxWidth a b n / 2 := by simp only [boxWidth]; constructive_linarith
    rw [e]; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => 4 * (C.spread w * boxWidth a b j))
      (fun j => by simp only [boxWidth]; constructive_linarith) ε hε
    exact ⟨n, by constructive_linarith⟩

/-- **layerAggregates**: everything a curve makes, totalled layer by layer.
    Plain words: cut the curve into finer and finer steps and compose them. What their layer aggregates close in on is the curve's
    own: how far it went in each direction, the areas it swept, the volumes, and so on, all worked out once and read off
    as `length`, `face` and `box`.
    Formal: the layer aggregates of constructive reals whose entry at a word is the limit of the entries of the stairs;
    `layerAggregates_closes` says every sequence of cuts with shrinking steps gives it.
    Standard terms: the signature of a path (rough paths, topology); iterated integrals.
    Was: Curve.record (renamed Dec 24, 2026, with LayerAggregates). -/
def layerAggregates : LayerAggregates (BracketConstructiveReal α) ι where
  entry | [] => 0 | i :: w => BracketConstructiveReal.mk (C.entryBracket (i :: w).reverse)
  empty := rfl

/-- **Any cuts will do**: along any cuts whose steps at stage n are at most the even box width, the entries of the stairs
    close in on the entries of the layer aggregates. -/
theorem layerAggregates_closes {p : Nat → Nat → α} {m : Nat → Nat} (h : ∀ n, IsCut (p n) (m n) a b (boxWidth a b n)) :
    ∀ w : List ι, ClosesOn (C.layerAggregates.entry w) (fun n => (C.stairs (p n) (m n)).entry w)
  | [] => by
    show ClosesOn (BracketConstructiveReal.ofQ (0 : α)) _
    simp only [LayerAggregates.empty]; exact ClosesOn.const 0
  | i :: w => ⟨C.entryBracket (i :: w).reverse, rfl, fun n => by
    dsimp only; rw [stairs_entry]
    have c := C.walkSum_two_cuts_close (boxWidth_nonneg C.le n) (i :: w).reverse b OrderedFieldFacts.le_refl _ _ _ _
      (h n) (boxPoint_isCut C.le n)
    have := OrderedFieldFacts.mul_nonneg (C.spread_nonneg (i :: w).reverse) (boxWidth_nonneg C.le n)
    show walkSum (C.corners (boxPoint a b n)) (i :: w).reverse (boxCount n) - 2 * (C.spread (i :: w).reverse * boxWidth a b n) ≤ _ ∧
      _ ≤ walkSum (C.corners (boxPoint a b n)) (i :: w).reverse (boxCount n) + 2 * (C.spread (i :: w).reverse * boxWidth a b n)
    constructor <;> constructive_linarith⟩

theorem layerAggregates_closes_even (w : List ι) :
    ClosesOn (C.layerAggregates.entry w) (fun n => (C.stairs (boxPoint a b n) (boxCount n)).entry w) :=
  C.layerAggregates_closes (boxPoint_isCut C.le) w

/-! ## 5. Composing curves composes their layer aggregates -/

/-- A stretch of the curve, from a' to b'. -/
def part {a' b' : α} (h : a ≤ a') (h' : a' ≤ b') (h'' : b' ≤ b) : Curve ι a' b' where
  le := h'
  place := C.place
  speed := C.speed
  speed_nonneg := C.speed_nonneg
  steady i x y hx hxy hy := C.steady i x y (OrderedFieldFacts.le_trans h hx) hxy (OrderedFieldFacts.le_trans hy h'')

end Curve

/-- One cut after another. -/
def joinCuts (p : Nat → α) (m : Nat) (q : Nat → α) : Nat → α := fun t => if t ≤ m then p t else q (t - m)

theorem joinCuts_left {p q : Nat → α} {m t : Nat} (h : t ≤ m) : joinCuts p m q t = p t := by unfold joinCuts; rw [ite_eq_left h]

theorem joinCuts_right {p q : Nat → α} {m : Nat} (h : p m = q 0) (t : Nat) : joinCuts p m q (m + t) = q t := by
  unfold joinCuts
  match t with
  | 0 => rw [Nat.add_zero, ite_eq_left (Nat.le_refl m)]; exact h
  | t + 1 => rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos t))), Nat.add_sub_cancel_left]

theorem IsCut.join {p q : Nat → α} {m n : Nat} {a b c δ : α} (hp : IsCut p m a b δ) (hq : IsCut q n b c δ) :
    IsCut (joinCuts p m q) (m + n) a c δ := by
  have e : p m = q 0 := by rw [hp.stop, hq.start]
  have step : ∀ t, t < m + n → joinCuts p m q t ≤ joinCuts p m q (t + 1) ∧ joinCuts p m q (t + 1) - joinCuts p m q t ≤ δ := by
    intro t ht
    rcases Nat.lt_or_ge t m with h | h
    · rw [joinCuts_left (Nat.le_of_lt h), joinCuts_left (show t + 1 ≤ m from h)]; exact ⟨hp.rises t h, hp.narrow t h⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      have hs : s < n := Nat.lt_of_add_lt_add_left ht
      rw [Nat.add_assoc, joinCuts_right e, joinCuts_right e]; exact ⟨hq.rises s hs, hq.narrow s hs⟩
  exact ⟨by rw [joinCuts_left (Nat.zero_le m), hp.start], by rw [joinCuts_right e, hq.stop], fun t ht => (step t ht).1, fun t ht => (step t ht).2⟩

namespace Curve

/-- **yield layer aggregates equal composition of layer aggregates split at point** (candidate move, query level).

    Plain words: walk a curve from a to c and stop at b on the way. The layer aggregates of the whole are those up to b composed
    with those from b on: lengths add, areas add plus one rectangle, volumes add plus two slabs. Nothing has to be
    estimated.

    Formal: for a curve on [a, c] and a ≤ b ≤ c, those of [a, c] = those of [a, b] ∘₁ those of [b, c], in every layer. A flow
    step: join a cut of each part (`IsCut.join`), compose the finite layer aggregates (`layerAggregatesOfSteps_append`), and pass to the
    limit (`ClosesOn`).

    Recipes: length, face and box of the whole by `length_compose`, `face_compose` and `box_compose`; the area under a
    curve split at a point is the face read here.

    Standard terms: the multiplicative property of the signature of a path (topology, rough paths); additivity of an
    integral over adjacent intervals (analysis); a fold over a concatenation (computer science).
    Was: yield record equal composition of records split at point (renamed Dec 24, 2026, with LayerAggregates). -/
theorem yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point {a b c : α} (C : Curve ι a c) (hab : a ≤ b) (hbc : b ≤ c) :
    C.layerAggregates = compose 1 (C.part OrderedFieldFacts.le_refl hab hbc).layerAggregates (C.part hab hbc OrderedFieldFacts.le_refl).layerAggregates := by
  let A := C.part OrderedFieldFacts.le_refl hab hbc
  let B := C.part hab hbc OrderedFieldFacts.le_refl
  apply LayerAggregates.ext; funext w
  have narrower : ∀ {a' b' : α} (_ : a ≤ a') (_ : a' ≤ b') (_ : b' ≤ c) (n : Nat), boxWidth a' b' n ≤ boxWidth a c n := by
    intro a' b' h1 h2 h3 n
    induction n with
    | zero => simp only [boxWidth]; constructive_linarith
    | succ n ih => simp only [boxWidth]; constructive_linarith
  have pA := fun n => (boxPoint_isCut hab n).widen (narrower OrderedFieldFacts.le_refl hab hbc n)
  have pB := fun n => (boxPoint_isCut hbc n).widen (narrower hab hbc OrderedFieldFacts.le_refl n)
  have whole := C.layerAggregates_closes (fun n => (pA n).join (pB n)) w
  have parts := ClosesOn.compose A.layerAggregates_closes_even B.layerAggregates_closes_even w
  have e : ∀ n, (C.stairs (joinCuts (boxPoint a b n) (boxCount n) (boxPoint b c n)) (boxCount n + boxCount n)).entry w
      = (compose 1 (A.stairs (boxPoint a b n) (boxCount n)) (B.stairs (boxPoint b c n) (boxCount n))).entry w := fun n => by
    have j : boxPoint a b n (boxCount n) = boxPoint b c n 0 := by rw [boxPoint_count, boxPoint_zero]
    unfold stairs layerAggregatesThroughCorners
    rw [List.range_add, List.map_append, layerAggregatesOfSteps_append, List.map_map]
    have l : (List.range (boxCount n)).map (fun t i => C.corners (joinCuts (boxPoint a b n) (boxCount n) (boxPoint b c n)) (t + 1) i
        - C.corners (joinCuts (boxPoint a b n) (boxCount n) (boxPoint b c n)) t i)
        = (List.range (boxCount n)).map (fun t i => A.corners (boxPoint a b n) (t + 1) i - A.corners (boxPoint a b n) t i) :=
      List.map_congr_left fun t ht => by
        have h := List.mem_range.mp ht
        unfold corners; rw [joinCuts_left (Nat.le_of_lt h), joinCuts_left (show t + 1 ≤ _ from h)]; rfl
    have r : (List.range (boxCount n)).map ((fun t i => C.corners (joinCuts (boxPoint a b n) (boxCount n) (boxPoint b c n)) (t + 1) i
        - C.corners (joinCuts (boxPoint a b n) (boxCount n) (boxPoint b c n)) t i) ∘ fun x => boxCount n + x)
        = (List.range (boxCount n)).map (fun t i => B.corners (boxPoint b c n) (t + 1) i - B.corners (boxPoint b c n) t i) :=
      List.map_congr_left fun t _ => by
        show (fun i => C.corners _ (boxCount n + t + 1) i - C.corners _ (boxCount n + t) i) = _
        unfold corners; rw [Nat.add_assoc, joinCuts_right j, joinCuts_right j]; rfl
    rw [l, r]
  have whole' : ClosesOn (C.layerAggregates.entry w) (fun n => (compose 1 (A.stairs (boxPoint a b n) (boxCount n)) (B.stairs (boxPoint b c n) (boxCount n))).entry w) := by
    have f := funext e; rw [f] at whole; exact whole
  exact whole'.unique parts

/-! ## 6. What reads off the layer aggregates -/

section Reading
variable {a b : α} (C : Curve ι a b)

/-- **length is a field**: how far the curve went, exactly, with no limit needed. -/
theorem length_layerAggregates (i : ι) : C.layerAggregates.length i = BracketConstructiveReal.ofQ (C.place i b - C.place i a) := by
  refine (C.layerAggregates_closes_even [i]).unique ?_
  have e : (fun n => (C.stairs (boxPoint a b n) (boxCount n)).entry [i]) = fun _ => C.place i b - C.place i a := funext fun n => by
    show (C.stairs (boxPoint a b n) (boxCount n)).length i = _
    unfold stairs; rw [length_layerAggregatesThroughCorners]; unfold corners; rw [boxPoint_count, boxPoint_zero]
  rw [e]; exact ClosesOn.const _

/-- **All the corners along a curve, in any two directions, fit in one column**: the corner bound (page 9.2.5.9.1.1) with
    speed times time as the total rise. -/
theorem corners_within {p : Nat → α} {m : Nat} {u δ : α} (h : IsCut p m a u δ) (hu : u ≤ b) (hδ : 0 ≤ δ) (i j : ι) (s : Nat) (hs : s ≤ m) :
    -(C.speed * C.reach * δ) ≤ rsum (fun t => (C.corners p (t + 1) i - C.corners p t i) * (C.corners p (t + 1) j - C.corners p t j)) s ∧
      rsum (fun t => (C.corners p (t + 1) i - C.corners p t i) * (C.corners p (t + 1) j - C.corners p t j)) s ≤ C.speed * C.reach * δ := by
  have r := yield_corner_sum_within_widest_step_times_total_rise
    (c := fun t => (C.corners p (t + 1) i - C.corners p t i) * (C.corners p (t + 1) j - C.corners p t j))
    (x := fun t => C.speed * p t) (V := fun t => C.speed * p t) (w := C.speed * δ) (m := s)
    (fun t ht => by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (h.narrow t (Nat.lt_of_lt_of_le ht hs)) C.speed_nonneg
      constructive_linarith)
    (fun t ht => OrderedFieldFacts.mul_le_mul_of_nonneg_left (h.rises t (Nat.lt_of_lt_of_le ht hs)) C.speed_nonneg)
    (fun t ht => by
      have hm := Nat.lt_of_lt_of_le ht hs
      have k := fun i => C.steady i (p t) (p (t + 1)) (h.inside t (Nat.le_of_lt hm)).1 (h.rises t hm)
        (OrderedFieldFacts.le_trans (h.inside (t + 1) hm).2 hu)
      have q := Limits.SeriesProduct.mul_within (u := C.place i (p (t + 1)) - C.place i (p t)) (v := C.place j (p (t + 1)) - C.place j (p t))
        (U := C.speed * (p (t + 1) - p t)) (V := C.speed * (p (t + 1) - p t))
        ⟨by have := (k i).2; constructive_linarith, (k i).1⟩ ⟨by have := (k j).2; constructive_linarith, (k j).1⟩
      unfold corners; constructor <;> (try dsimp only) <;> constructive_linarith)
  have wide := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show p s - p 0 ≤ b - a by
    have := (h.inside s hs).2; rw [h.start]; constructive_linarith)
    (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg C.speed_nonneg hδ) C.speed_nonneg)
  show -(C.speed * (C.speed * (b - a)) * δ) ≤ _ ∧ _ ≤ C.speed * (C.speed * (b - a)) * δ
  constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- The two running areas of the stairs, with the corners, fill the rectangle reached so far. -/
theorem stairs_fill (p : Nat → α) (i j : ι) (m : Nat) :
    (C.stairs p m).face i j + (C.stairs p m).face j i
      + rsum (fun t => (C.corners p (t + 1) i - C.corners p t i) * (C.corners p (t + 1) j - C.corners p t j)) m
      = (C.place i (p m) - C.place i (p 0)) * (C.place j (p m) - C.place j (p 0)) := by
  have f := areas_beside_layerAggregatesThroughCorners_fill_rectangle (C.corners p) i j m
  unfold stairs; rw [face_layerAggregatesThroughCorners, face_layerAggregatesThroughCorners]
  show _ = (C.corners p m i - C.corners p 0 i) * (C.corners p m j - C.corners p 0 j)
  rw [← f]; constructive_ring

/-- How much corner a cut with steps of width 1 can add when a letter is put into a word. -/
def cornerSize : List ι → α
  | [] => 0
  | _ :: w => (cornerSize w + C.size w * C.speed) * C.reach

theorem cornerSize_nonneg : ∀ w : List ι, 0 ≤ C.cornerSize w
  | [] => OrderedFieldFacts.le_refl
  | _ :: w => OrderedFieldFacts.mul_nonneg (by
      have := cornerSize_nonneg w; have := OrderedFieldFacts.mul_nonneg (C.size_nonneg w) C.speed_nonneg; constructive_linarith) C.reach_nonneg

/-- **All the corners that putting a letter in makes, in one bound.** The column again: each letter's corners are at most the widest step times the total rise. -/
theorem insertCorners_within {p : Nat → α} {m : Nat} {u δ : α} (h : IsCut p m a u δ) (hu : u ≤ b) (hδ : 0 ≤ δ) (j : ι) :
    ∀ (w : List ι) (s : Nat), s ≤ m →
      -(C.cornerSize w * δ) ≤ insertCorners (C.corners p) j w s ∧ insertCorners (C.corners p) j w s ≤ C.cornerSize w * δ
  | [], s, _ => by show -(0 * δ) ≤ (0 : α) ∧ (0 : α) ≤ 0 * δ; constructor <;> constructive_linarith
  | i :: w, s, hs => by
    let K := (C.cornerSize w + C.size w * C.speed) * δ
    have hK : 0 ≤ K := OrderedFieldFacts.mul_nonneg (by
      have := C.cornerSize_nonneg w; have := OrderedFieldFacts.mul_nonneg (C.size_nonneg w) C.speed_nonneg; constructive_linarith) hδ
    have r := rsum_within_total_rise
      (c := fun t => (insertCorners (C.corners p) j w t + walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t)))
        * (C.place i (p (t + 1)) - C.place i (p t)))
      (V := fun t => K * C.speed * p t) (m := s) fun t ht => by
        have hm : t < m := Nat.lt_of_lt_of_le ht hs
        have k := fun i => C.steady i (p t) (p (t + 1)) (h.inside t (Nat.le_of_lt hm)).1 (h.rises t hm)
          (OrderedFieldFacts.le_trans (h.inside (t + 1) hm).2 hu)
        have ih := insertCorners_within h hu hδ j w t (Nat.le_of_lt hm)
        have q := Limits.SeriesProduct.mul_within (C.walkSum_within_size h hu w t (Nat.le_of_lt hm))
          (v := C.place j (p (t + 1)) - C.place j (p t)) (V := C.speed * (p (t + 1) - p t))
          ⟨by have := (k j).2; constructive_linarith, (k j).1⟩
        have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left (h.narrow t hm)
          (OrderedFieldFacts.mul_nonneg (C.size_nonneg w) C.speed_nonneg)
        have g := Limits.SeriesProduct.mul_within
          (u := insertCorners (C.corners p) j w t + walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t))) (U := K)
          (v := C.place i (p (t + 1)) - C.place i (p t)) (V := C.speed * (p (t + 1) - p t))
          (by show -((C.cornerSize w + C.size w * C.speed) * δ) ≤ _ ∧ _ ≤ (C.cornerSize w + C.size w * C.speed) * δ
              constructor <;> constructive_linarith)
          ⟨by have := (k i).2; constructive_linarith, (k i).1⟩
        constructor <;> (try dsimp only at *) <;> constructive_linarith
    have e := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show p s - p 0 ≤ b - a by
      have := (h.inside s hs).2; rw [h.start]; constructive_linarith) (OrderedFieldFacts.mul_nonneg hK C.speed_nonneg)
    have z : C.cornerSize (i :: w) * δ = K * C.speed * (b - a) := by
      show (C.cornerSize w + C.size w * C.speed) * (C.speed * (b - a)) * δ = (C.cornerSize w + C.size w * C.speed) * δ * C.speed * (b - a)
      constructive_ring
    rw [z]
    show _ ≤ rsum (fun t => (insertCorners (C.corners p) j w t + walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t)))
        * (C.place i (p (t + 1)) - C.place i (p t))) s ∧ rsum (fun t => (insertCorners (C.corners p) j w t
        + walkSum (C.corners p) w t * (C.place j (p (t + 1)) - C.place j (p t))) * (C.place i (p (t + 1)) - C.place i (p t))) s ≤ _
    constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- **A length times an entry puts the letter into the word at every place.**
    Plain words: multiply how far a curve goes in direction j by any area or volume it holds. The product is the sum of the
    next layer's entries with j put in first, or between, or last. For stairs there were corners left over, where j and
    another direction move in one step; for a curve they are gone.
    Formal: length j · entry w = Σ entry (w with j inserted), over all places, for w not empty, on constructive reals.
    Settings: one letter, two faces fill a rectangle (`opposite_faces_of_curve_fill_rectangle`); all letters alike, powers
    (`natCast_mul_entry_of_one_direction`, page 9.2.5.9.1.3).
    Standard terms: the shuffle relation with a single letter (Chen, Ree); integration by parts. -/
theorem length_mul_entry_eq_insertedSum (j i : ι) (w : List ι) :
    C.layerAggregates.length j * C.layerAggregates.entry (i :: w) = insertedSum C.layerAggregates.entry j (i :: w) := by
  let v := (i :: w).reverse
  refine ClosesOn.eq_of_near C.le (C.cornerSize_nonneg v)
    (by rw [length_layerAggregates]; exact (ClosesOn.const _).mul (C.layerAggregates_closes_even (i :: w)))
    (ClosesOn.insertedSum j (i :: w) C.layerAggregates_closes_even) fun n => ?_
  have c := C.insertCorners_within (boxPoint_isCut C.le n) OrderedFieldFacts.le_refl (boxWidth_nonneg C.le n) j v (boxCount n) (Nat.le_refl _)
  have f := walkSum_mul_length (C.corners (boxPoint a b n)) j v (boxCount n)
  have st : ∀ u : List ι, u ≠ [] → (C.stairs (boxPoint a b n) (boxCount n)).entry u = walkSum (C.corners (boxPoint a b n)) u.reverse (boxCount n) := by
    intro u hu
    match u with
    | [] => exact absurd rfl hu
    | i :: u => exact C.stairs_entry _ _ i u
  have ins : ∀ (w : List ι) (f g : List ι → α), (∀ u, u ≠ [] → f u = g u) → insertedSum f j w = insertedSum g j w := by
    intro w
    induction w with
    | nil => intro f g h; exact h [j] (List.cons_ne_nil _ _)
    | cons i w ih =>
      intro f g h
      show f _ + _ = g _ + _
      rw [h _ (List.cons_ne_nil _ _), ih _ _ fun u _ => h (i :: u) (List.cons_ne_nil _ _)]
  rw [ins (i :: w) _ _ st, st _ (List.cons_ne_nil _ _), insertedSum_reverse j (i :: w) (fun u => walkSum (C.corners (boxPoint a b n)) u (boxCount n))]
  unfold corners at f c ⊢
  rw [boxPoint_count, boxPoint_zero] at f
  constructor <;> constructive_linarith

/-- **The two faces of a curve fill its rectangle, with nothing left over** (fill, read on a curve).

    Plain words: a curve cuts its rectangle into the part on one side and the part on the other, and nothing else. For
    stairs there were corners left over; for a curve they are gone. So either area gives the other: area by parts.

    Formal: for a curve and directions i, j, face i j + face j i = length i · length j on constructive reals: the letter i
    put into the one-letter word j (`length_mul_entry_eq_insertedSum`).

    Recipes: i = j says an area under a curve against itself is half the square of its length; two curves u and v as
    directions give integration by parts.

    Standard terms: the shuffle relation in degree two (a stepped walk keeps the quasi-shuffle relation, with its extra
    corner term); integration by parts (analysis). -/
theorem opposite_faces_of_curve_fill_rectangle (i j : ι) :
    C.layerAggregates.face i j + C.layerAggregates.face j i = C.layerAggregates.length i * C.layerAggregates.length j :=
  (C.length_mul_entry_eq_insertedSum i j []).symm

/-- The left sums close in on the area under a fraction curve. -/
theorem _root_.Moves.Layers.ClosesOn.areaUnder {f : α → α} {L : α} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L) :
    ClosesOn (BracketConstructiveReal.mk (areaUnder f a b L hab hL hf)) (fun n => leftSum f a b n) :=
  ⟨_, rfl, fun n => leftSum_holds hab hL hf (Nat.le_refl n)⟩

variable {x : ι} (hx : ∀ t, C.place x t = t)
include hx

/-- **area is a field**: when direction x is time itself, the area under the curve's height i is the start height times
    the width, plus the face from i to x. -/
theorem area_under_equal_face (i : ι) {L : α} (hL : 0 ≤ L) (hf : SlopeBound (C.place i) a b L) :
    BracketConstructiveReal.mk (areaUnder (C.place i) a b L C.le hL hf)
      = BracketConstructiveReal.ofQ (C.place i a * (b - a)) + C.layerAggregates.face i x := by
  refine (ClosesOn.areaUnder C.le hL hf).unique ?_
  have e : (fun n => leftSum (C.place i) a b n) = fun n => C.place i a * (b - a) + (C.stairs (boxPoint a b n) (boxCount n)).entry [i, x] := funext fun n => by
    show _ = _ + (C.stairs (boxPoint a b n) (boxCount n)).face i x
    unfold stairs; rw [face_layerAggregatesThroughCorners]
    have w : rsum (fun k => boxPoint a b n (k + 1) - boxPoint a b n k) (boxCount n) = b - a := by
      rw [rsum_telescope, boxPoint_count, boxPoint_zero]
    rw [← w, ← rsum_mul, show ∀ s : α, 1 * s = s from fun s => by constructive_ring, ← rsum_add]
    unfold leftSum
    exact rsum_congr _ fun k _ => by
      unfold corners; rw [hx, hx, boxPoint_succ, boxPoint_zero]; constructive_ring
  rw [e]; exact (ClosesOn.const _).add (C.layerAggregates_closes_even [i, x])

/-- **The area under a product of two heights is two boxes** (fill at every moment, times the width).

    Plain words: multiply two heights, each measured from its start, and take the area under the product. That number is
    already in the third layer: it is two boxes, one for each order in which the two heights can be picked up.

    Formal: with direction x as time, the area under (place i − start)·(place j − start) is box i j x + box j i x.

    Recipes: j = x gives the first moment, height times distance across, which is what a centre of balance needs; i = j
    gives the area under the square, 2·box i i x, which is what a turned solid or a mean square needs.

    Standard terms: the shuffle relation in degree three; first and second moments (mechanics, statistics). -/
theorem area_of_product_of_heights_eq_two_boxes (i j : ι) {L : α} (hL : 0 ≤ L)
    (hf : SlopeBound (fun t => (C.place i t - C.place i a) * (C.place j t - C.place j a)) a b L) :
    BracketConstructiveReal.mk (areaUnder (fun t => (C.place i t - C.place i a) * (C.place j t - C.place j a)) a b L C.le hL hf)
      = C.layerAggregates.box i j x + C.layerAggregates.box j i x := by
  have K : 0 ≤ C.speed * C.reach := OrderedFieldFacts.mul_nonneg C.speed_nonneg C.reach_nonneg
  have hba : 0 ≤ b - a := by have := C.le; constructive_linarith
  refine ClosesOn.eq_of_near C.le (OrderedFieldFacts.mul_nonneg K hba) (ClosesOn.areaUnder C.le hL hf)
    ((C.layerAggregates_closes_even [i, j, x]).add (C.layerAggregates_closes_even [j, i, x])) fun n => ?_
  let p := boxPoint a b n
  have hw := boxWidth_nonneg C.le n
  have bx : ∀ i j, (C.stairs p (boxCount n)).entry [i, j, x] = rsum (fun s => (C.stairs p s).face i j * boxWidth a b n) (boxCount n) := fun i j => by
    rw [stairs_entry]
    exact rsum_congr _ fun s _ => by
      have e := C.stairs_entry p s i [j]
      show walkSum (C.corners p) [j, i] s * (C.place x (p (s + 1)) - C.place x (p s)) = _
      rw [hx, hx, show p (s + 1) - p s = boxWidth a b n by show boxPoint a b n (s + 1) - boxPoint a b n s = _; rw [boxPoint_succ]; constructive_ring]
      exact congrArg (· * _) e.symm

  rw [show (C.stairs (boxPoint a b n) (boxCount n)).entry [i, j, x] = _ from bx i j, show (C.stairs (boxPoint a b n) (boxCount n)).entry [j, i, x] = _ from bx j i]
  unfold leftSum
  rw [← rsum_add, ← rsum_sub]
  have r := rsum_within_total_rise (c := fun s => boxWidth a b n * ((C.place i (boxPoint a b n s) - C.place i a) * (C.place j (boxPoint a b n s) - C.place j a))
      - ((C.stairs p s).face i j * boxWidth a b n + (C.stairs p s).face j i * boxWidth a b n))
    (V := fun s => C.speed * C.reach * boxWidth a b n * p s) (m := boxCount n) fun s hs => by
      have f := C.stairs_fill p i j s
      have c := C.corners_within (boxPoint_isCut C.le n) OrderedFieldFacts.le_refl hw i j s (Nat.le_of_lt hs)
      rw [show p 0 = a from boxPoint_zero a b n] at f
      have st : p (s + 1) = p s + boxWidth a b n := boxPoint_succ a b n s
      rw [st, ← f]
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left c.2 hw
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left c.1 hw
      constructor <;> constructive_linarith
  rw [show p (boxCount n) = b from boxPoint_count a b n, show p 0 = a from boxPoint_zero a b n] at r
  constructor <;> constructive_linarith

end Reading

/-! ## 7. Any window, read off the running layer aggregates -/

/-- **The layer aggregates of a window are the undo of those up to its start, composed with those up to its end.** Plain
    words: keep the running layer aggregates and every stretch of the curve is already worked out. The length up over the length
    across is its average slope, the face over the length across its average height. -/
theorem layerAggregates_of_window_equal_undo_composed_with_layerAggregates {a b s t : α} (C : Curve ι a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) :
    (C.part h1 h2 h3).layerAggregates
      = compose 1 ((C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).layerAggregates.undo 1)
          (C.part OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans h1 h2) h3).layerAggregates := by
  have e := yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point (C.part OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans h1 h2) h3) h1 h2
  rw [e, ← compose_assoc]
  show _ = compose 1 (compose 1 (LayerAggregates.undo 1 (C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).layerAggregates)
    (C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).layerAggregates) (C.part h1 h2 h3).layerAggregates
  rw [undo_compose, rest_compose]

/-- Every entry of the layer aggregates is at most one factor of speed times time for each letter, so a short window's face is
    smaller than its width squared, and its box smaller than its width cubed. -/
theorem layerAggregates_entry_within {a b : α} (C : Curve ι a b) (i : ι) (w : List ι) :
    ∃ X : Bracket α, BracketConstructiveReal.mk X = C.layerAggregates.entry (i :: w) ∧
      ofRat (-(C.size (i :: w).reverse)) ≤ X ∧ X ≤ ofRat (C.size (i :: w).reverse) := by
  have h : ∀ n, _ := fun n => C.walkSum_within_size (boxPoint_isCut C.le n) OrderedFieldFacts.le_refl (i :: w).reverse (boxCount n) (Nat.le_refl _)
  obtain ⟨X, e, hX⟩ := C.layerAggregates_closes_even (i :: w)
  refine ⟨X, e, fun n => ?_, fun n => ?_⟩ <;> have hn := hX n <;> dsimp only at hn <;> rw [stairs_entry] at hn
  · exact OrderedFieldFacts.le_trans (h n).1 hn.2
  · exact OrderedFieldFacts.le_trans hn.1 (h n).2

/-- **How fast an area grows** (the first half of the fundamental theorem of calculus, read off the layer aggregates): over a window
    from s to t, the face from i to j grows by the height reached at s times the window's length in j, plus the window's own
    face, which is at most (speed·(t − s))². So growth over width closes on the height. -/
theorem growth_of_face_over_window {a b s t : α} (C : Curve ι a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (i j : ι) :
    ∃ E : Bracket α, (C.part OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans h1 h2) h3).layerAggregates.face i j
        = (C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).layerAggregates.face i j
          + BracketConstructiveReal.ofQ ((C.place i s - C.place i a) * (C.place j t - C.place j s)) + BracketConstructiveReal.mk E ∧
      ofRat (-((C.speed * (t - s)) * (C.speed * (t - s)))) ≤ E ∧ E ≤ ofRat ((C.speed * (t - s)) * (C.speed * (t - s))) := by
  obtain ⟨E, e, l, u⟩ := (C.part h1 h2 h3).layerAggregates_entry_within i [j]
  have z : (C.part h1 h2 h3).size [i, j].reverse = (C.speed * (t - s)) * (C.speed * (t - s)) := by
    show 1 * (C.speed * (t - s)) * (C.speed * (t - s)) = _; constructive_ring
  rw [z] at l u
  refine ⟨E, ?_, l, u⟩
  rw [yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point (C.part OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans h1 h2) h3) h1 h2,
    face_compose, e, length_layerAggregates, length_layerAggregates, BracketConstructiveReal.ofQ_mul]
  show (C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).layerAggregates.face i j + (C.part h1 h2 h3).layerAggregates.face i j
    + 1 * (BracketConstructiveReal.ofQ (C.place i s - C.place i a) * BracketConstructiveReal.ofQ (C.place j t - C.place j s))
    = _ + _ + (C.part h1 h2 h3).layerAggregates.face i j
  constructive_ring

/-- **The graph of a height f over [a, b]**, as a curve in two directions: `true` is up, at height f t, and `false` is
    across, at t itself. -/
def graph (f : α → α) {a b L : α} (hab : a ≤ b) (hL : 0 ≤ L) (hf : SlopeBound f a b L) : Curve Bool a b where
  le := hab
  place | true => f | false => fun t => t
  speed := L + 1
  speed_nonneg := by constructive_linarith
  steady
    | true => fun x y h1 h2 h3 => by
      have h := hf x y h1 h2 h3
      have : 0 ≤ y - x := by constructive_linarith
      constructor <;> constructive_linarith
    | false => fun x y _ h2 _ => by
      have := OrderedFieldFacts.mul_nonneg hL (show 0 ≤ y - x by constructive_linarith)
      constructor <;> constructive_linarith

end Curve

end Curves

end Moves.Layers
