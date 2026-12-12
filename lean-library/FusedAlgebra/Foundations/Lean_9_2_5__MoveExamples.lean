/-
  FusedAlgebra.Foundations.Lean_9_2_5__MoveExamples: every move, with one example in the expected syntax (tree 9.2.5)
  ===================================================================================================================

  Brennan, Dec 10, 2026 (call): "we give examples on how to use them, so that people understand the common syntax
  that is expected, so that the ... tree works properly", and a use count for each move, "how many times we've
  depended on a particular step in a proof", that drives what `try_moves` recommends.

  This file is the register of moves. Each entry is a comment line

      -- move: <name in words> | <camera, query, both or rule> | <move, shortcut, tactic or candidate> | <Lean names>

  followed by one example that Lean checks. `tools/move_counts.py` reads the register, counts how often each move's
  Lean names are used across the proof language's files, writes the counts and examples into page 9.2.5, and writes
  `Lean_9_2_5__MoveCounts.lean`, the order `try_moves` follows. A name marked `def:` is counted but not tried.
  Every move is tried, including candidates with no uses yet (Brennan: "I'd rather just have it on the in the
  tactic as a try now, even if it's 0 uses so far"). Add a move here and it joins the list.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__Reflect
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5__TryMoves
import FusedAlgebra.Foundations.Lean_9_2_5__CameraQuery
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_1__ViewAsMirror
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5_1__Curves
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots
import FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche
import FusedAlgebra.Foundations.Lean_9_2_5_2__Brouwer
import FusedAlgebra.Foundations.Lean_9_2_5_2__Jensen
import FusedAlgebra.Foundations.Lean_9_2_5_2__RoucheZeros
import FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf
import FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat
import FusedAlgebra.Foundations.Lean_9_2_5_3_3__GolfCRT
import FusedAlgebra.Foundations.Lean_9_2_5_3_4__GolfEuler
import FusedAlgebra.Foundations.Lean_9_2_5_3_5__Loops
import FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor
import FusedAlgebra.Foundations.Lean_9_2_5_3_10__GolfPigeonhole
import FusedAlgebra.Foundations.Lean_9_2_5_3_12__GolfAMGM
import FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung
import FusedAlgebra.Foundations.Lean_9_2_5_3_14__GolfAlternating

namespace Moves.Examples

open CircleOp SlopeIntercept Lean.Grind Moves Moves.Shortcuts Moves.Borrowed Moves.TryMoves Moves.CameraQuery
  Moves.Veneer Moves.Animate

-- The tactics, in the measured order (page 9.2.5, Try-list).

-- move: circ_ac | camera | tactic | circ_ac
example (k a b c : Int) : circK k a (circK k b c) = circK k c (circK k b a) := by circ_ac

-- move: by_lines | camera | tactic | by_lines
example (k c d v : Int) : turn k d (turn k c v) = turn k (circK k c d) v := by by_lines

-- move: by_slopes | both | tactic | by_slopes
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by by_slopes

-- move: by_numbers | camera | tactic | by_numbers
example (k a b c : Int) : lift k a ⊚ lift k b ⊚ lift k c = lift k c ⊚ lift k b ⊚ lift k a := by by_numbers

-- move: carry | both | tactic | carry
example (k a b : Int) : stretch (lift k (circK k a b)) = stretch (lift k a) * stretch (lift k b) := by carry

-- move: moves_normalize | camera | tactic | moves_normalize
example (a b : Int) : circ a b = circK 1 a b := by moves_normalize

-- move: set the stretch aside | camera | candidate | set_stretch_aside, Moves.TryMoves.stretch_aside_pos, Moves.TryMoves.stretch_aside_neg, Moves.TryMoves.stretch_aside_cmul, Moves.TryMoves.stretch_aside_climb, Moves.TryMoves.stretch_aside_size, def:scale
example (r x y : Rat) (hr : 0 < r) (h : 0 < x) : 0 < (scale r (x, y)).1 := by set_stretch_aside; exact h

-- The moves (page 9.2.5, The moves).

-- move: lift | camera | move | Moves.lift_compose, def:lift
example (k a b : Int) : lift k (circK k a b) = lift k a ⊚ lift k b := lift_compose k a b

-- move: read | query | move | Moves.read_lift, Moves.read_comp, def:read
example (k a : Int) : read (lift k a) = a := read_lift k a

-- move: stretch | query | move | Moves.stretch_lift, Moves.stretch_comp, def:stretch
example (k a b : Int) : stretch (lift k a ⊚ lift k b) = (1 + k * a) * (1 + k * b) := by
  rw [stretch_comp, stretch_lift, stretch_lift]

-- move: collapse | camera | move | Moves.collapse_left, Moves.collapse_right
example (f : Aff Int) : Aff.id ⊚ f = f := collapse_left f

-- move: regroup | camera | move | Moves.regroup
example (f g h : Aff Int) : (f ⊚ g) ⊚ h = f ⊚ (g ⊚ h) := regroup f g h

-- move: swap | camera | move | Moves.swap
example (k a b : Int) : lift k a ⊚ lift k b = lift k b ⊚ lift k a := swap k a b

-- move: swap_middle | camera | shortcut | Moves.swap_middle
example (k a b c d : Int) :
    (lift k a ⊚ lift k b) ⊚ (lift k c ⊚ lift k d) = (lift k a ⊚ lift k c) ⊚ (lift k b ⊚ lift k d) :=
  swap_middle k a b c d

-- move: by_lift | camera | move | Moves.by_lift
example (k a b : Int) (h : lift k a = lift k b) : a = b := by_lift h

-- move: apply | query | move | Moves.compose_apply
example (k a b : Int) : circK k a b = (lift k a).apply b := compose_apply k a b

-- move: absorb | query | move | Moves.absorb
example (k a b : Int) (h : stretch (lift k a) = 0) : circK k a b = a := absorb h b

-- move: stretch_compose | query | move | Moves.stretch_compose
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := stretch_compose k a b

-- move: compose rules | camera | move | Moves.compose_assoc, Moves.compose_comm, Moves.compose_zero
example (k a b : Int) : circK k a b = circK k b a := compose_comm k a b

-- move: is undo | query | move | Moves.is_undo, Moves.undoes_iff
example (k a a' : Int) : circK k a a' = 0 ↔ lift k a ⊚ lift k a' = Aff.id := is_undo k a a'

-- move: turn | camera | move | Moves.turn_turn, Moves.lift_turn, def:turn
example (k c d v : Int) : turn k d (turn k c v) = turn k (circK k c d) v := turn_turn k c d v

-- move: climb | camera | move | Moves.lift_climb, def:wpow
example (k a : Int) (n : Nat) : lift k (wpow k a n) = Aff.iter (lift k a) n := lift_climb k a n

-- move: flatten | camera | move | Moves.flatten, Moves.iter_add
example (k a : Int) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := flatten k a m n

-- move: stretch_climb | query | move | Moves.stretch_climb
example (k a : Int) (n : Nat) : stretch (Aff.iter (lift k a) n) = (1 + k * a) ^ n := stretch_climb k a n

-- move: shrink | query | move | Moves.shrink_undo
example (k a a' : Int) (h : circK k a a' = 0) : stretch (lift k a) * stretch (lift k a') = 1 := shrink_undo h

-- move: no_twist | camera | move | Moves.no_twist
example (t x y h k : Int) : circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
    = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := no_twist t x y h k

-- move: solve | query | move | Moves.solve
example (f : Aff Rat) (c : Rat) (h : stretch f ≠ 0) : f.apply ((c - read f) / stretch f) = c := solve f c h

-- move: test after | rule | move | Moves.CameraQuery.test_after, Moves.CameraQuery.test_after_eq, Moves.CameraQuery.lift_keeps_eq, Moves.CameraQuery.turn_keeps_eq
example (k a b : Int) (h : lift k a = lift k b) : a = b := test_after_eq (lift_keeps_eq k) h

-- The shortcuts (page 9.2.5, Shortcuts).

-- move: yield bound by join | query | shortcut | Moves.Shortcuts.yield_bound_by_join, Moves.Shortcuts.yield_bound_by_join_below, Moves.Shortcuts.chain_bound, Moves.Shortcuts.join_above, Moves.Shortcuts.join_below
example (N : Size Int) (l : List (Int × Rat)) (hl : ∀ p ∈ l, N.n p.1 ≤ p.2) :
    N.n (chain 1 (l.map Prod.fst)) ≤ chain (1 : Rat) (l.map Prod.snd) := (yield_bound_by_join N l hl).2

-- move: split | both | shortcut | Moves.Shortcuts.size2_cmul, Moves.Shortcuts.turn_cmul, Moves.Shortcuts.relative_turn
example (z w : Rat × Rat) : size2 (cmul z w) = size2 z * size2 w := size2_cmul z w

-- move: bend | query | shortcut | Moves.Shortcuts.bend_double, Moves.Shortcuts.bend_relative, Moves.Shortcuts.bend_from_turn
example (r c s : Rat) : (r * c) * (r * c) - (r * s) * (r * s) = r * r * cos2 c s := bend_double r c s

-- move: is unimodal | query | shortcut | Moves.Shortcuts.is_unimodal, def:IsUnimodal
example (t d : Nat → Rat) (T : Rat) (ht : ∀ i, t i ≤ t (i + 1)) (hd : ∀ i, 0 < d i ↔ t i < T) :
    IsUnimodal d := is_unimodal t d T ht hd

-- move: yield bound by peak | query | shortcut | Moves.Shortcuts.yield_bound_by_peak
example (d S : Nat → Rat) (hu : IsUnimodal d) (hS : ∀ i, S (i + 1) = S i + d i) (i n : Nat) (hi : d i ≤ 0) :
    S (i + n) ≤ S i := (yield_bound_by_peak d S hu hS).2 i hi n

-- move: is end peaked | query | candidate | Moves.Shortcuts.is_end_peaked, def:IsEndPeaked, def:IsValley
example (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i) (hv : IsValley d) (a b : Nat) : IsEndPeaked S a b :=
  is_end_peaked S d hS hv a b

-- move: yield bound by end | query | candidate | Moves.Shortcuts.yield_bound_by_end
example (S : Nat → Rat) (a b : Nat) (M : Rat) (he : IsEndPeaked S a b) (ha : S a ≤ M) (hb : S b ≤ M) (i : Nat)
    (h1 : a ≤ i) (h2 : i ≤ b) : S i ≤ M := yield_bound_by_end he ha hb i h1 h2

-- move: GROUP BY | query | shortcut | Moves.Borrowed.chain_groupBy, def:layers
example (k : Int) (l : List Int) : chain k l = layers k l l.length := chain_groupBy k l

-- move: swap across | camera | shortcut | Moves.Borrowed.swap_across
example (f g : Aff Int) : Aff.comp f g = Aff.comp ⟨1, cross (arrow f) (arrow g)⟩ (Aff.comp g f) := swap_across f g

-- move: is commuting | query | shortcut | Moves.Borrowed.is_commuting, Moves.Borrowed.comm_iff_cross
example (f g : Aff Int) : f ⊚ g = g ⊚ f ↔ cross (arrow f) (arrow g) = 0 := is_commuting f g

-- The candidates from 9.2.5.1, likeliest first, then Brennan's three.

-- The functional veneer: each name is one line over a core Lean list function (no monads, on purpose).

-- move: map | camera | candidate | Moves.Veneer.map_fold, def:map
example (l : List Int) : 2 * fold 2 l = fold 1 (map (fun a => 2 * a) l) :=
  map_fold (fun a => 2 * a) (fun a b => by unfold circK; grind) (by grind) l

-- move: filter | query | candidate | Moves.Veneer.filter_guard, def:filter
example (k : Rat) (l : List Rat) : 1 + k * fold k (filter (fun a => decide (0 < 1 + k * a)) l) ≠ 0 :=
  filter_guard (guard_off_wall k) _ l (fun a _ h => by have := _root_.of_decide_eq_true h; grind)

-- move: fold | camera | candidate | Moves.Veneer.fold_is_chain, Moves.Borrowed.fold_append, def:fold, def:chain
example (a b c d : Int) : fold 2 ([a, b] ++ [c, d]) = circK 2 (fold 2 [a, b]) (fold 2 [c, d]) := by
  rw [fold_is_chain, fold_is_chain, fold_is_chain]; exact fold_append 2 _ _

-- move: fuse | camera | candidate | Moves.Borrowed.fuse, def:foldLines
example (k : Int) (l : List Int) : lift k (chain k l) = foldLines k l := fuse k l

-- move: zip | camera | candidate | Moves.Veneer.zip_fold', Moves.Borrowed.zip_fold, def:zip
example (k a b c d : Int) : fold k (zip k [a, b] [c, d]) = circK k (fold k [a, b]) (fold k [c, d]) :=
  zip_fold' k _ _ rfl

-- move: guard | query | candidate | Moves.Borrowed.guard_fold, Moves.Borrowed.guard_off_wall, Moves.Borrowed.guard_pos_slope, def:Guarded
example (k : Rat) (l : List Rat) (hl : ∀ a ∈ l, 1 + k * a ≠ 0) : 1 + k * chain k l ≠ 0 :=
  guard_fold (guard_off_wall k) l hl

-- move: yield chance range | query | candidate | Moves.Borrowed.yield_chance_range, Moves.Borrowed.guard_chance
example (l : List Rat) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) : 0 ≤ chain (-1) l ∧ chain (-1) l ≤ 1 :=
  guard_fold yield_chance_range l hl

-- move: scan | query | candidate | Moves.Veneer.scan_guard, Moves.Veneer.scan_guard', def:scan
example (l : List Rat) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) : ∀ x ∈ scan (-1) l, 0 ≤ x ∧ x ≤ 1 :=
  scan_guard' yield_chance_range l hl

-- move: unnest | camera | candidate | Moves.Veneer.unnest_fold, Moves.Veneer.unnest_blocks, def:unnest
example (k a b c d e : Int) : fold k (unnest id [[a, b], [c], [d, e]]) = fold k [fold k [a, b], fold k [c], fold k [d, e]] :=
  unnest_fold k id _

-- move: is on wall | query | candidate | Moves.Veneer.is_on_wall, Moves.Veneer.probe, Moves.Veneer.probe_wall
example (a b c : Int) (h : 1 + 2 * b = 0) : 1 + 2 * fold 2 [a, b, c] = 0 :=
  (is_on_wall (fun x y => Int.mul_eq_zero.mp) (by decide) _).mpr ⟨b, by simp, h⟩

-- move: cut | camera | candidate | Moves.Veneer.cut, Moves.Veneer.cut_while
example (k a b c d : Int) : fold k [a, b, c, d] = circK k (fold k [a, b]) (fold k [c, d]) :=
  cut k 2 _

-- move: yield wall fixed | query | candidate | Moves.Borrowed.yield_wall_fixed, Moves.Borrowed.pin
example (k a : Rat) (hk : k ≠ 0) : (lift k a).apply (-1 / k) = -1 / k := yield_wall_fixed k a hk

-- move: defer | camera | candidate | Moves.Borrowed.defer_solve, Moves.Borrowed.defer_compose, Moves.Borrowed.defer_reads, def:applyH, def:solveH
example (f : Aff Int) (c : Int) : applyH f (solveH f c) = (f.m * c, f.m) := defer_solve f c

-- move: yield range | query | candidate | Moves.Borrowed.yield_range, Moves.Borrowed.bracket
example (k a₁ a₂ b₁ b₂ : Rat) (hk : 0 ≤ k) (ha : 0 ≤ a₁) (hb : 0 ≤ b₁) (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    circK k a₁ b₁ ≤ circK k a₂ b₂ := yield_range hk ha hb h₁ h₂

-- move: halve | camera | candidate | Moves.Borrowed.halve
example (k h a : Int) (hh : circK k h h = a) (n : Nat) : wpow k h (2 * n) = wpow k a n := halve hh n

-- move: decline | query | candidate | Moves.Borrowed.decline_some, Moves.Borrowed.decline_none, def:solveOpt
example (f : Aff Rat) (c x : Rat) (h : solveOpt f c = some x) : f.apply x = c := decline_some h

-- move: unroll | query | candidate | Moves.Borrowed.unroll_add, Moves.Borrowed.unroll_stretch, Moves.Borrowed.guard_unroll, def:unroll
example (k : Int) (s : Nat → Int) (m n : Nat) : unroll k s (m + n) = circK k (unroll k s m) (unroll k (fun i => s (m + i)) n) :=
  unroll_add k s m n

-- move: view as mirrored | camera | candidate | Moves.Borrowed.view_as_mirrored_keeps_mirror, Moves.Borrowed.view_as_mirrored_twice, Moves.Borrowed.view_as_mirrored_diagonal_is_swizzle, Moves.Borrowed.view_as_mirrored_half_is_flip, Moves.Borrowed.view_as_mirrored_floor, def:view_as_mirrored, Moves.Borrowed.swizzle_twice, Moves.Borrowed.swizzle_size, Moves.Borrowed.swizzle_cmul, def:swizzle, Moves.ProofGolf.Cantor.view_as_mirror_about_half, Moves.ProofGolf.Cantor.view_as_mirror_about_half_moves
example (a b d : Rat) : Moves.Borrowed.view_as_mirrored (Moves.Borrowed.tripleParts 0 0 1) 0 (Moves.Borrowed.tripleParts a b d) =
    Moves.Borrowed.tripleParts a b (-d) :=
  Moves.Borrowed.view_as_mirrored_floor a b d

-- move: slide | camera | candidate | Moves.Animate.slide_by_stretch, Moves.Animate.slide_to_wall
example (k a b : Int) : circK k a b = b + a * (1 + k * b) := slide_by_stretch k a b

-- move: view as scaled | camera | candidate | Moves.Animate.view_as_scaled, Moves.Animate.view_as_scaled_uniform, Moves.Animate.view_as_scaled_one_number
example (a b : Int) : 2 * circK 6 a b = circK 3 (2 * a) (2 * b) := view_as_scaled_one_number 6 3 2 a b (by decide)

-- move: unwrap | camera | candidate | Moves.Animate.unwrap, Moves.Animate.unwrap_walk, def:shortStep
example : shortStep 12 (13 % 12 - 11 % 12) = 13 - 11 := unwrap (by decide) (by decide)

-- move: morph | query | move | Moves.Animate.morph, Moves.Animate.morph_frames, def:turnSum
example (p : Int) (n : Nat) (P Q : Nat → Int) (hp : 0 < p) (hP : Fine p n P) (hQ : Fine p n Q)
    (hL : Leash p n P Q) : turnSum p n Q = turnSum p n P := morph hp hP hQ hL

-- move: yield part bound | query | candidate | Moves.Missing.yield_part_bound, Moves.Missing.yield_part_bound_size, Moves.Missing.drop, Moves.Missing.drop_size
example (z : Rat × Rat) : z.1 * z.1 ≤ size2 z := Moves.Missing.yield_part_bound_size z

-- move: yield bound by discriminant | query | move | Moves.Missing.yield_bound_by_discriminant, Moves.Missing.yield_bound_by_discriminant_above, Moves.Missing.yield_bound_by_discriminant_stretch, Moves.Missing.discriminate, Moves.Missing.discriminate_above, Moves.Missing.discriminate_stretch
example (a b : Rat) : 4 * (a * b) ≤ (a + b) * (a + b) := Moves.Missing.yield_bound_by_discriminant (x := a) (by grind)

-- move: descent | rule | move | Moves.Missing.descent, Moves.Missing.descent_pos
example (P : Nat → Prop) (h : ∀ n, P n → ∃ m, m < n ∧ P m) (n : Nat) : ¬ P n := Moves.Missing.descent h n

-- move: yield bound by hull | query | move | Moves.Curves.yield_bound_by_hull, Moves.Curves.yield_bound_by_hull_below, Moves.Curves.yield_bound_by_hull_bezier_below, Moves.Curves.yield_bound_by_hull_bezier, Moves.Roots.yield_bound_by_hull_step, Moves.Curves.hull_above, Moves.Curves.hull_below, Moves.Curves.hull_bezier_below, Moves.Curves.hull_bezier_above, def:bez2
example (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 ≤ Moves.Curves.bez2 2 1 3 t :=
  Moves.Curves.yield_bound_by_hull_bezier_below h0 h1 (by decide) (by decide) (by decide)

-- move: push | camera | candidate | Moves.Curves.push
example (p m : Int) (n : Nat) (P : Nat → Int) (h : ∀ i < n, Small p (m * shortStep p (P ((i + 1) % n) - P (i % n)))) :
    turnSum p n (fun i => m * P i) = m * turnSum p n P := Moves.Curves.push P h

-- move: yield crossing | query | candidate | Moves.Curves.yield_crossing, Moves.Curves.yield_crossing_find, Moves.Curves.bisect, Moves.Curves.bisect_find, def:crossAt
example (f : Nat → Rat) (n : Nat) (h0 : f 0 ≤ 0) (hn : 0 < f n) : ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) :=
  Moves.Curves.yield_crossing f n h0 hn

-- Round 3 of the showcase (Gauss–Lucas and the fundamental theorem's leash, page 9.2.5.2).

-- move: yield root of zero | query | candidate | Moves.Roots.yield_root_of_zero, def:P
example (w : Rat × Rat) (l : List (Rat × Rat)) (h : Moves.Roots.P l w = (0, 0)) : ∃ r ∈ l, w = r :=
  Moves.Roots.yield_root_of_zero l w h

-- move: yield bound by triangle | query | move | Moves.Roots.yield_bound_by_triangle
example (a b : Rat × Rat) (ha : size2 a ≤ 1 * 1) (hb : size2 b ≤ 2 * 2) : size2 (Moves.Roots.cadd a b) ≤ 3 * 3 := by
  have := Moves.Roots.yield_bound_by_triangle (A := 1) (B := 2) (by decide) (by decide) ha hb; grind

-- move: yield within 45 | query | move | Moves.Roots.yield_within_45
example (P Q : Rat × Rat) (hP : 0 < size2 P) (h : 2 * size2 (Moves.Roots.csub Q P) < size2 P) :
    0 < Moves.Roots.dot P Q := (Moves.Roots.yield_within_45 hP h).1

-- move: differentiate | camera | candidate | Moves.Roots.deriv_check, def:D
example (l : List (Rat × Rat)) (w h : Rat × Rat) :
    Moves.Roots.P l (Moves.Roots.cadd w h) = Moves.Roots.cadd (Moves.Roots.cadd (Moves.Roots.P l w)
      (cmul h (Moves.Roots.D l w))) (cmul (cmul h h) (Moves.Roots.E l w h)) := Moves.Roots.deriv_check l w h

-- move: yield near octant | query | move | Moves.Rouche.yield_near_octant, Moves.Rouche.near_of_within, Moves.Rouche.oct_rot, def:oct, def:Near
example (P Q : Rat × Rat) (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : Moves.Rouche.Near P Q) :
    Moves.Animate.Small 8 (Moves.Animate.shortStep 8 (Moves.Rouche.oct Q - Moves.Rouche.oct P)) :=
  Moves.Rouche.yield_near_octant hP hQ h

-- move: blend | camera | move | Moves.Rouche.blend_near, Moves.Rouche.blend_zero, Moves.Rouche.blend_last, def:blend, def:Room
example (N j : Nat) (A B : Rat × Rat) (hj : j < N) (hd : 0 < Moves.Roots.dot A B) (hR : Moves.Rouche.Room N A B) :
    Moves.Rouche.Near (Moves.Rouche.blend N j A B) (Moves.Rouche.blend N (j + 1) A B) :=
  Moves.Rouche.blend_near hj hd hR

-- move: yield no turns | query | move | Moves.Rouche.yield_no_turns
example (n : Nat) (k : Int) : Moves.Animate.turnSum 8 n (fun _ => k) = 0 := Moves.Rouche.yield_no_turns (by decide) n k

-- move: yield bound by line | query | candidate | Moves.Jensen.yield_bound_by_line, Moves.Jensen.wsum_line, def:mapv
example : 2 * Moves.Curves.wsum [(1, 3), (1, 7)] + (-1) * Moves.Curves.wtot [(1, 3), (1, 7)] ≤ Moves.Curves.wsum (Moves.Jensen.mapv (fun x => x * x) [(1, 3), (1, 7)]) :=
  Moves.Jensen.yield_bound_by_line (fun x => x * x) 2 (-1) _ (by decide) (fun q _ => by have := Moves.Missing.sq_nonneg (q.2 - 1); grind)

-- move: yield turns add | query | move | Moves.RoucheZeros.yield_turns_add, Moves.RoucheZeros.oct_mul, Moves.RoucheZeros.oct_mul_zero, def:NZ
example : Moves.Animate.turnSum 8 16 (Moves.Rouche.reading (fun i => Moves.Shortcuts.cmul (Moves.Rouche.sqLoop i) (Moves.Rouche.sqLoop i))) = 16 := by
  rw [Moves.RoucheZeros.yield_turns_add (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by unfold Moves.RoucheZeros.NZ; decide +kernel)
    (by decide +kernel) (by decide +kernel)]; decide

-- move: yield zero count by leash | query | candidate | Moves.RoucheZeros.yield_zero_count_by_leash, def:winding, def:TailsFine
example : Moves.RoucheZeros.lf.countP (fun r => Moves.RoucheZeros.winding 64 Moves.Rouche.sq64 r = 8) = 2 := by
  rw [Moves.RoucheZeros.yield_zero_count_by_leash (n := 64) (z := Moves.Rouche.sq64) (lf := Moves.RoucheZeros.lf) (lg := Moves.RoucheZeros.lg)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩ (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- move: yield link factor | query | candidate | Moves.ProofGolf.yield_link_factor
example (k a b : Int) : ∃ c, 1 + k * Moves.Borrowed.chain k [a, b] = (1 + k * b) * c :=
  Moves.ProofGolf.yield_link_factor k [a, b] b (by simp)

-- move: yield off seam | query | candidate | Moves.ProofGolf.yield_off_seam
example : ¬ 5 ∣ 119 := Moves.ProofGolf.yield_off_seam (m := 5) (N := 119) (by decide) ⟨24, by decide⟩

-- move: yield minimum witness | query | move | Moves.ProofGolf.yield_minimum_witness
example : ∃ m, (2 ≤ m ∧ m ∣ 119) ∧ ∀ k, k < m → ¬ (2 ≤ k ∧ k ∣ 119) :=
  Moves.ProofGolf.yield_minimum_witness ⟨119, by decide, Nat.dvd_refl 119⟩

-- move: yield climb as power | query | candidate | Moves.ProofGolf.Fermat.yield_climb_as_power
example (p : Nat) (hp : CircleOp.Cube.IsPrime p) (x : Int) : CircleOp.Cube.MEq p (wpow 1 x p) (x ^ p) :=
  Moves.ProofGolf.Fermat.yield_climb_as_power hp x

-- move: yield prime divides combination count | query | candidate | Moves.ProofGolf.Fermat.yield_prime_divides_combination_count
example (q j : Nat) (hp : CircleOp.Cube.IsPrime (q + 1)) (hj : j < q) : q + 1 ∣ CircleOp.Cube.layer (q + 1) (j + 1) :=
  Moves.ProofGolf.Fermat.yield_prime_divides_combination_count hp (by omega) (by omega) (CircleOp.Cube.absorb q j)

-- move: yield lone step witness | query | candidate | Moves.ProofGolf.CRT.yield_lone_step_witness
example : ∃ e : Int, CircleOp.Cube.MEq 3 e 1 ∧ CircleOp.Cube.MEq 5 e 0 :=
  Moves.ProofGolf.CRT.yield_lone_step_witness (by decide)

-- move: yield fills | query | candidate | Moves.ProofGolf.Euler.yield_fills
example : ([3, 9, 1, 7] : List Nat).Perm [1, 3, 7, 9] :=
  Moves.ProofGolf.Euler.yield_fills (by decide) (by decide) (by decide) (by decide)

-- move: yield period divides size | query | move | Moves.ProofGolf.Loops.yield_period_divides_size
example : 2 ∣ ([1, 3, 7, 9] : List Nat).length :=
  Moves.ProofGolf.Loops.yield_period_divides_size (g := fun y => 9 * y % 10) (by decide) 4 _ (by decide) (by decide) (by decide)
    (by decide) (fun x hx k h0 h2 => by obtain rfl : k = 1 := (by omega); revert x; decide)

-- move: yield diagonal missing row witness | query | move | Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness
example : ∀ n : Nat, (fun x : Nat => x * n % 2 == 1) ≠ fun x => !(x * x % 2 == 1) := Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness (fun n x => x * n % 2 == 1) _ (by decide)

-- view as mirror about half: merged into view as mirrored above (Brennan, Dec 12, 2026)
example : CircleOp.circK (-2) (0 : Int) 1 = 1 ∧ CircleOp.circK (-2) (1 : Int) 1 = 0 := by decide

-- move: yield fits | query | candidate | Moves.ProofGolf.Pigeonhole.yield_fits
example : ([3, 1] : List Nat).length ≤ [1, 2, 3].length := Moves.ProofGolf.Pigeonhole.yield_fits (by decide) (by decide)

-- move: yield shared hole witness pair | query | candidate | Moves.ProofGolf.Pigeonhole.yield_shared_hole_witness_pair
example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 := Moves.ProofGolf.Pigeonhole.yield_shared_hole_witness_pair (n := 3) (by decide) (· % 3) (by decide) (by decide)

-- move: yield above tangent | query | candidate | Moves.ProofGolf.AMGM.yield_above_tangent
example : (1 : Rat) ^ 2 * ((2 + 1) * 2 - 2 * 1) ≤ 2 ^ (2 + 1) := Moves.ProofGolf.AMGM.yield_above_tangent (by decide) (by decide) 2

-- move: yield bases ordered like powers | query | candidate | Moves.ProofGolf.Young.yield_bases_ordered_like_powers
example : (2 : Rat) ≤ 3 := Moves.ProofGolf.Young.yield_bases_ordered_like_powers (by decide) (by decide) 1 (by decide)

-- move: yield alternating tail between zero and first term | query | candidate | Moves.ProofGolf.Alternating.yield_alternating_tail_between_zero_and_first
example : 0 ≤ Moves.ProofGolf.Alternating.altSum (fun _ => 1) 3 ∧ Moves.ProofGolf.Alternating.altSum (fun _ => 1) 3 ≤ 1 :=
  Moves.ProofGolf.Alternating.yield_alternating_tail_between_zero_and_first 3 (fun _ => 1) (fun _ => by decide) (fun _ => Rat.le_refl)

end Moves.Examples
