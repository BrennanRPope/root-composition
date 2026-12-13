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
import FusedAlgebra.Foundations.Lean_9_2_5_3_15__GolfReverseTriangle
import FusedAlgebra.Foundations.Lean_9_2_5_4__Limits
import FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Examples

open CircleOp SlopeIntercept Lean.Grind Moves Moves.Shortcuts Moves.Borrowed Moves.TryMoves Moves.CameraQuery
  Moves.Veneer Moves.Animate

-- The tactics, in the measured order (page 9.2.5, Try-list).

-- move: by_lines | camera | tactic | by_lines
example (k c d v : Int) : turn k d (turn k c v) = turn k (circK k c d) v := by by_lines

-- move: by_slopes | both | tactic | by_slopes
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by by_slopes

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

-- move: swap | camera | move | Moves.swap
example (k a b : Int) : lift k a ⊚ lift k b = lift k b ⊚ lift k a := swap k a b

-- move: by_lift | camera | move | Moves.by_lift
example (k a b : Int) (h : lift k a = lift k b) : a = b := by_lift h

-- move: absorb | query | move | Moves.absorb
example (k a b : Int) (h : stretch (lift k a) = 0) : circK k a b = a := absorb h b

-- move: stretch_compose | query | move | Moves.stretch_compose
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := stretch_compose k a b

-- move: turn | camera | move | Moves.turn_turn, Moves.lift_turn, def:turn
example (k c d v : Int) : turn k d (turn k c v) = turn k (circK k c d) v := turn_turn k c d v

-- move: climb | camera | move | Moves.lift_climb, def:wpow
example (k a : Int) (n : Nat) : lift k (wpow k a n) = Aff.iter (lift k a) n := lift_climb k a n

-- move: no_twist | camera | move | Moves.no_twist
example (t x y h k : Int) : circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
    = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := no_twist t x y h k

-- The shortcuts (page 9.2.5, Shortcuts).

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

-- move: yield chance range | query | candidate | Moves.Borrowed.yield_chance_range, Moves.Borrowed.guard_chance
example (l : List Rat) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) : 0 ≤ chain (-1) l ∧ chain (-1) l ≤ 1 :=
  guard_fold yield_chance_range l hl

-- move: is on wall | query | candidate | Moves.Veneer.is_on_wall, Moves.Veneer.probe, Moves.Veneer.probe_wall
example (a b c : Int) (h : 1 + 2 * b = 0) : 1 + 2 * fold 2 [a, b, c] = 0 :=
  (is_on_wall (fun x y => Int.mul_eq_zero.mp) (by decide) _).mpr ⟨b, by simp, h⟩

-- move: yield wall fixed | query | candidate | Moves.Borrowed.yield_wall_fixed, Moves.Borrowed.pin
example (k a : Rat) (hk : k ≠ 0) : (lift k a).apply (-1 / k) = -1 / k := yield_wall_fixed k a hk

-- move: defer | camera | candidate | Moves.Borrowed.defer_solve, Moves.Borrowed.defer_compose, Moves.Borrowed.defer_reads, def:applyH, def:solveH
example (f : Aff Int) (c : Int) : applyH f (solveH f c) = (f.m * c, f.m) := defer_solve f c

-- move: yield range | query | candidate | Moves.Borrowed.yield_range, Moves.Borrowed.bracket
example (k a₁ a₂ b₁ b₂ : Rat) (hk : 0 ≤ k) (ha : 0 ≤ a₁) (hb : 0 ≤ b₁) (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    circK k a₁ b₁ ≤ circK k a₂ b₂ := yield_range hk ha hb h₁ h₂

-- move: view as mirrored | camera | candidate | Moves.Borrowed.view_as_mirrored_keeps_mirror, Moves.Borrowed.view_as_mirrored_twice, Moves.Borrowed.view_as_mirrored_diagonal_is_swizzle, Moves.Borrowed.view_as_mirrored_half_is_flip, Moves.Borrowed.view_as_mirrored_floor, def:view_as_mirrored, Moves.Borrowed.swizzle_twice, Moves.Borrowed.swizzle_size, Moves.Borrowed.swizzle_cmul, def:swizzle, Moves.ProofGolf.Cantor.view_as_mirror_about_half, Moves.ProofGolf.Cantor.view_as_mirror_about_half_moves
example (a b d : Rat) : Moves.Borrowed.view_as_mirrored (Moves.Borrowed.tripleParts 0 0 1) 0 (Moves.Borrowed.tripleParts a b d) =
    Moves.Borrowed.tripleParts a b (-d) :=
  Moves.Borrowed.view_as_mirrored_floor a b d

-- move: view as scaled | camera | candidate | Moves.Animate.view_as_scaled, Moves.Animate.view_as_scaled_uniform, Moves.Animate.view_as_scaled_one_number
example (a b : Int) : 2 * circK 6 a b = circK 3 (2 * a) (2 * b) := view_as_scaled_one_number 6 3 2 a b (by decide)

-- move: morph | query | move | Moves.Animate.morph, Moves.Animate.morph_frames, def:turnSum
example (p : Int) (n : Nat) (P Q : Nat → Int) (hp : 0 < p) (hP : Fine p n P) (hQ : Fine p n Q)
    (hL : Leash p n P Q) : turnSum p n Q = turnSum p n P := morph hp hP hQ hL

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

-- move: yield bound by triangle | query | move | Moves.Roots.yield_bound_by_triangle
example (a b : Rat × Rat) (ha : size2 a ≤ 1 * 1) (hb : size2 b ≤ 2 * 2) : size2 (Moves.Roots.cadd a b) ≤ 3 * 3 := by
  have := Moves.Roots.yield_bound_by_triangle (A := 1) (B := 2) (by decide) (by decide) ha hb; grind

-- move: yield within 45 | query | move | Moves.Roots.yield_within_45
example (P Q : Rat × Rat) (hP : 0 < size2 P) (h : 2 * size2 (Moves.Roots.csub Q P) < size2 P) :
    0 < Moves.Roots.dot P Q := (Moves.Roots.yield_within_45 hP h).1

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
  open Moves.RoucheZeros in
  rw [yield_zero_count_by_leash (n := 64) (z := Moves.Rouche.sq64) (lf := lf) (lg := lg)
    cached_sq64_sampled_finely_for_P_lf cached_sq64_sampled_finely_for_P_lg cached_sq64_P_lf_on_leash_of_P_lg
    cached_sq64_misses_roots_of_lf cached_sq64_misses_roots_of_lg
    cached_sq64_sampled_finely_round_roots_of_lf cached_sq64_sampled_finely_round_roots_of_lg
    cached_sq64_sampled_finely_for_partial_products_of_lf cached_sq64_sampled_finely_for_partial_products_of_lg
    cached_sq64_winds_round_each_root_of_lf_once_or_not cached_sq64_winds_round_each_root_of_lg_once_or_not]
  exact cached_sq64_winds_round_two_roots_of_lg

-- move: yield minimum witness | query | move | Moves.ProofGolf.yield_minimum_witness
example : ∃ m, (2 ≤ m ∧ m ∣ 119) ∧ ∀ k, k < m → ¬ (2 ≤ k ∧ k ∣ 119) :=
  Moves.ProofGolf.yield_minimum_witness ⟨119, by decide, Nat.dvd_refl 119⟩

-- move: yield climb as power | query | candidate | Moves.ProofGolf.Fermat.yield_climb_as_power
example (p : Nat) (hp : CircleOp.Cube.IsPrime p) (x : Int) : CircleOp.Cube.MEq p (wpow 1 x p) (x ^ p) :=
  Moves.ProofGolf.Fermat.yield_climb_as_power hp x

-- move: yield prime divides combination count | query | candidate | Moves.ProofGolf.Fermat.yield_prime_divides_combination_count
example (q j : Nat) (hp : CircleOp.Cube.IsPrime (q + 1)) (hj : j < q) : q + 1 ∣ CircleOp.Cube.layer (q + 1) (j + 1) :=
  Moves.ProofGolf.Fermat.yield_prime_divides_combination_count hp (by omega) (by omega) (CircleOp.Cube.absorb q j)

-- move: yield period divides size | query | move | Moves.ProofGolf.Loops.yield_period_divides_size
example : 2 ∣ ([1, 3, 7, 9] : List Nat).length :=
  Moves.ProofGolf.Loops.yield_period_divides_size (g := fun y => 9 * y % 10) (by decide) 4 _ (by decide) (by decide) (by decide)
    (by decide) (fun x hx k h0 h2 => by obtain rfl : k = 1 := (by omega); revert x; decide)

-- move: yield diagonal missing row witness | query | move | Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness
example : ∀ n : Nat, (fun x : Nat => x * n % 2 == 1) ≠ fun x => !(x * x % 2 == 1) := Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness (fun n x => x * n % 2 == 1) _ (by decide)

-- view as mirror about half: merged into view as mirrored above (Brennan, Dec 12, 2026)
example : CircleOp.circK (-2) (0 : Int) 1 = 1 ∧ CircleOp.circK (-2) (1 : Int) 1 = 0 := by decide

-- move: yield shared hole witness pair | query | candidate | Moves.ProofGolf.Pigeonhole.yield_shared_hole_witness_pair
example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 := Moves.ProofGolf.Pigeonhole.yield_shared_hole_witness_pair (n := 3) (by decide) (· % 3) (by decide) (by decide)

-- move: yield above tangent | query | candidate | Moves.ProofGolf.AMGM.yield_above_tangent
example : (1 : Rat) ^ 2 * ((2 + 1) * 2 - 2 * 1) ≤ 2 ^ (2 + 1) := Moves.ProofGolf.AMGM.yield_above_tangent (by decide) (by decide) 2

-- move: yield alternating tail between zero and first term | query | candidate | Moves.ProofGolf.Alternating.yield_alternating_tail_between_zero_and_first
example : 0 ≤ Moves.ProofGolf.Alternating.altSum (fun _ => 1) 3 ∧ Moves.ProofGolf.Alternating.altSum (fun _ => 1) 3 ≤ 1 :=
  Moves.ProofGolf.Alternating.yield_alternating_tail_between_zero_and_first 3 (fun _ => 1) (fun _ => by decide) (fun _ => Rat.le_refl)

-- move: yield floor by reverse triangle | query | candidate | Moves.ProofGolf.ReverseTriangle.yield_floor_by_reverse_triangle
example : (3 - 1) * (3 - 1) ≤ size2 (Moves.Roots.cadd (3, 0) (-1, 0)) :=
  Moves.ProofGolf.ReverseTriangle.yield_floor_by_reverse_triangle (A := 3) (B := 1) (by decide) (by decide)
    (by unfold size2; grind) (by unfold size2; grind)

-- move: yield bound of limit by every cut | query | candidate | Moves.Limits.Bracket.yield_bound_of_limit_by_every_cut
example : Moves.Limits.e ≤ Moves.Limits.Bracket.ofRat 3 :=
  Moves.Limits.Bracket.yield_bound_of_limit_by_every_cut _ 3 (fun n => yield_weak_bound_from_strict_bound (CircleOp.E.s_lt_three (n + 1)))

-- move: yield floor of limit by every cut | query | candidate | Moves.Limits.Bracket.yield_floor_of_limit_by_every_cut
example : Moves.Limits.Bracket.ofRat 2 ≤ Moves.Limits.e :=
  Moves.Limits.Bracket.yield_floor_of_limit_by_every_cut _ 2
    (fun n => Rat.le_trans (by decide +kernel : (2 : Rat) ≤ CircleOp.E.s 1) (Moves.Limits.e.lo_le_hi_any 0 n))

-- move: yield equal by shared point at every step | query | candidate | Moves.Limits.Bracket.yield_equal_by_shared_point_at_every_step
example (x : Moves.Limits.Bracket) : x ≈ x :=
  Moves.Limits.Bracket.yield_equal_by_shared_point_at_every_step x x fun n =>
    ⟨x.lo n, Moves.Limits.Bracket.holds_lo x n, Moves.Limits.Bracket.holds_lo x n⟩

-- move: yield equal by close points at every step | query | candidate | Moves.Limits.SeriesProduct.yield_equal_by_close_points_at_every_step
example (x : Moves.Limits.Bracket) : x ≈ x :=
  Moves.Limits.SeriesProduct.yield_equal_by_close_points_at_every_step x x fun n ε hε =>
    ⟨x.lo n, x.lo n, Moves.Limits.Bracket.holds_lo x n, Moves.Limits.Bracket.holds_lo x n, by grind, by grind⟩

-- The Lean wrappers (page 9.2.5.5; names approved by Brennan one at a time, Dec 13, 2026). Each covers the core Lean
-- lemmas its doc comment names, with a setting where one action covers several of them.

-- move: yield product keeps sign above zero | query | candidate | Moves.yield_product_keeps_sign_above_zero, Moves.yield_product_keeps_sign_above_zero_power, def:aboveZero
example : (0 : Rat) < 2 * 3 ∧ (0 : Rat) ≤ 2 ^ 5 :=
  ⟨yield_product_keeps_sign_above_zero .strict (by decide) (by decide),
   yield_product_keeps_sign_above_zero_power .weak (by decide)⟩

-- move: yield product monotone in one input | query | candidate | Moves.yield_product_monotone_in_one_input, def:withFactor
example : (2 : Rat) * 5 ≤ 3 * 5 ∧ (5 : Rat) * 2 < 5 * 3 :=
  ⟨yield_product_monotone_in_one_input .weak .first (by decide) (by decide),
   yield_product_monotone_in_one_input .strict .second (by decide) (by decide)⟩

-- move: yield weak bound from strict bound | query | candidate | Moves.yield_weak_bound_from_strict_bound
example : (2 : Rat) ≤ 3 := yield_weak_bound_from_strict_bound (by decide)

-- move: view as power with one factor split off | camera | candidate | Moves.view_as_power_with_one_factor_split_off
example (a : Rat) : a ^ 3 = a ^ 2 * a := view_as_power_with_one_factor_split_off a 2

-- move: yield equal one from product with inverse | query | candidate | Moves.yield_equal_one_from_product_with_inverse, def:inverseProductIsOne
example : (3 : Rat) * 3⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second 3 (by decide)

-- move: yield inverse keeps sign above zero | query | candidate | Moves.yield_inverse_keeps_sign_above_zero
example : (0 : Rat) < 4⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by decide)

end Moves.Examples
