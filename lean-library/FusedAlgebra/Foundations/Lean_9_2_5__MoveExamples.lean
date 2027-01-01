/-
  FusedAlgebra.Foundations.Lean_9_2_5__MoveExamples: every move, with one example in the expected syntax (tree 9.2.5)
  ===================================================================================================================

  Since Dec 10, 2026, each move comes with an example of how to use it, so that readers see the common syntax that is expected
  and the proof tree works properly, and with a use count, how many times proofs have depended on it, that drives what
  `try_moves` recommends.

  This file is the register of moves. Each entry is a comment line

      -- move: <name in words> | <camera, query, both or rule> | <move, shortcut, tactic or candidate> | <Lean names>

  followed by one example that Lean checks. `tools/move_counts.py` reads the register, counts how often each move's
  Lean names are used across Root Composition Language's files, writes the counts and examples into page 9.2.5, and writes
  `Lean_9_2_5__MoveCounts.lean`, the order `try_moves` follows. A name marked `def:` is counted but not tried.
  Every move is tried, including candidates with no uses yet. Add a move here and it joins the list.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__Reflect
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerAggregates
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5__TryMoves
import FusedAlgebra.Foundations.Lean_9_2_5__CameraQuery
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative
import FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets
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
import FusedAlgebra.Foundations.Lean_9_2_5_4_14__Integral
import FusedAlgebra.Foundations.Lean_9_2_5_4_15__IntegralRules
import FusedAlgebra.Foundations.Lean_9_2_5_4_16__NumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_17__ToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma
import FusedAlgebra.Foundations.Lean_9_2_5_4_19__NumberCurveRules
import FusedAlgebra.Foundations.Lean_9_2_5_4_20__ChainRule
import FusedAlgebra.Foundations.Lean_9_2_5_4_22__GammaStep
import FusedAlgebra.Foundations.Lean_9_2_5_4_23__GammaSameFraction
import FusedAlgebra.Foundations.Lean_9_2_5_4_24__FractionPowers
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas
import FusedAlgebra.Foundations.Lean_9_2_5_4_27__CurveBoxes
import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5_3_16__GolfDyadicDial
import FusedAlgebra.Foundations.Lean_9_2_5_4_31__AreaLog
import FusedAlgebra.Foundations.Lean_9_2_5_4_32__ExpOfLog
import FusedAlgebra.Foundations.Lean_9_2_5_4_33__GammaOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution
import FusedAlgebra.Foundations.Lean_9_2_5_4_37__HalfSquare
import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder
import FusedAlgebra.Foundations.Lean_9_2_5_4_39__GammaHalfSquare
import FusedAlgebra.Foundations.Lean_9_2_5_4_41__StirlingStep
import FusedAlgebra.Foundations.Lean_9_2_5_4_42__StirlingRemainder
import FusedAlgebra.Foundations.Lean_9_2_5_4_44__GammaHalfSteps
import FusedAlgebra.Foundations.Lean_9_2_5_4_45__WallisSinePowers
import FusedAlgebra.Foundations.Lean_9_2_5_4_46__SinhOverArgument
import FusedAlgebra.Foundations.Lean_9_2_5_4_47__GammaWithRate
import FusedAlgebra.Foundations.Lean_9_2_5_4_48__BetaOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_49__SwapRisingFalling
import FusedAlgebra.Foundations.Lean_9_2_5_4_50__BetaTimesGamma
import FusedAlgebra.Foundations.Lean_9_2_5_4_51__WatsonError

namespace Moves.Examples

open CircleOp SlopeIntercept Lean.Grind Moves Moves.Shortcuts Moves.Borrowed Moves.TryMoves Moves.CameraQuery
  Moves.Veneer Moves.Animate

-- The three moves on a chain (page 9.2.5.9, the core).

-- move: yield aggregate relation by stepwise relation | query | candidate | Moves.yield_aggregate_relation_by_stepwise_relation, Moves.map_aggregate_of_any_operation, Moves.aggregate_property_of_any_operation, def:CompositionCompatibleRelation
-- Example (setting: the property "even", kept by composing on dial 2): even numbers compose to an even number.
example (l : List Int) (h : ∀ a ∈ l, a % 2 = 0) : (chain 2 l).aggregate % 2 = 0 := by
  have c := yield_aggregate_relation_by_stepwise_relation (op := circK 2) (e := 0) (.ofProperty (fun a : Int => a % 2 = 0) rfl
    fun a b ha hb => by
      show circK 2 a b % 2 = 0
      rw [circK_eq_add_add_mul, Int.mul_assoc, Int.add_mul_emod_self_left, Int.add_emod, ha, hb]; rfl) (fun a => a) (fun _ => ()) l h
  rwa [List.map_id'] at c

-- move: yield aggregate equal by regrouped composition | query | candidate | Moves.yield_aggregate_equal_by_regrouped_composition, Moves.LevelSets.aggregate_perm, Moves.Borrowed.aggregate_append, Moves.LevelSets.aggregate_map_compose
-- Example (dial 2): compose [1, 2] and [3], then compose the two aggregates; the order inside the list does not matter.
example : (chain (2 : Int) [3, 1, 2]).aggregate = (chain 2 [(chain 2 [1, 2]).aggregate, (chain 2 [3]).aggregate]).aggregate :=
  yield_aggregate_equal_by_regrouped_composition (blocks := [[1, 2], [3]]) (by decide)

-- move: yield end equal start composed with aggregate of steps | query | candidate | Moves.yield_end_equal_start_composed_with_aggregate_of_steps, Moves.yield_aggregate_equal_by_closed_loop_of_corrections, CircleOp.E.rsum_telescope, CircleOp.E.rsum_eq_of_closed_loop
-- Example (dial 1, growth): from 1 to 3 to 7 by steps of 1, since 1 ∘₁ 1 = 3 and 1 ∘₁ 3 = 7.
example : circK (1 : Int) 1 (chain 1 ((List.range 2).map fun _ => 1)).aggregate = 7 :=
  yield_end_equal_start_composed_with_aggregate_of_steps (fun _ => 1) (fun i => [1, 3, 7].getD i 0) 2 (by decide)

-- move: yield start composed with aggregate equal aggregate composed with end by stepwise intertwining | query | candidate | Moves.yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining, Moves.aggregate_unchanged_by_intertwined_links_when_start_commutes, Moves.aggregates_from_neighboring_starts_intertwined
-- Example (joining words, where order matters): "ab" in front of "cab", "cab" and "cab" in front of "c", carried over by "ab".
example : ["a", "b"] ++ (Chain.mk (· ++ ·) [] ((List.range 2).map fun _ => ["c", "a", "b"])).aggregate
    = (Chain.mk (· ++ ·) [] ((List.range 2).map fun _ => ["a", "b", "c"])).aggregate ++ ["a", "b"] :=
  yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining _ _ (fun _ => ["a", "b"]) 2 fun _ _ => rfl

-- The tactics, in the measured order (page 9.2.5, Try-list).

-- move: yield equal aggregates by equal affine maps | camera | tactic | yield_equal_aggregates_by_equal_affine_maps
example (k c d v : Int) : circK k (circK k v c) d = circK k v (circK k c d) := by yield_equal_aggregates_by_equal_affine_maps

-- move: view as composed affine maps | both | tactic | view_as_composed_affine_maps
example (k a b : Int) : (view_as_affine_map k (circK k a b)).slope = (view_as_affine_map k a).slope * (view_as_affine_map k b).slope := by view_as_composed_affine_maps
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by view_as_composed_affine_maps slopes

-- move: view as composition normal form | camera | tactic | view_as_composition_normal_form
example (a b : Int) : circ a b = circK 1 a b := by view_as_composition_normal_form

-- move: view as directions by removing positive scale factors | camera | candidate | view_as_directions_by_removing_positive_scale_factors, Moves.TryMoves.stretch_aside_pos, Moves.TryMoves.stretch_aside_neg, Moves.TryMoves.stretch_aside_cmul, Moves.TryMoves.stretch_aside_climb, Moves.TryMoves.stretch_aside_size, def:scale
example (r x y : Moves.Fraction) (hr : 0 < r) (h : 0 < x) : 0 < (scale r (x, y)).1 := by view_as_directions_by_removing_positive_scale_factors; exact h

-- The moves (page 9.2.5, The moves).

-- move: view as affine map | camera | move | Moves.view_as_affine_map_compose, def:view_as_affine_map
example (k a b : Int) : view_as_affine_map k (circK k a b) = view_as_affine_map k a ⊚ view_as_affine_map k b := view_as_affine_map_compose k a b

-- move: yield equal numbers by equal affine maps | camera | move | Moves.yield_equal_numbers_by_equal_affine_maps
example (k a b : Int) (h : view_as_affine_map k a = view_as_affine_map k b) : a = b := yield_equal_numbers_by_equal_affine_maps h

-- move: yield composition with absorbing element equal absorbing element | query | move | Moves.yield_composition_with_absorbing_element_equal_absorbing_element, Moves.Borrowed.yield_composition_with_absorbing_element_equal_absorbing_element_at_wall
example (k a b : Int) (h : (view_as_affine_map k a).slope = 0) : circK k a b = a ∧ circK k b a = a :=
  yield_composition_with_absorbing_element_equal_absorbing_element h b
example (k a : Moves.Fraction) (hk : k ≠ 0) : (view_as_affine_map k a).apply (-1 / k) = -1 / k :=
  Moves.Borrowed.yield_composition_with_absorbing_element_equal_absorbing_element_at_wall k a hk

-- move: yield slope of composition equal product of slopes | query | move | Moves.yield_slope_of_composition_equal_product_of_slopes, CircleOp.slope_of_circK_equal_product_of_slopes
example (k a b : Int) : (view_as_affine_map k a ⊚ view_as_affine_map k b).slope = (1 + k * a) * (1 + k * b) := by
  rw [yield_slope_of_composition_equal_product_of_slopes, slope_view_as_affine_map, slope_view_as_affine_map]
example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) :=
  CircleOp.slope_of_circK_equal_product_of_slopes k a b

-- move: yield affine map of composition power equal iterated affine map | camera | move | Moves.yield_affine_map_of_composition_power_equal_iterated_affine_map, def:wpow
example (k a : Int) (n : Nat) : view_as_affine_map k (wpow k a n) = Aff.iter (view_as_affine_map k a) n := yield_affine_map_of_composition_power_equal_iterated_affine_map k a n

-- The shortcuts (page 9.2.5, Shortcuts).

-- move: is unimodal | query | shortcut | Moves.Shortcuts.is_unimodal, def:IsUnimodal, def:IsValley, def:IsUnimodalWith, def:Hump.early
example (t d : Nat → Moves.Fraction) (T : Moves.Fraction) (ht : ∀ i, t i ≤ t (i + 1)) (hd : ∀ i, 0 < d i ↔ t i < T) :
    IsUnimodal d := is_unimodal .peak t d T ht hd

-- move: yield bound by unimodal maximum | query | shortcut | Moves.Shortcuts.yield_bound_by_unimodal_maximum, Moves.Shortcuts.rises_before, Moves.Shortcuts.falls_after, Moves.Shortcuts.end_peaked_of_valley, def:Hump.top
example (S d : Nat → Moves.Fraction) (hS : ∀ i, S (i + 1) = S i + d i) (hv : IsValley d) (a b : Nat) (M : Moves.Fraction)
    (ha : S a ≤ M) (hb : S b ≤ M) (i : Nat) (h1 : a ≤ i) (h2 : i ≤ b) : S i ≤ M :=
  yield_bound_by_unimodal_maximum .valley S d hS hv a b M (fun j hj => by rcases hj with h | h <;> subst h <;> assumption) i h1 h2

-- move: yield aggregate equal weighted sum of elementary symmetric polynomials | query | shortcut | Moves.Borrowed.yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials, def:layers
example (k : Int) (l : List Int) : (chain k l).aggregate = layers k l l.length := yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials k l

-- move: yield commutator equal translation by cross product | camera | move | Moves.Borrowed.yield_commutator_equal_translation_by_cross_product, Moves.yield_commutator_equal_translation_by_cross_product_same_dial
example (f g : Aff Int) : Aff.comp f g = Aff.comp ⟨1, cross (arrow f) (arrow g)⟩ (Aff.comp g f) := yield_commutator_equal_translation_by_cross_product f g
example (k a b : Int) : view_as_affine_map k a ⊚ view_as_affine_map k b = view_as_affine_map k b ⊚ view_as_affine_map k a :=
  yield_commutator_equal_translation_by_cross_product_same_dial k a b

-- move: yield affine maps commute iff cross product is zero | query | shortcut | Moves.Borrowed.yield_affine_maps_commute_iff_cross_product_is_zero
example (f g : Aff Int) : f ⊚ g = g ⊚ f ↔ cross (arrow f) (arrow g) = 0 := yield_affine_maps_commute_iff_cross_product_is_zero f g

-- The candidates from 9.2.5.1, likeliest first, then the three kept for being reversible.

-- The functional veneer: zip and scan, each one line over a core Lean list function (no monads, on purpose).

-- move: yield probabilistic sum stays in unit interval | query | candidate | Moves.Borrowed.yield_probabilistic_sum_stays_in_unit_interval
example (l : List Moves.Fraction) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) : 0 ≤ (chain (-1) l).aggregate ∧ (chain (-1) l).aggregate ≤ 1 :=
  guard_aggregate yield_probabilistic_sum_stays_in_unit_interval l hl

-- move: yield zero product property of aggregate | query | candidate | Moves.Veneer.yield_zero_product_property_of_aggregate, Moves.Veneer.probe
example (a b c : Int) (h : 1 + 2 * b = 0) : 1 + 2 * (chain 2 [a, b, c]).aggregate = 0 :=
  (yield_zero_product_property_of_aggregate (fun x y => Int.mul_eq_zero.mp) (by decide) _).mpr ⟨b, by simp, h⟩

-- move: view as homogeneous coordinates | camera | candidate | Moves.Borrowed.view_as_homogeneous_coordinates_solve, Moves.Borrowed.view_as_homogeneous_coordinates_compose, Moves.Borrowed.view_as_homogeneous_coordinates_reads, def:applyH, def:solveH
example (f : Aff Int) (c : Int) : applyH f (solveH f c) = (f.slope * c, f.slope) := view_as_homogeneous_coordinates_solve f c

-- move: yield composition monotone in both inputs | query | candidate | Moves.Borrowed.yield_composition_monotone_in_both_inputs
-- Setting: fractions (P := ofLinearOrder, "not negative" is 0 ≤ x) on a nonnegative dial with nonnegative inputs,
-- where both slopes are at least 1.
example (k a₁ a₂ b₁ b₂ : Moves.Fraction) (hk : 0 ≤ k) (ha : 0 ≤ a₁) (hb : 0 ≤ b₁) (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    circK k a₁ b₁ ≤ circK k a₂ b₂ := by
  have m : (0 : Moves.Fraction) ≤ circK k a₂ b₂ - circK k a₁ b₁ :=
    yield_composition_monotone_in_both_inputs Moves.Limits.NonnegPart.ofLinearOrder
      (show (0 : Moves.Fraction) ≤ 1 + k * a₁ by
        have : 0 ≤ k * a₁ := yield_product_keeps_sign_above_zero .weak hk ha; constructive_linarith)
      (show (0 : Moves.Fraction) ≤ 1 + k * b₂ by
        have : 0 ≤ k * b₂ := yield_product_keeps_sign_above_zero .weak hk (show 0 ≤ b₂ by constructive_linarith)
        constructive_linarith)
      (show (0 : Moves.Fraction) ≤ a₂ - a₁ by constructive_linarith) (show (0 : Moves.Fraction) ≤ b₂ - b₁ by constructive_linarith)
  constructive_linarith

-- move: yield aggregate bound by stepwise bound | query | candidate | Moves.Borrowed.yield_aggregate_bound_by_stepwise_bound
-- Example (setting: fractions, dial 1, compounding): up to one tenth, then up to one fifth, is at most 0.32 in all.
example : (0 : Moves.Fraction) ≤ (chain 1 ([((1 : Moves.Fraction) / 20, (1 : Moves.Fraction) / 10), (1 / 10, 1 / 5)].map Prod.snd)).aggregate
    - (chain 1 ([((1 : Moves.Fraction) / 20, (1 : Moves.Fraction) / 10), (1 / 10, 1 / 5)].map Prod.fst)).aggregate :=
  yield_aggregate_bound_by_stepwise_bound Moves.Limits.NonnegPart.ofLinearOrder 1 _ (by
    intro p hp
    show (0 : Moves.Fraction) ≤ p.2 - p.1 ∧ (0 : Moves.Fraction) ≤ 1 + 1 * p.1 ∧ (0 : Moves.Fraction) ≤ 1 + 1 * p.2
    revert p hp; decide +kernel)
-- Example (setting: bracket numbers, dial 0, the Stirling gaps d(n) = log n! − (n + ½)·log n + n against the ceiling
-- staircase 1/(12n)): over any run of steps, d(n) ≤ d(n + m) + (1/(12n) − 1/(12(n + m))); here n = 1, m = 3.
example := Moves.Limits.StirlingRemainder.gap_run_above (α := Moves.Fraction) 0 3

-- move: invariant derivative | query | candidate | Moves.InvariantDerivative.invariant_derivative_equal_slope_times_derivative, Moves.InvariantDerivative.invariant_derivative_commutes_with_composition, def:invariant_derivative
example (p : List Int) (a : Int) :
    Moves.InvariantDerivative.invariant_derivative 1 p a
      = (view_as_affine_map 1 a).slope * Moves.InvariantDerivative.polynomial_derivative p a :=
  Moves.InvariantDerivative.invariant_derivative_equal_slope_times_derivative 1 p a

-- move: partition into level sets | query | candidate | Moves.LevelSets.partition_into_level_sets_patch_iff, def:Moves.LevelSets.partition_into_level_sets
-- Example (setting: the 5 × 5 grid, key x² + y²): fixing the squared radius slices the grid into six circles.
example : (Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5).map
    (fun U => (Moves.LevelSets.grid5.filter U).length) = [1, 4, 4, 4, 8, 4] := by decide

-- move: restrict to cover | camera | candidate | Moves.LevelSets.restrict_to_cover_keeps_values, def:Moves.LevelSets.restrict_to_cover
-- Example: every piece of a restriction holds the whole's values (here the height x + y), read on its own patch.
example (cover : List (Int × Int → Bool)) (p : Moves.LevelSets.Piece (Int × Int) Int)
    (hp : p ∈ Moves.LevelSets.restrict_to_cover cover (fun q => q.1 + q.2)) : p.localSection = fun q => q.1 + q.2 :=
  Moves.LevelSets.restrict_to_cover_keeps_values cover _ hp

-- move: is agreeing on overlaps | query | candidate | Moves.LevelSets.is_agreeing_on_overlaps_iff, def:Moves.LevelSets.is_agreeing_on_overlaps
-- Example (setting: the left half x ≤ 0 and the right half x ≥ 0 of the grid, overlapping on x = 0): they agree there.
example : Moves.LevelSets.is_agreeing_on_overlaps
    [(⟨fun p => decide (p.1 ≤ 0), fun p => p.1 * p.1 + p.2⟩ : Moves.LevelSets.Piece (Int × Int) Int),
     ⟨fun p => decide (0 ≤ p.1), fun p => p.1 * p.1 + p.2⟩] Moves.LevelSets.grid5 = true := by decide

-- move: glue pieces | camera | candidate | Moves.LevelSets.yield_glued_restriction_equal_original, def:Moves.LevelSets.glue_pieces
-- Example: restrict the height x + y to the circles, glue it back, and read it at (1, 2): 3, the height itself.
example : Moves.LevelSets.glue_pieces (Moves.LevelSets.restrict_to_cover
    (Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5)
    (fun q : Int × Int => q.1 + q.2)) 0 (1, 2) = 3 := by decide

-- move: yield glued whole agrees with every piece | query | candidate | Moves.LevelSets.yield_glued_whole_agrees_with_every_piece
-- Example: two pieces that agree on overlaps; the glued whole matches the second piece wherever it covers.
example (ps : List (Moves.LevelSets.Piece Int Int)) (xs : List Int)
    (h : Moves.LevelSets.is_agreeing_on_overlaps ps xs = true) (x : Int) (hx : x ∈ xs)
    (p : Moves.LevelSets.Piece Int Int) (hp : p ∈ ps) (hpx : p.patch x = true) :
    Moves.LevelSets.glue_pieces ps 0 x = p.localSection x :=
  Moves.LevelSets.yield_glued_whole_agrees_with_every_piece ps xs 0 h hx hp hpx

-- move: yield aggregate equal by levelwise composition | query | candidate | Moves.LevelSets.yield_aggregate_equal_by_levelwise_composition
-- Example (setting: dial 1, the heights x + y on the grid, sliced into circles): total circle by circle.
example : (chain (1 : Int) (Moves.LevelSets.grid5.map (fun p => p.1 + p.2))).aggregate
    = (chain 1 ((Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5).map
        (fun U => (chain 1 ((Moves.LevelSets.grid5.filter U).map (fun p => p.1 + p.2))).aggregate))).aggregate :=
  Moves.LevelSets.yield_aggregate_equal_by_levelwise_composition 1 Moves.LevelSets.radiusSq _ Moves.LevelSets.grid5

-- move: view as reflected | camera | candidate | Moves.Borrowed.view_as_reflected_keeps_mirror, Moves.Borrowed.view_as_reflected_twice, Moves.Borrowed.view_as_reflected_diagonal_is_swizzle, Moves.Borrowed.view_as_reflected_half_is_flip, Moves.Borrowed.view_as_reflected_floor, def:view_as_reflected, Moves.Borrowed.swizzle_twice, Moves.Borrowed.swizzle_size, Moves.Borrowed.swizzle_cmul, def:swizzle, Moves.ProofGolf.Cantor.view_as_mirror_about_half, Moves.ProofGolf.Cantor.view_as_mirror_about_half_moves
example (a b d : Moves.Fraction) : Moves.Borrowed.view_as_reflected (Moves.Borrowed.tripleParts 0 0 1) 0 (Moves.Borrowed.tripleParts a b d) =
    Moves.Borrowed.tripleParts a b (-d) :=
  Moves.Borrowed.view_as_reflected_floor a b d

-- move: view as scaled | camera | candidate | Moves.Animate.view_as_scaled, Moves.Animate.view_as_scaled_uniform, CircleOp.circK_rescale
example (a b : Fin 2 → Int) : (fun i => 2 * circK 6 (a i) (b i)) = fun i => circK 3 (2 * a i) (2 * b i) :=
  view_as_scaled_uniform (fun _ => 6) (fun _ => 3) a b 2 (fun _ => by decide)
example (a b : Int) : 2 * circK 6 a b = circK 3 (2 * a) (2 * b) := CircleOp.circK_rescale 6 3 2 a b (by decide)

-- move: yield equal winding numbers by pointwise closeness within quarter turn | query | move | Moves.Animate.yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn, Moves.Animate.equal_winding_numbers_across_frames, def:turnSum
example (p : Int) (n : Nat) (P Q : Nat → Int) (hp : 0 < p) (hP : Fine p n P) (hQ : Fine p n Q)
    (hL : CloseWithinQuarterTurn p n P Q) : turnSum p n Q = turnSum p n P := yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn hp hP hQ hL

-- move: yield discriminant sign of quadratic | query | move | Moves.Missing.yield_discriminant_sign_of_quadratic, def:QuadraticReading, Moves.Missing.yield_discriminant_sign_of_quadratic_of_monic_root, Moves.Missing.yield_discriminant_sign_of_quadratic_on_slopes_of_composition
example (a b : Moves.Fraction) : 4 * (a * b) ≤ (a + b) * (a + b) := Moves.Missing.yield_discriminant_sign_of_quadratic_of_monic_root (x := a) (by constructive_arith)
example (s p : Moves.Fraction) (h : ∀ t : Moves.Fraction, 0 ≤ 1 * t * t + s * t + p) : s * s ≤ 4 * 1 * p :=
  Moves.Missing.yield_discriminant_sign_of_quadratic .neverNegative ⟨by decide, h⟩

-- move: yield property holds nowhere by descent along well-founded order | rule | move | Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order, Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers, Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_positive_whole_numbers
example (P : Nat → Prop) (h : ∀ n, P n → ∃ m, m < n ∧ P m) (n : Nat) : ¬ P n :=
  Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers h n

-- move: yield weighted average on same side of line | query | move | Moves.Curves.yield_weighted_average_on_same_side_of_line, Moves.Curves.yield_bound_by_hull, Moves.Curves.yield_bound_by_hull_below, Moves.Jensen.yield_bound_by_line, Moves.Curves.yield_bound_by_hull_bezier_below, Moves.Curves.yield_bound_by_hull_bezier, Moves.Roots.yield_bound_by_hull_step, def:bez2, def:mapv, def:LineSide.holds
example : 2 * Moves.Curves.wsum ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction)) + (-1) * Moves.Curves.wtot ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction)) ≤ Moves.Curves.wsum (Moves.Curves.mapv (fun x : Moves.Fraction => x * x) ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction))) :=
  Moves.Curves.yield_weighted_average_on_same_side_of_line .above (fun x => x * x) 2 (-1) _ (by decide)
    (fun q _ => by have := OrderedFieldFacts.mul_self_nonneg (q.2 - 1); show 2 * q.2 + -1 ≤ q.2 * q.2; constructive_arith)

-- move: yield winding number of loop raised to power equal power times winding number | camera | candidate | Moves.Curves.yield_winding_number_of_loop_raised_to_power_equal_power_times_winding_number
example (p m : Int) (n : Nat) (P : Nat → Int) (h : ∀ i < n, Small p (m * shortStep p (P ((i + 1) % n) - P (i % n)))) :
    turnSum p n (fun i => m * P i) = m * turnSum p n P := Moves.Curves.yield_winding_number_of_loop_raised_to_power_equal_power_times_winding_number P h

-- move: yield zero crossing witness | query | candidate | Moves.ProofGolf.yield_zero_crossing_witness, Moves.Curves.yield_zero_crossing_witness_by_halving, def:crossAt
example (f : Nat → Moves.Fraction) (n : Nat) (h0 : f 0 ≤ 0) (hn : 0 < f n) : ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) :=
  Moves.ProofGolf.yield_zero_crossing_witness f n h0 hn

-- Round 3 of the showcase (Gauss–Lucas and the fundamental theorem's leash, page 9.2.5.2).

-- move: yield squared norm of sum at most square of summed norm bounds | query | move | Moves.Roots.yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds
example (a b : Moves.Fraction × Moves.Fraction) (ha : size2 a ≤ 1 * 1) (hb : size2 b ≤ 2 * 2) : size2 (Moves.Roots.cadd a b) ≤ 3 * 3 := by
  have := Moves.Roots.yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds (A := 1) (B := 2) (by decide) (by decide) ha hb; constructive_arith

-- move: yield closeness within turn fraction by squared gap bound | query | move | Moves.Rouche.yield_closeness_within_turn_fraction_by_squared_gap_bound, def:TurnFraction
example (P Q : Moves.Fraction × Moves.Fraction) (h : 2 * size2 (Moves.Roots.csub Q P) < size2 P) :
    Moves.Rouche.CloseWithinEighthTurn P Q := Moves.Rouche.yield_closeness_within_turn_fraction_by_squared_gap_bound .eighth h
example (P Q : Moves.Fraction × Moves.Fraction) (h : size2 (Moves.Roots.csub Q P) < size2 P) :
    0 < Moves.Roots.dot P Q := Moves.Rouche.yield_closeness_within_turn_fraction_by_squared_gap_bound .quarter h

-- move: yield octants at most one apart by closeness within eighth turn | query | move | Moves.Rouche.yield_octants_at_most_one_apart_by_closeness_within_eighth_turn, Moves.Rouche.near_of_within, Moves.Rouche.oct_rot, def:oct, def:CloseWithinEighthTurn
example (P Q : Moves.Fraction × Moves.Fraction) (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : Moves.Rouche.CloseWithinEighthTurn P Q) :
    Moves.Animate.Small 8 (Moves.Animate.shortStep 8 (Moves.Rouche.oct Q - Moves.Rouche.oct P)) :=
  Moves.Rouche.yield_octants_at_most_one_apart_by_closeness_within_eighth_turn hP hQ h

-- move: yield neighbouring interpolation steps within eighth turn | query | move | Moves.Rouche.yield_neighbouring_interpolation_steps_within_eighth_turn, Moves.Rouche.interpolate_linearly_first_step, Moves.Rouche.interpolate_linearly_last_step, def:interpolate_linearly, def:Room
example (N j : Nat) (A B : Moves.Fraction × Moves.Fraction) (hj : j < N) (hd : 0 < Moves.Roots.dot A B) (hR : Moves.Rouche.Room N A B) :
    Moves.Rouche.CloseWithinEighthTurn (Moves.Rouche.interpolate_linearly N j A B) (Moves.Rouche.interpolate_linearly N (j + 1) A B) :=
  Moves.Rouche.yield_neighbouring_interpolation_steps_within_eighth_turn hj hd hR

-- move: yield winding number of constant loop equal zero | query | move | Moves.Rouche.yield_winding_number_of_constant_loop_equal_zero
example (n : Nat) (k : Int) : Moves.Animate.turnSum 8 n (fun _ => k) = 0 := Moves.Rouche.yield_winding_number_of_constant_loop_equal_zero (by decide) n k

-- move: yield winding number of product equal sum of winding numbers | query | move | Moves.RoucheZeros.yield_winding_number_of_product_equal_sum_of_winding_numbers, Moves.RoucheZeros.oct_mul, Moves.RoucheZeros.oct_mul_zero, def:NZ
example : Moves.Animate.turnSum 8 16 (Moves.Rouche.reading (fun i => Moves.Shortcuts.cmul (Moves.Rouche.sqLoop i) (Moves.Rouche.sqLoop i))) = 16 := by
  rw [Moves.RoucheZeros.yield_winding_number_of_product_equal_sum_of_winding_numbers (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by unfold Moves.RoucheZeros.NZ; decide +kernel)
    (by decide +kernel) (by decide +kernel)]; decide

-- move: yield zero count by pointwise closeness within quarter turn | query | candidate | Moves.RoucheZeros.yield_zero_count_by_pointwise_closeness_within_quarter_turn, def:winding, def:TailsFine
example : Moves.RoucheZeros.lf.countP (fun r => Moves.RoucheZeros.winding 64 Moves.Rouche.sq64 r = 8) = 2 := by
  open Moves.RoucheZeros in
  rw [yield_zero_count_by_pointwise_closeness_within_quarter_turn (n := 64) (z := Moves.Rouche.sq64) (lf := lf) (lg := lg)
    cached_sq64_sampled_finely_for_P_lf cached_sq64_sampled_finely_for_P_lg cached_sq64_P_lf_to_P_lg_squared_gap_under_half
    cached_sq64_misses_roots_of_lf cached_sq64_misses_roots_of_lg
    cached_sq64_sampled_finely_round_roots_of_lf cached_sq64_sampled_finely_round_roots_of_lg
    cached_sq64_sampled_finely_for_partial_products_of_lf cached_sq64_sampled_finely_for_partial_products_of_lg
    cached_sq64_winds_round_each_root_of_lf_once_or_not cached_sq64_winds_round_each_root_of_lg_once_or_not]
  exact cached_sq64_winds_round_two_roots_of_lg

-- move: yield minimum witness | query | move | Moves.ProofGolf.yield_minimum_witness
example : ∃ m, (2 ≤ m ∧ m ∣ 119) ∧ ∀ k, k < m → ¬ (2 ≤ k ∧ k ∣ 119) :=
  Moves.ProofGolf.yield_minimum_witness ⟨119, by decide, Nat.dvd_refl 119⟩

-- move: yield equal composition power and power mod prime | query | candidate | Moves.ProofGolf.Fermat.yield_equal_composition_power_and_power_mod_prime
example (p : Nat) (hp : CircleOp.Cube.IsPrime p) (x : Int) : CircleOp.Cube.MEq p (wpow 1 x p) (x ^ p) :=
  Moves.ProofGolf.Fermat.yield_equal_composition_power_and_power_mod_prime hp x

-- move: yield prime divides binomial coefficient | query | candidate | Moves.ProofGolf.Fermat.yield_prime_divides_binomial_coefficient
example (q j : Nat) (hp : CircleOp.Cube.IsPrime (q + 1)) (hj : j < q) : q + 1 ∣ CircleOp.Cube.layer (q + 1) (j + 1) :=
  Moves.ProofGolf.Fermat.yield_prime_divides_binomial_coefficient hp (by constructive_linarith) (by constructive_linarith) (CircleOp.Cube.absorb q j)

-- move: yield period divides size | query | move | Moves.ProofGolf.Loops.yield_period_divides_size
example : 2 ∣ ([1, 3, 7, 9] : List Nat).length :=
  Moves.ProofGolf.Loops.yield_period_divides_size (g := fun y => 9 * y % 10) (by decide) 4 _ (by decide) (by decide) (by decide)
    (by decide) (fun x hx k h0 h2 => by obtain rfl : k = 1 := (by constructive_linarith); revert x; decide)

-- move: yield diagonal missing row witness | query | move | Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness
example : ∀ n : Nat, (fun x : Nat => x * n % 2 == 1) ≠ fun x => !(x * x % 2 == 1) := Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness (fun n x => x * n % 2 == 1) _ (by decide)

-- (the general form of the descent move, with a well-founded order as its parameter)
-- (used on page 9.2.5.3.16: no size is smaller than itself, on ℕ as a scale of sizes)
example (x : Nat) : ¬ Moves.ProofGolf.DyadicDial.natSizes.lt x x :=
  Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order Moves.ProofGolf.DyadicDial.natSizes.wf
    (P := fun y => Moves.ProofGolf.DyadicDial.natSizes.lt y y) (fun y hy => ⟨y, hy, hy⟩) x

-- view as mirror about half: merged into view as reflected above (Dec 12, 2026)
example : CircleOp.circK (-2) (0 : Int) 1 = 1 ∧ CircleOp.circK (-2) (1 : Int) 1 = 0 := by decide

-- move: yield collision witness pair | query | candidate | Moves.ProofGolf.Pigeonhole.yield_collision_witness_pair
example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 := Moves.ProofGolf.Pigeonhole.yield_collision_witness_pair (n := 3) (by decide) (· % 3) (by decide) (by decide)

-- move: yield power curve above tangent line | query | candidate | Moves.ProofGolf.AMGM.yield_power_curve_above_tangent_line
example : (1 : Moves.Fraction) ^ 2 * ((2 + 1) * 2 - 2 * 1) ≤ 2 ^ (2 + 1) := Moves.ProofGolf.AMGM.yield_power_curve_above_tangent_line (by decide) (by decide) 2

-- move: yield alternating sum between zero and first term | query | candidate | Moves.ProofGolf.Alternating.yield_alternating_sum_between_zero_and_first_term
example : 0 ≤ Moves.ProofGolf.Alternating.altSum (fun _ => (1 : Moves.Fraction)) 3 ∧ Moves.ProofGolf.Alternating.altSum (fun _ => (1 : Moves.Fraction)) 3 ≤ 1 :=
  Moves.ProofGolf.Alternating.yield_alternating_sum_between_zero_and_first_term 3 (fun _ => 1) (fun _ => by decide) (fun _ => OrderedFieldFacts.le_refl)

-- move: yield lower bound by reverse triangle | query | candidate | Moves.ProofGolf.ReverseTriangle.yield_lower_bound_by_reverse_triangle
example : ((3 : Moves.Fraction) - 1) * (3 - 1) ≤ size2 (Moves.Roots.cadd ((3 : Moves.Fraction), (0 : Moves.Fraction)) (-1, 0)) :=
  Moves.ProofGolf.ReverseTriangle.yield_lower_bound_by_reverse_triangle (A := (3 : Moves.Fraction)) (B := (1 : Moves.Fraction)) (by decide) (by decide)
    (by unfold size2; constructive_arith) (by unfold size2; constructive_arith)

-- move: yield bound of limit by every bracket end | query | candidate | Moves.Limits.Bracket.yield_bound_of_limit_by_every_bracket_end, Moves.Limits.Bracket.yield_upper_bound_of_limit_by_every_lower_bracket_end, Moves.Limits.Bracket.yield_lower_bound_of_limit_by_every_upper_bracket_end
example : Moves.Limits.e ≤ Moves.Limits.Bracket.ofRat (3 : Moves.Fraction) :=
  Moves.Limits.Bracket.yield_bound_of_limit_by_every_bracket_end .below _ 3 (fun n => yield_weak_bound_from_strict_bound (CircleOp.E.s_lt_three (n + 1)))

-- move: yield equal by close points at every step | query | candidate | Moves.Limits.Bracket.yield_equal_by_close_points_at_every_step, Moves.Limits.Bracket.yield_equal_by_shared_point_at_every_step
example (x : Moves.Limits.Bracket Moves.Fraction) : x ≈ x :=
  Moves.Limits.Bracket.yield_equal_by_close_points_at_every_step x x fun n ε hε =>
    ⟨x.lo n, x.lo n, Moves.Limits.Bracket.holds_lo x n, Moves.Limits.Bracket.holds_lo x n, by constructive_arith, by constructive_arith⟩

-- The Lean wrappers (page 9.2.5.5; names reviewed one at a time, Dec 13, 2026). Each covers the core Lean
-- lemmas its doc comment names, with a setting where one action covers several of them.

-- move: yield product keeps sign above zero | query | candidate | Moves.yield_product_keeps_sign_above_zero, Moves.yield_product_keeps_sign_above_zero_power, def:aboveZero
example : (0 : Moves.Fraction) < 2 * 3 ∧ (0 : Moves.Fraction) ≤ 2 ^ 5 :=
  ⟨yield_product_keeps_sign_above_zero .strict (by decide) (by decide),
   yield_product_keeps_sign_above_zero_power .weak (by decide)⟩

-- move: yield product monotone in one input | query | candidate | Moves.yield_product_monotone_in_one_input, def:withFactor
example : (2 : Moves.Fraction) * 5 ≤ 3 * 5 ∧ (5 : Moves.Fraction) * 2 < 5 * 3 :=
  ⟨yield_product_monotone_in_one_input .weak .first (by decide) (by decide),
   yield_product_monotone_in_one_input .strict .second (by decide) (by decide)⟩

-- move: yield weak bound from strict bound | query | candidate | Moves.yield_weak_bound_from_strict_bound
example : (2 : Moves.Fraction) ≤ 3 := yield_weak_bound_from_strict_bound (by decide)

-- move: view as power with one factor split off | camera | candidate | Moves.view_as_power_with_one_factor_split_off
example (a : Moves.Fraction) : a ^ 3 = a ^ 2 * a := view_as_power_with_one_factor_split_off a 2

-- move: yield equal one from product with inverse | query | candidate | Moves.yield_equal_one_from_product_with_inverse, def:inverseProductIsOne
example : (3 : Moves.Fraction) * 3⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second 3 (by decide)

-- move: yield inverse keeps sign above zero | query | candidate | Moves.yield_inverse_keeps_sign_above_zero
example : (0 : Moves.Fraction) < 4⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by decide)

-- The integral (page 9.2.5.4.14, Dec 13, 2026). Area under a curve by halving
-- boxes; the exact value from a curve that climbs like it.

-- move: yield area equal by antiderivative | query | candidate | Moves.Limits.NumberCurves.yield_area_equal_by_antiderivative, Moves.Limits.Integral.yield_area_equal_by_antiderivative_of_fraction_curve, def:areaUnder, Moves.Limits.HalfSquare.yield_area_equal_by_antiderivative_of_rising_falling, Moves.Limits.HalfSquare.area_under_bell_area_times_bell_equal_half_square, Moves.Limits.HalfSquare.row_area_equal_bell_times_bell_area
theorem slope_one_zero_two : Moves.Limits.Integral.SlopeBound (fun _ : Moves.Fraction => 1) 0 2 0 := by
  intro x y _ _ _; constructor <;> constructive_arith
example : Moves.Limits.Integral.areaUnder (fun _ : Moves.Fraction => 1) 0 2 0 (by decide +kernel) (by decide +kernel) slope_one_zero_two
    ≈ Moves.Limits.Bracket.ofRat ((fun x : Moves.Fraction => x) 2 - (fun x : Moves.Fraction => x) 0) :=
  Moves.Limits.Integral.yield_area_equal_by_antiderivative_of_fraction_curve (by decide +kernel) (by decide +kernel) slope_one_zero_two
    (fun x => x) (M := 0) (by decide +kernel) (fun x y _ _ _ => by constructor <;> constructive_arith)

-- The rules of the integral (page 9.2.5.4.15, Dec 13, 2026; step 2 of 5).
example : (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel) ≈
    Moves.Limits.Bracket.sub (Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (Moves.Limits.exp (-1)) :=
  Moves.Limits.NumberCurves.yield_area_equal_by_antiderivative _ _
    (Moves.Limits.NumberCurves.expNegAntiderivative 1)
    (Moves.Limits.NumberCurves.expNegAntiderivative_close 1 (by decide +kernel)) _
    (Moves.Limits.NumberCurves.expNegAntiderivative_ends_hold 1)

-- move: yield equal area of sum and sum of areas | query | candidate | Moves.Limits.NumberCurveRules.yield_equal_area_of_sum_and_sum_of_areas, Moves.Limits.IntegralRules.yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves
theorem slope_two_x_zero_one : Moves.Limits.Integral.SlopeBound (fun x : Moves.Fraction => x + x) 0 1 2 := by
  intro x y _ hxy _
  show y + y - (x + x) ≤ 2 * (y - x) ∧ x + x - (y + y) ≤ 2 * (y - x)
  constructor <;> constructive_linarith
example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x + x) 0 1 2 (by decide +kernel) (by decide +kernel) slope_two_x_zero_one ≈
    Moves.Limits.Bracket.add (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_x_zero_one)
      (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_x_zero_one) :=
  Moves.Limits.IntegralRules.yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ _ _
example : ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).add
      (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel))).area (by decide +kernel) ≈
    Moves.Limits.Bracket.add ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel))
      ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel)) :=
  Moves.Limits.NumberCurveRules.yield_equal_area_of_sum_and_sum_of_areas _ _ _

-- move: yield equal area of scaled curve and scaled area | query | candidate | Moves.Limits.NumberCurveRules.yield_equal_area_of_scaled_curve_and_scaled_area, Moves.Limits.IntegralRules.yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve, Moves.Limits.GammaWithRate.yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling, Moves.Limits.GammaWithRate.yield_equal_area_of_scaled_curve_and_scaled_area_of_outward_areas, def:scaledHeights, def:scaledOutward
theorem slope_three_x_zero_one : Moves.Limits.Integral.SlopeBound (fun x : Moves.Fraction => 3 * x) 0 1 3 := by
  intro x y _ hxy _
  show 3 * y - 3 * x ≤ 3 * (y - x) ∧ 3 * x - 3 * y ≤ 3 * (y - x)
  constructor <;> constructive_linarith
example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => 3 * x) 0 1 3 (by decide +kernel) (by decide +kernel) slope_three_x_zero_one ≈
    Moves.Limits.Bracket.scale 3 (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_x_zero_one) :=
  Moves.Limits.IntegralRules.yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve 3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ _
example : ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).scale 3).area (by decide +kernel) ≈
    Moves.Limits.Bracket.scale 3 ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel)) :=
  Moves.Limits.NumberCurveRules.yield_equal_area_of_scaled_curve_and_scaled_area _ _ _

-- move: yield area monotone in curve | query | candidate | Moves.Limits.NumberCurveRules.yield_area_monotone_in_curve, Moves.Limits.IntegralRules.yield_area_monotone_in_curve_of_fraction_curves, Moves.Limits.SwapOrder.yield_area_monotone_in_curve_of_box_heights, Moves.Limits.SwapOrder.bell_area_square_between
example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x * x) 0 1 2 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_sq_zero_one ≤
    Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_x_zero_one :=
  Moves.Limits.IntegralRules.yield_area_monotone_in_curve_of_fraction_curves (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _
    (fun x hx hx1 => by
      have := yield_product_monotone_in_one_input .weak .first hx1 hx
      simp only [ProductInput.withFactor] at this; grind)
example : (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel) ≤
    (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).shift.area (by decide +kernel) :=
  Moves.Limits.NumberCurveRules.yield_area_monotone_in_curve _ _ _
    (fun t ht => ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).value_shift t ht).2)

-- move: yield equal area and sum of areas split at point | query | candidate | Moves.Limits.NumberCurveRules.yield_equal_area_and_sum_of_areas_split_at_point, Moves.Limits.IntegralRules.yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve, Moves.Limits.GammaOfNumber.yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights
example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel)
      Moves.Limits.Integral.slope_x_zero_one ≈
    Moves.Limits.Bracket.add
      (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 (1 / 3) 1 (by decide +kernel) (by decide +kernel)
        (Moves.Limits.IntegralRules.slopeBound_left Moves.Limits.Integral.slope_x_zero_one (by decide +kernel)))
      (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) (1 / 3) 1 1 (by decide +kernel) (by decide +kernel)
        (Moves.Limits.IntegralRules.slopeBound_right Moves.Limits.Integral.slope_x_zero_one (by decide +kernel))) :=
  Moves.Limits.IntegralRules.yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _
example : (Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel) ≈
    Moves.Limits.Bracket.add
      (((Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).restrict 0 1 (by decide +kernel)
        (by decide +kernel)).area (by decide +kernel))
      (((Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).restrict 1 2 (by decide +kernel)
        (by decide +kernel)).area (by decide +kernel)) :=
  Moves.Limits.NumberCurveRules.yield_equal_area_and_sum_of_areas_split_at_point _
    (by decide +kernel) (by decide +kernel)
-- (used on page 9.2.5.4.33: Γ's area on [1, 3] is its area on [1, 2] plus its area on [2, 3], here at s = 1)
example := Moves.Limits.GammaOfNumber.gammaPiece_join (Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ => (by decide : (0 : Moves.Fraction) ≤ 1))
  (a := 1) (b := 2) (c := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- move: yield area to infinity equal by shrinking bound | query | candidate | Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound, Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
example : Moves.Limits.ToInfinity.expNegOutward.toInfinity ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) :=
  Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound _ _ (fun j =>
    ⟨Moves.Limits.Bracket.le_trans (Moves.Limits.ToInfinity.expNegArea_near_one (α := Moves.Fraction) j).1
        (Moves.Limits.Bracket.add_le_add (Moves.Limits.Bracket.le_refl _) (fun _ => by
          show Moves.Limits.ToInfinity.expNegTailBound j ≤ 2 * Moves.Limits.ToInfinity.expNegTailBound j
          have := Moves.Limits.ToInfinity.expNegTailBound_nonneg (α := Moves.Fraction) j; constructive_arith)),
     Moves.Limits.Bracket.le_trans (Moves.Limits.ToInfinity.expNegArea_near_one (α := Moves.Fraction) j).2
        (Moves.Limits.Bracket.add_le_add (Moves.Limits.Bracket.le_refl _) (fun _ => by
          show Moves.Limits.ToInfinity.expNegTailBound j ≤ 2 * Moves.Limits.ToInfinity.expNegTailBound j
          have := Moves.Limits.ToInfinity.expNegTailBound_nonneg (α := Moves.Fraction) j; constructive_arith))⟩)
example (n Q : Nat) : (Moves.Limits.GammaFractions.fracOutward (α := Moves.Fraction) (n + Q + 1) Q).toInfinity ≈
    Moves.Limits.Bracket.scale (Moves.Limits.GammaStep.frac n Q) (Moves.Limits.GammaFractions.fracOutward n Q).toInfinity :=
  Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound _ _ (Moves.Limits.GammaStep.stepBound n Q)
    (Moves.Limits.GammaStep.stepBound_small n Q) (fun j => Moves.Limits.GammaStep.fracArea_step_within n Q j)

-- move: yield close antiderivative of product | query | candidate | Moves.Limits.Gamma.yield_close_antiderivative_of_product
example : Moves.Limits.Gamma.CloseAntiderivative (fun t : Moves.Fraction => t * t) (fun t => 1 * t + t * 1) 0 1 :=
  Moves.Limits.Gamma.yield_close_antiderivative_of_product (Moves.Limits.Gamma.close_id 0 1)
    (Moves.Limits.Gamma.close_id 0 1) (BF := 1) (fun t _ _ => by constructor <;> constructive_arith) (Bf := 1)
    (fun t _ _ => by constructor <;> constructive_arith) (BG := 1) (fun t _ _ => by constructor <;> constructive_arith)
    (Moves.Limits.Gamma.slope_id 0 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- move: yield close antiderivative along rising curve | query | candidate | Moves.Limits.ChainRule.yield_close_antiderivative_along_rising_curve
example (Q : Nat) (X : Moves.Fraction) (hX : 0 ≤ X) (L : Nat) :
    Moves.Limits.Gamma.CloseAntiderivative (fun u => -Moves.Limits.expSum (-(u ^ (Q + 1))) (L + 1))
      (fun u => -(-Moves.Limits.expSum (-(u ^ (Q + 1))) L) * (((Q : Moves.Fraction) + 1) * u ^ Q)) 0 X :=
  Moves.Limits.ChainRule.yield_close_antiderivative_along_rising_curve
    (Moves.Limits.Gamma.close_neg (Moves.Limits.Gamma.close_expSum_neg (OrderedFieldFacts.pow_nonneg hX) L))
    (Moves.Limits.Gamma.close_pow hX Q) (Moves.Limits.ChainRule.pow_rises X (Q + 1))
    (Moves.Limits.ChainRule.pow_mapsInto (Q + 1)) (Moves.Limits.Gamma.slope_pow (Q + 1))
    (fun t h1 h2 => by
      have := Moves.Limits.Gamma.expSum_neg_boundedBy (OrderedFieldFacts.pow_nonneg (n := Q + 1) hX) L t h1 h2
      constructor <;> constructive_arith)
    (Moves.Limits.Gamma.powSlope_nonneg hX (Q + 1))
    (Moves.Limits.Gamma.negSumBound_nonneg (OrderedFieldFacts.pow_nonneg hX))
-- Example (recipe, the reciprocal rule: outer curve 1/u, inner curve 1 + s², rising on [0, 1]): 2/(1 + s²) has rate
-- −2s·2/(1 + s²)², the rule behind the half-angle walk of the quarter circle.
example := Moves.Limits.WallisSinePowers.close_halfAngleRate (α := Moves.Fraction)

-- move: yield area equal scaled area by scaled antiderivative rises | query | candidate | Moves.Limits.GammaSameFraction.yield_area_equal_scaled_area_by_scaled_antiderivative_rises
-- (used on page 9.2.5.4.23 for u = v^k: area out to Y for kp/kq is 1/k of the area out to Y^k for p/q)
example {a b a' b' : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b)
    (d : Moves.Limits.NumberCurves.NumberCurve a' b') (hab : a ≤ b) (hab' : a' ≤ b') (r : Moves.Fraction) (hr : 0 ≤ r)
    (F G : Nat → Moves.Fraction → Moves.Fraction) (hF : ∀ k, Moves.Limits.Gamma.CloseAntiderivative (F k) (c.approx k) a b)
    (hG : ∀ k, Moves.Limits.Gamma.CloseAntiderivative (G k) (d.approx k) a' b')
    (hFG : ∀ k, G k b' - G k a' = r * (F k b - F k a)) :
    d.area hab' ≈ Moves.Limits.Bracket.scale r (c.area hab) :=
  Moves.Limits.GammaSameFraction.yield_area_equal_scaled_area_by_scaled_antiderivative_rises c d hab hab' r hr F G hF hG hFG

-- move: yield equal nonnegative numbers by equal positive powers | query | candidate | Moves.Limits.FractionPowers.yield_equal_nonnegative_numbers_by_equal_positive_powers
-- (used on page 9.2.5.4.24: any number ≥ 0 whose q-th power is T is the q-th root of T)
example (x : Moves.Limits.Bracket Moves.Fraction) (hx : Moves.Limits.Bracket.ofRat (0 : Moves.Fraction) ≤ x) (Q : Nat) (T : Moves.Fraction) (hT : 0 ≤ T)
    (h : Moves.Limits.FractionPowers.powNum x (Q + 1) ≈ Moves.Limits.Bracket.ofRat T) :
    x ≈ Moves.Limits.FractionPowers.rootNum Q T hT :=
  Moves.Limits.FractionPowers.yield_equal_nonnegative_numbers_by_equal_positive_powers hx
    (Moves.Limits.FractionPowers.rootNum_nonneg Q hT) Q
    (Moves.Limits.Bracket.equal_trans h (Moves.Limits.Bracket.equal_symm (Moves.Limits.FractionPowers.rootNum_pow Q hT)))

-- move: yield lower box sum at most upper box sum | query | candidate | Moves.Limits.BoxAreas.yield_lower_box_sum_at_most_upper_box_sum
-- (used on page 9.2.5.4.26: floors under any cutting stay below ceilings over any other)
example {a b s : Moves.Fraction} (H : Moves.Limits.BoxAreas.Heights a b) (L U : List (Moves.Fraction × Moves.Fraction × Moves.Fraction × Moves.Fraction))
    (hL : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsFloorOn H) s L)
    (hU : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsCeilingOn H) s U)
    (he : Moves.Limits.BoxAreas.pieceEnd s L = Moves.Limits.BoxAreas.pieceEnd s U) :
    Moves.Limits.BoxAreas.pieceSum s L ≤ Moves.Limits.BoxAreas.pieceSum s U :=
  Moves.Limits.BoxAreas.yield_lower_box_sum_at_most_upper_box_sum H hL hU he

-- move: yield equal area of box heights by squeeze | query | candidate | Moves.Limits.BoxAreas.BoxHeights.yield_equal_area_of_box_heights_by_squeeze
-- (used on page 9.2.5.4.26: the flat height 1 on [0, 1] has area 1)
example : Moves.Limits.BoxAreas.flatOne.toBoxHeights.area ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) :=
  Moves.Limits.BoxAreas.flatOne_area_equal_one

-- move: yield number curve area between lower and upper box sums | query | candidate | Moves.Limits.CurveBoxes.yield_number_curve_area_between_lower_and_upper_box_sums, Moves.Limits.GammaTFormToInfinity.yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box
-- (used on page 9.2.5.4.27 to show a curve's area and a box area agree)
example {a b : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b) (hab : a ≤ b) (L U : List (Moves.Fraction × Moves.Fraction × Moves.Fraction × Moves.Fraction))
    (hL : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsFloorOn c.value) a L)
    (heL : Moves.Limits.BoxAreas.pieceEnd a L = b)
    (hU : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsCeilingOn c.value) a U)
    (heU : Moves.Limits.BoxAreas.pieceEnd a U = b) :
    Moves.Limits.Bracket.ofRat (Moves.Limits.BoxAreas.pieceSum a L) ≤ c.area hab ∧
      c.area hab ≤ Moves.Limits.Bracket.ofRat (Moves.Limits.BoxAreas.pieceSum a U) :=
  Moves.Limits.CurveBoxes.yield_number_curve_area_between_lower_and_upper_box_sums c hab hL heL hU heU
-- (used on page 9.2.5.4.29 for the blow-up near t = 0: heights between 0 and 1 on [0, α] give an area at most α)
example {a b m M : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b) (hab : a ≤ b)
    (hm : ∀ t ht, Moves.Limits.Bracket.ofRat m ≤ c.value t ht) (hM : ∀ t ht, c.value t ht ≤ Moves.Limits.Bracket.ofRat M) :
    Moves.Limits.Bracket.ofRat (m * (b - a)) ≤ c.area hab ∧ c.area hab ≤ Moves.Limits.Bracket.ofRat (M * (b - a)) :=
  Moves.Limits.GammaTFormToInfinity.yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box c hab hm hM

-- move: yield equal area of number curve and box heights by pointwise equal heights | query | candidate | Moves.Limits.CurveBoxes.yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights
-- (used on page 9.2.5.4.27: the flat curve 1 and the flat boxes 1 on [0, 1])
example : (Moves.Limits.CurveBoxes.oneCurve 0 1).area (by constructive_arith) ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) :=
  Moves.Limits.CurveBoxes.oneCurve_area_equal_one

-- move: yield area to end within tail bound of area to infinity | query | candidate | Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity
-- (used on page 9.2.5.4.29: Γ's area out to 1 + j is within its tail of Γ at fractions)
example (n Q j : Nat) :
    Moves.Limits.GammaFractions.fracArea (α := Moves.Fraction) n Q j ≤ Moves.Limits.Bracket.add (Moves.Limits.GammaFractions.fracOutward n Q).toInfinity
      (Moves.Limits.Bracket.ofRat ((Moves.Limits.GammaFractions.fracOutward n Q).tail j)) :=
  (Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity (Moves.Limits.GammaFractions.fracOutward n Q) j).1

-- move: yield area under reciprocal equal log rise | query | candidate | Moves.Limits.AreaLog.yield_area_under_reciprocal_equal_log_rise
-- (used on page 9.2.5.4.31: the area under 1/x from 1 to 2 is log 2 − log 1)
example : Moves.Limits.AreaLog.areaUnderReciprocal 1 2 (by decide +kernel) (by decide +kernel) ≈
    Moves.Limits.Bracket.sub (Moves.Limits.log (2 : Moves.Fraction) (by decide +kernel)) (Moves.Limits.log (1 : Moves.Fraction) (by decide +kernel)) :=
  Moves.Limits.AreaLog.yield_area_under_reciprocal_equal_log_rise (by decide +kernel) (by decide +kernel)

-- move: yield equal area under reciprocal by scaling both ends | query | candidate | Moves.Limits.AreaLog.yield_equal_area_under_reciprocal_by_scaling_both_ends
-- (used on page 9.2.5.4.31 for log(x·y) = log x + log y)
example : Moves.Limits.AreaLog.areaUnderReciprocal (3 * 1 : Moves.Fraction) (3 * 2) (by decide +kernel) (by decide +kernel) ≈
    Moves.Limits.AreaLog.areaUnderReciprocal 1 2 (by decide +kernel) (by decide +kernel) :=
  Moves.Limits.AreaLog.yield_equal_area_under_reciprocal_by_scaling_both_ends (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- move: yield log of product equal sum of logs | query | candidate | Moves.Limits.AreaLog.yield_log_of_product_equal_sum_of_logs
-- (used on page 9.2.5.4.31: log 6 = log 2 + log 3)
example : Moves.Limits.log (2 * 3) (by decide +kernel) ≈
    Moves.Limits.Bracket.add (Moves.Limits.log (2 : Moves.Fraction) (by decide +kernel)) (Moves.Limits.log (3 : Moves.Fraction) (by decide +kernel)) :=
  Moves.Limits.AreaLog.yield_log_of_product_equal_sum_of_logs (by decide +kernel) (by decide +kernel)

-- move: yield log rise between inner and outer box areas | query | candidate | Moves.Limits.ExpOfLog.yield_log_rise_between_inner_and_outer_box_areas
-- Boxes under 1/x on [1, 2]: 1/2 ≤ log 2 − log 1 ≤ 1.
example := Moves.Limits.ExpOfLog.yield_log_rise_between_inner_and_outer_box_areas (a := (1 : Moves.Fraction)) (b := 2) (by decide +kernel) (by decide +kernel)

-- move: yield exp of log of fraction equal same fraction | query | candidate | Moves.Limits.ExpOfLog.yield_exp_of_log_of_fraction_equal_same_fraction
-- e undoes log at 3.
example : Moves.Limits.PowerOfNumber.expOfNumber (Moves.Limits.log (3 : Moves.Fraction) (by decide +kernel)) ≈ Moves.Limits.Bracket.ofRat (3 : Moves.Fraction) :=
  Moves.Limits.ExpOfLog.yield_exp_of_log_of_fraction_equal_same_fraction (by decide +kernel)

-- move: yield successive cross product sum at most twice end product | query | candidate | Moves.Limits.GammaStepOfNumber.yield_successive_cross_product_sum_at_most_twice_end_product
-- Example: with r and f both the constant 1, the gaps are all 0 and stay under the box 2·1·1.
example := Moves.Limits.GammaStepOfNumber.yield_successive_cross_product_sum_at_most_twice_end_product
  (fun _ => Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ => Moves.Limits.Bracket.ofRat (1 : Moves.Fraction))
  (fun _ _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (fun _ _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (fun _ => Moves.Limits.Bracket.le_refl _) (fun _ => Moves.Limits.Bracket.le_refl _) 3

-- move: yield area by parts | query | candidate | Moves.Limits.GammaStepOfNumber.ByPartsCurves.yield_area_by_parts, Moves.Limits.GammaStepOfNumber.yield_area_by_parts_of_power_times_exp, def:ByPartsCurves
-- Example (setting t^s times e^(−t)): s = 1 on [1, 2]: the area under t·e^(−t) is the area under e^(−t) plus 1·e^(−1) − 2·e^(−2).
example := Moves.Limits.GammaStepOfNumber.yield_area_by_parts_of_power_times_exp (Moves.Limits.Bracket.ofRat (1 : Moves.Fraction))
  (fun _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (a := 1) (b := 2) (by decide) (by decide)

-- move: yield equal area by substitution | query | candidate | Moves.Limits.AreaBySubstitution.yield_equal_area_by_substitution, Moves.Limits.AreaBySubstitution.angle_area_keeps_by_turning, Moves.Limits.GammaTForm.yield_equal_area_by_substitution_of_rising_falling_power_map, Moves.Limits.GammaTForm.yield_equal_area_by_substitution_of_gamma_height, def:powerPullback, Moves.Limits.GammaWithRate.yield_equal_area_by_substitution_of_rising_falling_linear_map, def:linearPullback
-- Example (setting: stretching the ruler by c): Γ's area on [ca, cb] is c^s times the area under t^(s−1)·e^(−ct) on [a, b].
example := @Moves.Limits.GammaWithRate.gamma_piece_equal_scaled_rate_piece
-- Example (setting: turning the slope by 1/5): the area under 1/(1 + s²) from 1/5 to 5/12 is the area from 0 to 1/5.
example := Moves.Limits.AreaBySubstitution.angle_area_keeps_by_turning (c := (1 / 5 : Moves.Fraction)) (a := 0) (b := 1 / 5)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- move: yield equal iterated areas by swapping order | query | candidate | Moves.Limits.SwapOrder.yield_equal_iterated_areas_by_swapping_order, Moves.Limits.SwapOrder.wedge_rows_equal_columns
-- Example (setting: the wedge 0 ≤ y ≤ x ≤ 1): added by rows it equals added by columns along the rays y = x·s.
example := Moves.Limits.SwapOrder.wedge_rows_equal_columns (α := Moves.Fraction) 1 (by decide)

-- move: yield limit of composition equal composition of limits | query | candidate | Moves.Borrowed.yield_limit_of_composition_equal_composition_of_limits
-- Example (setting: fractions, dial 1): a within one hundredth of 1 and b within one hundredth of 2 (|a| ≤ 2, |2| ≤ 2)
-- give a ∘₁ b within 1/100 + 1/100 + 1·(2·(1/100) + 2·(1/100)), six hundredths, of 1 ∘₁ 2 = 5.
example (a b : Moves.Fraction) (ha : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (a - 1) (1 / 100))
    (hb : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (b - 2) (1 / 100))
    (haM : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost a 2) :
    Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (circK 1 a b - circK 1 1 2)
      (1 / 100 + 1 / 100 + 1 * (2 * (1 / 100) + 2 * (1 / 100))) :=
  yield_limit_of_composition_equal_composition_of_limits Moves.Limits.NonnegPart.ofLinearOrder (h := (1 / 2 : Moves.Fraction))
    (by decide +kernel) (by show (0 : Moves.Fraction) ≤ 1 - 1 ∧ (0 : Moves.Fraction) ≤ 1 + 1; decide +kernel) ha hb haM
    (by show (0 : Moves.Fraction) ≤ 2 - 2 ∧ (0 : Moves.Fraction) ≤ 2 + 2; decide +kernel)

-- move: yield square of area to infinity equal by shrinking bound | query | shortcut | Moves.Limits.GammaHalfSquare.yield_square_of_area_to_infinity_equal_by_shrinking_bound, Moves.Limits.GammaHalfSquare.bell_area_to_infinity_squared_equal_quarter_pi, Moves.Limits.GammaHalfSquare.gamma_half_squared_equal_pi
-- Example (setting: the bell e^(−u²)): its area out to infinity, squared, is π/4, so Γ(1/2)² = π.
example := Moves.Limits.GammaHalfSquare.gamma_half_squared_equal_pi (α := Moves.Fraction)

-- move: yield cross moment bound by completed square | query | candidate | Moves.Limits.GammaHalfSteps.yield_cross_moment_bound_by_completed_square
-- Example (recipe, the bell: f = 1, g = u, weight e^(−u²), λ = 1, out to the end 1): 2·A₁ ≤ A₀ + A₂, the area under
-- e^(−u²)·(1 − u)² never below 0.
example := Moves.Limits.GammaHalfSteps.midpoint_at_end (α := Moves.Fraction) 0 1 0

-- move: yield area to infinity within dominating area to infinity | query | candidate | Moves.Limits.WatsonError.yield_area_to_infinity_within_dominating_area_to_infinity
-- Example (setting: the remainder of Watson's lemma, held by the error curve K·t^(λ+N−1)·e^(−xt)): its area out to
-- infinity lies between minus and plus K·x^(−(λ+N))·Γ(λ+N), rung 7 of the Lee–Yang bound ladder.
example (W : Moves.Limits.WatsonError.LaplaceExpansionSetting Moves.Fraction)
    (F : Moves.Limits.WatsonError.HalfLineCurve Moves.Fraction) (hF : W.Hugs F) :=
  Moves.Limits.WatsonError.yield_area_to_infinity_within_dominating_area_to_infinity
    (Moves.Limits.WatsonError.LaplaceExpansionSetting.remainder hF)

-- move: yield aggregate zero by undoing permutation | query | candidate | Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation, Moves.LevelSets.aggregate_self_compose_zero_forces_zero_of_slopes_pos
-- Example (recipe, a sign-reversing permutation on dial 0): 1, 2, −1, −2 with x ↦ −x, which swaps the two halves of
-- the list: the total is 0.
example : (chain 0 ([1, 2, -1, -2].map fun x : Moves.Fraction => x)).aggregate = 0 :=
  Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation 0 [1, 2, -1, -2] (fun x => -x)
    (List.perm_append_comm (l₁ := [(-1 : Moves.Fraction), -2]) (l₂ := [1, 2])) (fun x => x)
    (fun x _ => by rw [CircleOp.circK_weight_zero]; constructive_ring)
    (fun h => by rw [CircleOp.circK_weight_zero] at h; constructive_linarith)
-- Example (recipe, undo pairs on dial 1 with slopes above zero): 1 and −1/2 undo each other, 1 − 1/2 − 1/2 = 0,
-- with slopes 2 and 1/2; the reshuffle x ↦ 1/2 − x swaps them, so they compose to 0.
example : (chain 1 ([1, -1 / 2].map fun x : Moves.Fraction => x)).aggregate = 0 :=
  Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation 1 [1, -1 / 2] (fun x => 1 / 2 - x)
    (by decide +kernel) (fun x => x)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · decide +kernel
      · rw [List.mem_singleton.mp hx]; decide +kernel)
    (Moves.LevelSets.aggregate_self_compose_zero_forces_zero_of_slopes_pos 1 _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · decide +kernel
      · rw [List.mem_singleton.mp hx]; decide +kernel))

-- move: yield layer aggregate of steps equal dial power times iterated sum | query | candidate | Moves.Layers.yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, def:Moves.Layers.iteratedSum
example (k : Int) (u v : Bool → Int) : (Moves.Layers.layerAggregatesOfSteps k [u, v]).face false true = k * (u false * v true) := by
  refine (Moves.Layers.yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum k [u, v] false [true]).trans ?_
  show k ^ (0 + 1) * ((0 + v false * 0) + u false * (0 + v true * 1)) = _
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; constructive_ring

-- move: yield opposite faces and step corners equal product of lengths | query | candidate | Moves.Layers.yield_opposite_faces_and_step_corners_equal_product_of_lengths, def:Moves.Layers.fillsRectangle
example (k : Int) (l : List (Bool → Int)) : (Moves.Layers.layerAggregatesOfSteps k l).face false true
    + (Moves.Layers.layerAggregatesOfSteps k l).face true false + k * (chain 0 (l.map fun v => v false * v true)).aggregate
    = k * ((Moves.Layers.layerAggregatesOfSteps k l).length false * (Moves.Layers.layerAggregatesOfSteps k l).length true) :=
  Moves.Layers.yield_opposite_faces_and_step_corners_equal_product_of_lengths k l false true

-- move: yield commutator of layer aggregates equal cross product of lengths | query | candidate | Moves.Layers.yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths, def:Moves.Layers.LayerAggregates.twiceSignedArea
example (k : Int) (a b : Moves.Layers.LayerAggregates Int Bool) :
    (Moves.Layers.LayerAggregates.compose k a b).face false true - (Moves.Layers.LayerAggregates.compose k b a).face false true
      = k * cross (a.length false, a.length true) (b.length false, b.length true) :=
  Moves.Layers.yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths k a b false true

-- move: yield corner sum within widest step times total rise | query | candidate | Moves.Layers.yield_corner_sum_within_widest_step_times_total_rise, def:Moves.Layers.IsTotalRise
-- Stairs up the line y = 2x with no step wider than 1: the corners fit in a box 1 wide and as tall as the line's rise.
example (c x : Nat → Rat) (m : Nat) (hx : ∀ t, t < m → x (t + 1) - x t ≤ 1) (up : ∀ t, t < m → 2 * x t ≤ 2 * x (t + 1))
    (hc : ∀ t, t < m → -((x (t + 1) - x t) * (2 * x (t + 1) - 2 * x t)) ≤ c t ∧ c t ≤ (x (t + 1) - x t) * (2 * x (t + 1) - 2 * x t)) :
    -(1 * (2 * x m - 2 * x 0)) ≤ CircleOp.E.rsum c m ∧ CircleOp.E.rsum c m ≤ 1 * (2 * x m - 2 * x 0) :=
  Moves.Layers.yield_corner_sum_within_widest_step_times_total_rise (V := fun t => 2 * x t) hx up hc

-- move: yield layer aggregates equal composition of layer aggregates split at point | query | candidate | Moves.Layers.Curve.yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point, def:Moves.Layers.Curve.layerAggregates
example (C : Moves.Layers.Curve Bool (0 : Moves.Fraction) 2) (h1 : (0 : Moves.Fraction) ≤ 1) (h2 : (1 : Moves.Fraction) ≤ 2) :
    C.layerAggregates = Moves.Layers.LayerAggregates.compose 1 (C.part OrderedFieldFacts.le_refl h1 h2).layerAggregates (C.part h1 h2 OrderedFieldFacts.le_refl).layerAggregates :=
  Moves.Layers.Curve.yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point C h1 h2

end Moves.Examples
