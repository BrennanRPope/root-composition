# RCL moves against Lean and Mathlib

**What this is.** A check of every move and candidate in Root Composition Language (the 90 entries in the move
register, `Lean_9_2_5__MoveExamples.lean`) against what Lean core and Mathlib already have. For each one: the closest
built-in, a mark (**duplicate**: the same fact, already a lemma; **wrapper**: a thin layer over a built-in; **says
more**: uses the operation, its k, or a picture Mathlib lacks) and a suggestion. Nothing is deleted or renamed here;
every change waits for Brennan's yes. Status: first pass, Dec 12, 2026. Parent:
[9.2.5 Proof moves](../topics/9__reviews/9_2_5__proof-moves/README.md); review list:
[MOVES-REVIEW.md](MOVES-REVIEW.md).

*Dec 11, 2026, about 10:00 PM CT.* Brennan, on a call, on apply ("plugging in a value ... f of x"): "this just doesn't
seem very useful ... I don't see why we would have a function like that"; "I hope that our other stuff's not like
that, where it's just completely duplicating what's already in Lean." Offered this check, he said "Yes."

## The result

Of 90 entries, **30 are duplicates** of a Lean or Mathlib lemma, **38 are thin wrappers** and
**22 say more**. Together, 68 of 90 don't carry anything Mathlib lacks.

The duplicates and wrappers fall into four families:

1. **Group rules** (collapse, regroup, flatten, compose rules, is undo, climb, stretch climb, shrink, swap middle):
   once the operation is given a commutative-monoid instance and the lift is a monoid hom, Mathlib supplies all of
   them (`mul_one`, `mul_assoc`, `pow_add`, `map_pow`, `map_inv`). Suggestion: make the instance, keep lift, swap and
   stretch compose as the moves that say what is ours, and cite the rest.
2. **List plumbing** (map, fold, fuse, zip, guard, filter, scan, unnest, cut, unroll): these are `List.prod`,
   `map_list_prod`, `List.prod_append` and their neighbours. Suggestion: one veneer page that cites them, no moves.
3. **Projections and application** (apply, read, stretch, turn, slide, solve, decline): apply is function
   application, read and stretch are field access. Suggestion: drop apply as a move; keep read and stretch as names,
   not moves; fold solve and decline into defer.
4. **Known theorems used as steps** (most proof-golf yields: fits, shared hole, minimum witness, diagonal, prime
   divides combination count, bases ordered like powers, discriminant, descent, triangle, link factor, lone step,
   fills, off seam, root of zero, climb as power): Mathlib has each one under a standard name. Proof golf re-proves
   known theorems on purpose, so those pages stay; the question is only whether such a step is a *move*.
   Suggestion: a rule that a move must use the operation (its k), or a picture Mathlib lacks; a known lemma used as a
   step is cited by its Mathlib name, not registered as a move.

What says more is mostly the operation itself (lift, swap, stretch compose, absorb, the wall, view as scaled,
defer's no-junk answer) and the turn-counting family (morph, push, blend, yield turns add, yield zero count by leash,
yield near octant, yield within 45), which Mathlib has no discrete form of.

Three promoted moves are duplicates or wrappers (yield minimum witness, yield diagonal missing row witness, yield
period divides size). Promotions are hard to back out, so each waits on his call.

## Duplicates (30)

| Move | Closest built-in | Suggestion |
|---|---|---|
| apply | function application (`f x`) | Drop as a move (Brennan's example). Keep the fact `compose_apply` (a ∘ b is a's line read at b) under compose rules: that fact says more. |
| collapse | `Function.id_comp`, `AffineMap.id_comp`, `mul_one` | Drop; cite the built-in. |
| regroup | `Function.comp_assoc`, `AffineMap.comp_assoc`, `mul_assoc` | Drop; cite the built-in. |
| flatten | `pow_add`, `Function.iterate_add` | Drop; cite the built-in. |
| split | `Complex.normSq_mul` (squared sizes multiply) | Drop; cite the built-in. |
| map | `map_list_prod`, `MonoidHom.map_list_prod` | Drop; one veneer citing the list lemmas. |
| fold | `List.foldr`, `List.prod` | Keep `chain` as the name; drop fold as a move. |
| fuse | `List.prod_map`, `map_list_prod` | Drop. |
| zip | `List.zipWith` | Drop. |
| guard | `Submonoid.list_prod_mem` (a property closed under the operation holds for the whole product) | Drop; cite the built-in. |
| unnest | `List.prod_flatten` (`List.prod_join`) | Drop. |
| cut | `List.prod_append`, `List.take_append_drop` | Drop. |
| unroll | `Function.iterate_add` | Drop. |
| view as mirrored | `Module.reflection` and its `reflection_reflection` (Mathlib's reflection in a hyperplane) | Keep the name as the RCL step, with Mathlib's reflection named in its doc comment; don't promote. |
| yield part bound | `le_add_of_nonneg_right` (x² ≤ x² + y²) | Drop; cite. |
| yield bound by discriminant | `discrim_le_zero` | Drop; cite. |
| descent | `WellFounded.induction`, `Nat.strong_induction_on` | Drop; cite. |
| yield root of zero | `List.prod_eq_zero_iff`, `Polynomial.eval` of a product | Drop; cite. |
| yield bound by triangle | `norm_add_le`, `inner_le_norm_mul_norm` | Drop; cite (the repo's own triangle and Cauchy–Schwarz proofs stay as proof golf). |
| yield link factor | `List.dvd_prod`, `Finset.dvd_prod_of_mem` | Drop; cite. |
| yield off seam | `Nat.ModEq`, the `omega` tactic | Drop; cite. |
| yield minimum witness | `Nat.find`, `Nat.find_min` | Keep the name as the RCL step, citing Nat.find; already promoted, so dropping needs his yes. |
| yield climb as power | `add_pow_char` (the Frobenius), `ZMod.pow_card` | Drop; cite. |
| yield prime divides combination count | `Nat.Prime.dvd_choose_self` | Drop; cite. |
| yield lone step witness | `Nat.chineseRemainder` | Drop; cite. |
| yield fills | `List.Subperm.perm_of_length_le`, `Finset.eq_of_subset_of_card_le` | Drop; cite. |
| yield diagonal missing row witness | `Function.cantor_surjective` | Keep the name as the RCL step, citing Cantor's lemma; promoted, so dropping needs his yes. |
| yield fits | `List.Nodup.length_le_of_subset`, `Finset.card_le_card` | Drop; cite. |
| yield shared hole witness pair | `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` (pigeonhole) | Drop; cite. |
| yield bases ordered like powers | `pow_le_pow_iff_left` | Drop; cite. |

## Thin wrappers (38)

| Move | Closest built-in | Suggestion |
|---|---|---|
| read | a structure field (`Prod.snd`), or an affine map evaluated at 0 | Keep as a name for the intercept, not as a move. The rename to view as intercept is on hold. |
| stretch | a structure field (`Prod.fst`), `AffineMap.linear` | Keep as a name for the slope, not as a move. |
| swap_middle | `mul_mul_mul_comm`, the `ac_rfl` tactic | Fold into swap, or let `ac_rfl` do it. |
| compose rules | `mul_assoc`, `mul_comm`, `mul_one` (once the operation is a `CommMonoid`) | Fold: give the operation a commutative-monoid instance and these come free. |
| is undo | `mul_eq_one_iff`, `map_eq_one_iff` for an injective hom | Fold into the monoid instance. |
| turn | right multiplication `(· * c)`, `Function.swap` | Keep only as axiom 6's name; as a move it is the operation with the arguments flipped. |
| climb | `Monoid.npow`, `Function.iterate` (`f^[n]`); `lift_climb` is `map_pow` | Keep the climb as the name of the power; fold `lift_climb` into `map_pow`. |
| stretch_climb | `map_pow` | Fold into the monoid hom. |
| shrink | `map_inv`, `Units.mul_inv` | Fold into the monoid hom. |
| solve | solving m·x + b = c: `eq_div_iff`, `AffineEquiv` | Fold into defer, which says more (no junk value at the wall). |
| test after | `Function.Injective.eq_iff`, `congrArg` | Fold into by_lift. |
| circ_ac (tactic) | `ac_rfl`, `ring` | Keep as automation; don't count tactics as moves. |
| by_lines (tactic) | `simp only [map_mul, map_pow]` then `ac_rfl` | Keep as automation. |
| by_slopes (tactic) | `simp` with the hom lemmas | Keep as automation. |
| by_numbers (tactic) | `ring`, `decide`, `norm_num` | Keep as automation. |
| moves_normalize (tactic) | `simp only` with a lemma set | Keep as automation. |
| set the stretch aside | `positivity`, `gcongr`, `mul_pos` | Keep as automation at most; drop as a move. |
| yield bound by join | `Finset.prod_le_prod` | Fold: it is a product bound on the slopes. |
| bend | `Complex.cos_two_mul`, squaring a complex number | Fold into split or cite. |
| is end peaked | `ConvexOn.le_max_of_mem_Icc` (a convex function peaks at an end) | Keep only if the discrete slope test earns it; otherwise cite. |
| yield bound by end | `ConvexOn.le_max_of_mem_Icc` | Same as is end peaked. |
| GROUP BY | `Finset.prod_one_add`, `Multiset.esymm` (a product of 1 + x expands into layers) | Keep only for the k^(size − 1) bookkeeping; otherwise cite. |
| filter | `List.filter` with `List.prod` | Fold into guard. |
| yield chance range | `unitInterval` closure (a ∘ b = a + b − ab stays in [0, 1]) | Keep as the dial −1 reading of chances, if wanted; the bound itself is Mathlib's. |
| scan | `List.scanl` | Fold into guard. |
| is on wall | `List.prod_eq_zero_iff` on the slopes | Fold: a chain hits the wall exactly when one slope is 0. |
| yield range | `mul_le_mul`, `add_le_add`, the `gcongr` tactic | Fold into gcongr. |
| halve | `pow_mul` | Fold. |
| decline | `Option` (`some`, `none`) | Fold into defer. |
| slide | `compose_apply` rearranged | Fold into compose_apply. |
| unwrap | `toIcoMod` (the short way round on a circle) | Cite; keep only if the helix picture is used. |
| yield bound by hull | `Finset.sum_le_sum` with `Finset.mul_sum` | Fold. |
| yield crossing | `Nat.find`; `intermediate_value_Icc` for continuous curves | Fold into yield minimum witness. |
| differentiate | `Polynomial.derivative`, `Polynomial.taylor` | Cite. |
| yield bound by line | `ConvexOn.map_sum_le` (Jensen) with an affine floor | Fold into yield bound by hull. |
| yield period divides size | `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`, `Function.minimalPeriod` lemmas | Keep; promoted, so changing it needs his yes. Cite the orbit lemma in its doc comment. |
| yield above tangent | `one_add_mul_le_pow` (Bernoulli) | Cite Bernoulli; keep only as the tangent-line picture. |
| yield alternating tail between zero and first term | `Antitone.alternating_series_le_tendsto` and neighbours (the infinite form) | Keep while Lee–Yang needs the finite form over fractions; cite. |

## Says more (22)

| Move | Closest built-in | Why it stays |
|---|---|---|
| lift | `AffineMap` (a map x ↦ m·x + b) | Keep. The map a ↦ the line y = (1 + k·a)x + a is the operation's own content; Mathlib has affine maps but not this embedding. |
| swap | `mul_comm` (once the operation is a commutative monoid) | Keep. Affine maps don't commute in general; that the lines of one dial do is ours. |
| by_lift | `Function.Injective.eq_iff` | Keep. The general fact is Mathlib's; that this lift is injective on every dial, 0 included, is ours. |
| absorb | `Function.const_comp` | Keep: the wall (slope 0 at −1/k) is the operation's own. |
| stretch_compose | `map_mul` for a monoid hom | Keep: 1 + k(a ∘ b) = (1 + k·a)(1 + k·b) is the classic weighted lift, with the k. |
| no_twist | none found | Keep. |
| carry (tactic) | none found | Keep: carrying along a path of dials is ours. |
| is unimodal | none found (Mathlib has `MonotoneOn`, `AntitoneOn` but no one-hump test) | Keep. |
| yield bound by peak | none found | Keep, paired with is unimodal. |
| swap across | none found | Keep: f after g is g after f shifted by their cross product. |
| is commuting | `Commute` (generic, no test) | Keep: two lines commute exactly when their cross product is 0. |
| yield wall fixed | `Function.IsFixedPt` (generic) | Keep: every line of dial k fixes −1/k. |
| defer | none (Mathlib divides with the junk value x / 0 = 0) | Keep: answers as pairs, with no case at the wall and no junk value. |
| view as scaled | none found | Keep: scaling the values and the dial together is the operation's own symmetry. |
| morph | none found (Mathlib has no discrete turn count) | Keep. |
| push | none found | Keep: z ↦ zᵐ multiplies the turn count by m. |
| yield within 45 | none found | Keep. |
| yield near octant | none found | Keep. |
| blend | none found | Keep. |
| yield no turns | none found (trivial: a curve standing still turns 0 times) | Keep, but it is a one-liner. |
| yield turns add | none found (no discrete winding number in Mathlib) | Keep. |
| yield zero count by leash | none found (Rouché's theorem is not in Mathlib as far as I know) | Keep. |

## Assumptions

- The Mathlib names come from memory of Mathlib as of mid-2026 and were not checked with `#check` in this pass (the
  repo's Mathlib build is not set up in this session). A name may have moved; the fact it names exists.
- "Closest built-in" means the lemma a Mathlib user would reach for, not always a word-for-word match: Mathlib's
  version is often more general (any monoid, any field), and ours is over fractions.
- The six tactics are automation, not claims; they are counted as wrappers but suggested to stay as automation.
- The marks are a judgment, made from each move's statement, not its proof.

## Known vs new

Nothing on this page is new mathematics. The marks are ours.
