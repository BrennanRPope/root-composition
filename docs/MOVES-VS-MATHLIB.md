# RCL moves against Lean and Mathlib

**What this is.** A check of every move and candidate in Root Composition Language (the 90 entries in the move
register, `Lean_9_2_5__MoveExamples.lean`) against Lean core and Mathlib. For each: the closest built-in, checked by
name in the source, a mark (**duplicate**: the same fact, already a lemma; **wrapper**: a thin layer over a built-in;
**says more**: uses the operation, its dial k, or a picture Mathlib lacks) and, for duplicates and wrappers, a
proposal: **keep as veneer** or **drop**. Then groups of specific moves that could merge into one general move.
Nothing is dropped, renamed or merged here; each waits for Brennan's word. Status: proposals, Dec 12, 2026; brought up to date Dec 14, 2026 (79 moves, [below](#brought-up-to-date-dec-14-2026)). Parent:
[9.2.5 Proof moves](../topics/9__reviews/9_2_5__proof-moves/README.md); review list: [MOVES-REVIEW.md](MOVES-REVIEW.md).

*Dec 11, 2026, about 10:00 to 10:08 PM CT, on a call (relayed).* On apply: "this just doesn't seem very useful ... I
hope that our other stuff's not like that, where it's just completely duplicating what's already in Lean." On the rule:
"I think we need to draw the lines ... the names of the moves [in Mathlib] are actually better than the ones we've
picked." Then: "I think we're creating a language here ... I'm not trying to reinvent. I might have some very thin
veneers, and that might be okay. But at the same time, I don't wanna create like that one about apply, that was not a
better name." And on shape: "I would like to try to make sure we're doing a good job making a function that will be
useful, where the name makes sense, but the parameters are a little bit more open."

## The result

Of 90 entries, **30 are duplicates** and **38 are thin wrappers** of a Lean or Mathlib
built-in; **22 say more**. Of the 68 duplicates and wrappers, the proposal is to **drop
43** (our name is no better than Mathlib's) and **keep 25 as veneers** (the name fits the
RCL family and reads better; its doc comment names the Mathlib lemma it wraps). Seven groups of specific moves could
merge into general moves with open parameters (below).

**Done (Dec 12, 2026, his word: "Drop those that you choose"; then "You might need to rework the proofs already built
in our moves").** 39 moves are dropped from the register. Four marked drop are kept after all, because each sits in an
open merge proposal below and dropping it would settle that merge without him: yield composition monotone in both inputs (proposal 4), is end peaked
and yield bound by end (proposals 2 and 3), and yield crossing (proposal 6). The register now holds 51 moves.

**Settled (Dec 12 to 13, 2026, his review, one proposal at a time).** Proposal 1 merged ("Merge them") as **yield
weighted average on same side of line**; proposals 2 and 3 merged as **is unimodal** (peak or valley setting) and
**yield bound by unimodal maximum**; proposal 4 not merged ("Keep both as they are"; the two do different things:
one is monotonicity, the other keeps [0, 1] on dial −1), and yield range was renamed **yield composition monotone in
both inputs**, a veneer over `gcongr`; proposal 5 not merged ("Keep them apart"); proposal 6: yield crossing kept as
its own move, renamed **yield zero crossing witness** and rebuilt on yield minimum witness ("Keep it, renamed");
proposal 7: kept for powers only until a second curve uses it ("Keep it for powers"). Also merged: yield equal by
shared point at every step into **yield equal by close points at every step**, as its gap-zero setting. The register
holds 48 moves after the review.
Core Lean has no Mathlib, so a dropped move's lemma stays in the library as an ordinary lemma, marked "Not an RCL
move" with Mathlib's name in its doc comment. Lemmas that carried a `yield_` or `is_` name (the names RCL keeps for
moves) were renamed to plain descriptive names: `yield_fits` is gone (core Lean's `List.Nodup.length_le_of_subset`
does it), and `yield_part_bound` → `sq_le_of_add_sq_eq`, `yield_part_bound_size` → `fst_sq_le_size2`,
`yield_root_of_zero` → `root_of_P_eq_zero`, `yield_link_factor` → `link_stretch_dvd_chain_stretch`, `yield_off_seam` →
`not_dvd_of_dvd_succ`, `yield_lone_step_witness` → `exists_modEq_one_zero_of_coprime`, `yield_fills` →
`perm_of_nodup_subset_of_length_le`, `yield_bases_ordered_like_powers` → `le_of_pow_succ_le_pow_succ`,
`yield_bound_by_join` → `chain_bound_by_links` (and `_below`), `is_undo` → `circK_eq_zero_iff_lift_comp_eq_id`. Seven
proofs written in moves changed, so no step calls a dropped move: pigeonhole and Euler's theorem (now core Lean's
`List.Nodup.length_le_of_subset`), and the Chinese remainder theorem, infinitely many primes, Young's inequality,
Gauss–Lucas and Cauchy–Schwarz in the plane (now the renamed ordinary lemmas). Lemmas with plain math names
(`size2_cmul`, `stretch_climb`, `regroup`, `iter_add` and the like) kept their names; proofs and the kept yield_equal_chains_by_equal_affine_maps
tactic still call them as ordinary lemmas, as a Mathlib proof would call `Complex.normSq_mul` or `map_pow`. The dropped
moves' entries in the table below keep their reasons as the record.

**The instance.** The operation already has its commutative-monoid instance with the dial, in the Mathlib library:
`Weighted k` (`lean-library-mathlib/FusedAlgebra/Topics/AbstractAlgebra.lean`, `Weighted.instCommMonoid`; for k = 1 it
is Mathlib's own `PreQuasiregular`). So collapse, regroup, flatten, compose rules and the like are Mathlib's
`mul_one`, `mul_assoc`, `pow_add` on `Weighted k`. Built (Dec 12, 2026; `lake build` and the axiom check pass): the
slope and the lift as Mathlib `MonoidHom`s there, `Weighted.slopeHom : Weighted k →* R` (x ↦ 1 + k·x, from
`one_add_mul_wAdd`) and `Weighted.liftHom : Weighted k →* (R →ᵃ[R] R)` (x ↦ the line `Weighted.line` with slope 1 +
k·x and intercept x; the `Monoid` on affine maps is composition, `FunLike.compMonoid`), with `liftHom_linear` (the
lift's linear part is multiplication by the slope) and `liftHom_injective`. So stretch compose, stretch climb and lift
compose are `map_mul` and `map_pow`; shrink is `map_inv` where `Weighted k` is a group
(`Weighted.commGroupOfPowEqZero`).

**How the names were checked.** Every Lean or Mathlib name on this page was found by name in the source: Mathlib
`master` of Dec 12, 2026, and Lean core 4.37.0-rc1. Four from the first pass were wrong or out of date and are fixed:
`inner_le_norm_mul_norm` is `real_inner_le_norm`; `pow_le_pow_iff_left` (ordered monoids) is `pow_le_pow_iff_left₀`
for numbers that are not negative; `List.Subperm.perm_of_length_le` does not exist (replaced by
`Finset.eq_of_subset_of_card_le`); `List.prod_join` is now `List.prod_flatten`. Names marked "(core Lean)" are in Lean
itself.

**Added since (Dec 13, 2026).** Brennan: "we got rid of a lot of the functions that were thin veneers, but I think we
should consider wrapping some of the lean functions so our language is consistent". Six thin veneers over the Lean
facts the proof language calls most, chosen by a use count and approved by him one at a time, each with its
settings: yield product keeps sign above zero, yield product monotone in one input, yield weak bound from strict
bound, view as power with one factor split off, yield equal one from product with inverse, yield inverse keeps sign
above zero. All are wrappers by this page's marks, kept on the veneer rule; the Lean and Mathlib names each covers
are on [9.2.5.5 Lean wrappers](../topics/9__reviews/9_2_5__proof-moves/9_2_5_5__lean-wrappers/README.md).

## Brought up to date (Dec 14, 2026)

*Dec 14, 2026, on a call (relayed):* "Yeah, I feel like that's a little out of date, so we should probably just uh,
check the what we've added since then." Then: "And taken away for that matter." So this section checks every move and
field added to the register since the Dec 11 check, by the same marks, and lists what has left. Nothing is dropped,
renamed or merged by this section; every proposal waits for Brennan's word.

**The short version.** The register holds **79 moves** now (90 on Dec 11). **41** were already checked on Dec 11, most
of them under new names now (merged or renamed in his reviews and today's naming pass; the map is below). **38 are
new.** Of the new ones, **6 are wrappers** (the Lean veneers he approved on Dec 13, over core Lean's fraction lemmas),
**28 are the same fact as a Mathlib lemma but stated on our own numbers** and **4 say more**. Seven new structures
carry fields; one of them, the corner height of `RisingFalling`, replaced a move.

**Correction (Dec 14, 2026, same evening).** The first version of this section marked the 28 as duplicates (24) and
wrappers (4) and proposed dropping three of them as moves in favour of Mathlib's names: yield log of product equal sum
of logs (`Real.log_mul`), yield exp of log of fraction equal same fraction (`Real.exp_log`) and yield equal nonnegative
numbers by equal positive powers (`pow_left_inj₀`). Brennan caught it (call, relayed): "let's be careful about that
because I thought log of a product, exp of log, and equal numbers from equal powers all had real numbers as
dependencies." Checked: ours do not use real numbers. The log move is stated for fractions x, y > 0 with log the
library's own series on brackets (`Lean_9_2_5_4_31__AreaLog.lean`); exp of log is stated for a fraction t > 0 and
returns a bracket number (`Lean_9_2_5_4_32__ExpOfLog.lean`); equal powers is stated for bracket numbers x, y ≥ 0
(`Lean_9_2_5_4_24__FractionPowers.lean`). It is Mathlib's versions that rest on real numbers: `Real.log_mul` and
`Real.exp_log` are facts about ℝ, and `pow_left_inj₀` needs an ordered type with true equality, which our bracket
numbers (equal up to ≈) are not. So taking Mathlib's name would swap a finite fact for a real-number one, which his
finite rule (axioms resting "on our finite ... work ... as opposed to anything that requires continuous numbers")
rules out. None of the three is a duplicate, and the three drop proposals are **withdrawn**. The same holds for every
limits, areas and Γ move below, so they get their own mark, **our numbers**: the fact Mathlib proves on ℝ, proved here
on bracket numbers, where Mathlib has no version. The Mathlib column names the real-number version, for the doc
comments' "Standard terms" lines, not as a replacement.

Since then every build checks this: no move or field may reach real numbers, directly or through what it uses ([REAL-FREE.md](REAL-FREE.md)). The first run found none.

Why this is different from Dec 11. The limits, areas and Γ moves were built our own way at his ask ("if we can do our
own more efficient derivation it may be worth it"; "Limits also might rely on real numbers"). In this library each
one is the only version, and it is finite all the way down.

### New since Dec 11 (38)

Uses are the register's count of real proofs that call the move.

| Move | Mark | Lean or Mathlib name (checked; for our numbers, Mathlib's real-number version) | Uses | Proposal | Why |
|---|---|---|---|---|---|
| yield product keeps sign above zero | wrapper | `Rat.mul_pos`, `Rat.mul_nonneg` (core Lean); Mathlib `mul_pos` | 155 | keep as veneer | Approved by him Dec 13. |
| yield product monotone in one input | wrapper | `Rat.mul_le_mul_of_nonneg_left`, `_right` (core Lean); Mathlib `mul_le_mul_of_nonneg_left` | 141 | keep as veneer | Approved by him Dec 13. |
| yield weak bound from strict bound | wrapper | `Rat.le_of_lt` (core Lean); `le_of_lt` | 54 | keep as veneer | Approved by him Dec 13. |
| view as power with one factor split off | wrapper | `Rat.pow_succ` (core Lean); `pow_succ` | 45 | keep as veneer | Approved by him Dec 13. |
| yield equal one from product with inverse | wrapper | `Rat.inv_mul_cancel`, `Rat.mul_inv_cancel` (core Lean) | 54 | keep as veneer | Approved by him Dec 13. |
| yield inverse keeps sign above zero | wrapper | `Rat.inv_pos` (core Lean); Mathlib `inv_pos`, `inv_nonneg` | 55 | keep as veneer | Approved by him Dec 13. |
| yield equal by close points at every step | our numbers | `eq_of_forall_dist_le` (on ℝ) | 79 | keep | The equality test for our bracket numbers; Mathlib's real numbers get it from their construction. |
| yield upper bound of limit by every lower bracket end | our numbers | `le_of_tendsto` | 19 | **merged** Dec 14 into yield bound of limit by every bracket end (side `below`) | A limit keeps a bound. |
| yield lower bound of limit by every upper bracket end | our numbers | `ge_of_tendsto` | 20 | **merged** Dec 14 into yield bound of limit by every bracket end (side `above`) | The same action from the other side (upper or lower as a setting), as is unimodal took peak and valley. |
| yield lower bound by reverse triangle | our numbers | `abs_norm_sub_norm_le`, `norm_sub_norm_le` | 0 | keep | Built at his word ("Do the reverse triangle"); pairs with the triangle move kept as a veneer on Dec 12. |
| yield equal area and sum of areas split at point | our numbers | `intervalIntegral.integral_add_adjacent_intervals` | 12 | keep | Only version in core Lean; Mathlib's name is long. |
| yield area monotone in curve | our numbers | `intervalIntegral.integral_mono_on` | 6 | keep | Same. |
| yield area equal by antiderivative | our numbers | `intervalIntegral.integral_eq_sub_of_hasDerivAt` | 10 | keep | The fundamental theorem of calculus; Mathlib's name reads worse. |
| yield area to infinity equal by shrinking bound | our numbers | `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` | 7 | keep | Same. |
| yield area to end within tail bound of area to infinity | our numbers | `MeasureTheory.intervalIntegral_tendsto_integral_Ioi` | 5 | keep | Mathlib states the limit; ours states the error bound. |
| yield equal area of sum and sum of areas | our numbers | `intervalIntegral.integral_add` | 1 | keep | Same as split at point. |
| yield equal area of scaled curve and scaled area | our numbers | `intervalIntegral.integral_const_mul` | 1 | keep | Same. |
| yield equal area of number curve and box heights by pointwise equal heights | our numbers | `intervalIntegral.integral_congr` | 3 | keep | Same. |
| yield area under reciprocal equal log rise | our numbers | `integral_inv_of_pos` | 2 | keep | The geometric reading of log he asked for ("The more geometric proofs, the better"). |
| yield equal area under reciprocal by scaling both ends | our numbers | `intervalIntegral.integral_comp_mul_left` | 1 | keep | The picture behind log of a product. |
| yield log of product equal sum of logs | our numbers | `Real.log_mul` | 2 | keep | Stated on fractions and our series log; Mathlib's is about ℝ (drop withdrawn, see the correction above). |
| yield exp of log of fraction equal same fraction | our numbers | `Real.exp_log` | 1 | keep | Stated on a fraction and our exp; Mathlib's is about ℝ (drop withdrawn). |
| yield log rise between inner and outer box areas | our numbers | `Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos` | 4 | keep | Kept as a shortcut in round 2; one step where Mathlib needs two. |
| yield equal nonnegative numbers by equal positive powers | our numbers | `pow_left_inj₀` | 2 | keep | Stated on bracket numbers, equal up to ≈; Mathlib's needs true equality (drop withdrawn). |
| yield equal area by substitution | our numbers | `intervalIntegral.integral_comp_mul_deriv` | 3 | keep | Change of variables. |
| yield area by parts | our numbers | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` | 1 | keep | Integration by parts; Mathlib's name reads worse. |
| yield equal iterated areas by swapping order | our numbers | `MeasureTheory.integral_integral_swap` | 2 | keep | Fubini's theorem, which the Γ(1/2)² = π proof needed. |
| yield close antiderivative of product | our numbers | `HasDerivAt.mul` | 4 | keep | The product rule, stated with an error bound rather than a limit. |
| yield close antiderivative along rising curve | our numbers | `HasDerivAt.comp` | 3 | keep | The chain rule, same. |
| yield area of box heights monotone in heights | our numbers | `intervalIntegral.integral_mono_on`; our own yield area monotone in curve | 2 | **merged** Dec 14, its box-heights setting | The same action on box heights; its doc comment already says so. |
| yield equal area by power substitution | our numbers | `MeasureTheory.integral_comp_rpow_Ioi` | 2 | **merged** Dec 14, its rising-falling power-map setting | The substitution t = u^q is one setting of substitution. |
| yield area equal scaled area by scaled antiderivative rises | our numbers | `intervalIntegral.integral_eq_sub_of_hasDerivAt`, used twice | 1 | keep for now | Checks a substitution when both antiderivatives are known; belongs to the substitution family. |
| yield square of area to infinity equal by shrinking bound | our numbers | `Filter.Tendsto.pow` (the limit of a square) | 3 | split (Dec 14: two jobs, see below) | Now the chain of yield limit of squares equal square of limit (Mathlib `Filter.Tendsto.pow`) and the area move. |
| yield equal area of box heights by squeeze | our numbers | `tendsto_of_tendsto_of_tendsto_of_le_of_le` (squeeze) | 0 | keep | Kept in round 2. |
| yield lower box sum at most upper box sum | says more | none found (Mathlib has no lower and upper box sums) | 4 | keep | |
| yield number curve area between lower and upper box sums | says more | none found | 2 | keep | Mathlib's integral is not built from box sums. |
| yield area of rising falling equal by antiderivative | says more | none found | 6 | **merged** Dec 14, its rising-falling setting | A rising curve times a falling curve, sandwiched; the same action as the antiderivative move on a special shape. |
| yield successive cross product sum at most twice end product | says more | nearest `Finset.sum_range_by_parts` | 1 | keep | The swept area of a rising and a falling sequence; Mathlib has the identity, not this bound. |

Proposed: no drops; 5 merges (the four pairs from the Γ(1/2)² pages, already flagged as merge candidates, and the two
limit bounds), held until Brennan says. The rest kept.

**Done (Dec 14, 2026).** Brennan: "I think those are good", "As long as they're maintaining their single
responsibility", "Just having different parameters". Each pair was checked first for one action with different
parameters. Four passed and are merged, the old names kept as named settings and named in the doc comments: the two
limit bounds into **yield bound of limit by every bracket end** (the side, `LineSide` above or below, is the
parameter); box heights into **yield area monotone in curve**; the rising-falling power map into **yield equal area
by substitution**; rising falling into **yield area equal by antiderivative** (the object is the parameter in the last
three, as for the fraction-curve settings in round 2). One stays apart: **yield square of area to infinity equal by
shrinking bound** does two jobs (it squares a limit and finds the limit), so folding it into the area move would give
that move two jobs. Its single-purpose form is now built: the candidate **yield limit of squares equal square of
limit** (Mathlib's `Filter.Tendsto.pow`, on our brackets with no real numbers) does the first job, and the old move is
re-proved as that move followed by the area move, kept as a shortcut (Brennan, Dec 15, 2026: "Keep as shortcut").

### Fields added since Dec 11

His fields rule (Dec 13, 2026): "any ... thing you might want to add as a move, first check to see whether it could be
done as a field." The new structures and their nearest Mathlib names:

| Structure and fields | Added | Nearest Lean or Mathlib (checked) | Mark |
|---|---|---|---|
| `Aff.slope` (was the move stretch) | Dec 14 | `AffineMap.linear` | wrapper (field access); his "Make it a field" |
| `Bracket`: `lo`, `hi`, narrowing | Dec 12 | `NonemptyInterval` (one interval, not a narrowing run); Mathlib builds `Real` from `CauSeq` | says more: our numbers without real numbers |
| `NumberCurve`: `approx`, `slope`, `gap`, `close` | Dec 13 | none (Mathlib uses functions ℝ → ℝ) | says more |
| `OutwardAreas`: `area`, `tail`, `settle` | Dec 13 | `MeasureTheory.IntegrableOn` on `Ioi` | says more: carries its own error bound |
| `BoxHeights`: `height`, `floor`, `ceiling`, `closes` | Dec 14 | none (Mathlib has no lower and upper box sums) | says more |
| `RisingFalling`: `rising`, `falling`, the corner height | Dec 14 | none | says more; the corner height replaced the move yield rising falling area at most corner box |
| `ByPartsCurves`: the curves and rates of a by-parts step | Dec 14 | the hypotheses of `intervalIntegral.integral_mul_deriv_eq_deriv_mul` | says more: bundles them |
| `WellOrderedSizes`: `le`, `lt`, `wf` | Dec 14 | `IsWellOrder`, `WellFoundedLT` | duplicate; open question to him whether descent should read its `wf` field |
| `Piece`: `patch`, `localSection` (the sheaf pattern) | Dec 16 | a section over an open set in `TopCat.Presheaf` (Mathlib's sheaves are over topological spaces and categories, not finite lists) | wrapper of the idea, not of a Mathlib structure: finite, no topology needed |

### The sheaf pattern (Dec 16, 2026)

Brennan's slice-act-glue idea (call, Dec 16, 2026: "slice it apart make some transformation and then put it all back
together"; "I like it" to building it as a sheaf). Six candidates in `Lean_9_2_5_1__LevelSets.lean`, checked by name:

| Candidate | Nearest Lean or Mathlib (checked) | Mark | Proposal |
|---|---|---|---|
| cover by level sets | `Set.preimage f {c}`, `Finset.fiberwise`, `Finset.filter` | wrapper | keep as veneer: the name says what it is for, and it is the cover parameter of the pattern |
| restrict to cover | `TopCat.Presheaf` restriction maps (on open sets) | wrapper | keep as veneer: finite, no topology |
| is agreeing on overlaps | `TopCat.Presheaf.IsCompatible` | wrapper | keep as veneer, same reason |
| glue pieces | the glued section from `TopCat.Sheaf.existsUnique_gluing` | wrapper | keep as veneer, same reason |
| yield glued pieces agree with every piece | `TopCat.Sheaf.existsUnique_gluing` | wrapper | keep as veneer, same reason |
| yield chain of whole equal chain of level set chains | `Finset.sum_fiberwise`, `Finset.prod_fiberwise` (for + and × only) | says more: the operation's big composition on any dial | keep |

### Renamed or merged since Dec 11 (already judged on Dec 11)

These keep their Dec 11 mark. The tables below use a mix of old and new names; this map ties them together.

| Now | Was |
|---|---|
| view as affine map | lift (then view as line) |
| view as composed affine maps | carry, by_slopes |
| view as composition normal form | moves_normalize |
| view as homogeneous coordinates | defer |
| view as directions by removing positive scale factors | set the stretch aside |
| view as reflected | flip, swizzle (then view as mirrored) |
| yield slope of composition equal product of slopes | stretch_compose, stretch_comp |
| yield weighted average on same side of line | yield bound by hull, yield bound by line |
| yield equal chains by equal affine maps | by_lines |
| yield equal numbers by equal affine maps | by_lift |
| yield commutator equal translation by cross product | swap, swap across |
| yield affine maps commute iff cross product is zero | is commuting |
| yield affine map of composition power equal iterated affine map | climb |
| yield composition with absorbing element equal absorbing element | absorb, yield wall fixed |
| yield zero product property of chain | is on wall |
| yield chain equal weighted sum of elementary symmetric polynomials | GROUP BY |
| yield property holds nowhere by descent along well-founded order | descent, descent_pos |
| yield bound by unimodal maximum | yield bound by peak, yield bound by end |
| yield discriminant sign of quadratic | yield bound by discriminant |
| yield squared norm of sum at most square of summed norm bounds | yield bound by triangle |
| yield closeness within turn fraction by squared gap bound | yield within 45 |
| yield octants at most one apart by closeness within eighth turn | yield near octant |
| yield neighbouring interpolation steps within eighth turn | blend |
| yield equal winding numbers by pointwise closeness within quarter turn | morph |
| yield winding number of product equal sum of winding numbers | yield turns add |
| yield winding number of constant loop equal zero | yield no turns |
| yield winding number of loop raised to power equal power times winding number | push |
| yield zero count by pointwise closeness within quarter turn | yield zero count by leash |
| yield zero crossing witness | yield crossing |
| yield collision witness pair | yield shared hole witness pair |
| yield prime divides binomial coefficient | yield prime divides combination count |
| yield probabilistic sum stays in unit interval | yield chance range |
| yield composition monotone in both inputs | yield range |
| yield equal composition power and power mod prime | yield climb as power |

### Taken away since Dec 11

- **Dec 12, 39 drops** (his "Drop those that you choose"): the rows marked **drop** in the table below, except the
  four kept for open merges (yield composition monotone in both inputs, is end peaked, yield bound by end, yield
  crossing). Their lemmas stay as ordinary lemmas under plain names.
- **Dec 13, his review:** read dropped ("Drop read"); is end peaked merged into is unimodal, yield bound by end into
  yield bound by unimodal maximum, yield bound by hull and line into one move, yield equal by shared point at every
  step into close points.
- **Dec 14, review round 2:** turn dropped; no_twist dropped as a move (kept in the docs); yield rising falling area at
  most corner box dropped (now a field); six pairs of area moves merged pairwise; height bounds times width and yield
  area over joined intervals folded in as settings; the older merges in the rename table above.

The full record of every verdict is on [MOVES-REVIEW.md](MOVES-REVIEW.md).

## Duplicates and wrappers: keep as veneer or drop

| Move | Mark | Lean or Mathlib name (checked) | Proposal | Why |
|---|---|---|---|---|
| apply | duplicate | function application `f x`; `AffineMap` coercion | **drop** | His example: plugging a value in is not a better name than application. The fact `compose_apply` (a ∘ b is a's line read at b) stays under lift. |
| collapse | duplicate | `mul_one`, `one_mul` on `Weighted k`; `AffineMap.id_comp` | **drop** | `mul_one` says it as well. |
| regroup | duplicate | `mul_assoc` on `Weighted k`; `AffineMap.comp_assoc`, `Function.comp_assoc` (core Lean) | **drop** | `mul_assoc` says it as well. |
| flatten | duplicate | `pow_add`; `Function.iterate_add` | **drop** | `pow_add` is clearer, and "flatten" clashes with `List.flatten`. |
| split | duplicate | `Complex.normSq_mul` | **drop** | Generic name; Mathlib's says what it is (squared sizes multiply). |
| map | duplicate | `map_list_prod`, `MonoidHom.map_list_prod` | **drop** | Mathlib's name is the standard one. |
| fold | duplicate | `List.prod`, `List.foldr` | **drop** | `chain` stays as the name of the product; fold adds nothing. |
| fuse | duplicate | `List.prod_map`, `map_list_prod` | **drop** | Same as map. |
| zip | duplicate | `List.zipWith` | **drop** | Same name, same thing. |
| guard | duplicate | `Submonoid.list_prod_mem` | **drop** | Generic name; Mathlib's says what holds. |
| unnest | duplicate | `List.prod_flatten` (core Lean) | **drop** | Mathlib's name is clear. |
| cut | duplicate | `List.prod_append` (core Lean), `List.take_append_drop` (core Lean) | **drop** | Mathlib's name is clear. |
| unroll | duplicate | `Function.iterate_add` | **drop** | Mathlib's name is clear. |
| view as reflected | duplicate | `Module.reflection`, `Module.reflection_reflection` | **keep as veneer** | Fits the view-as family and names the settings people know (flip, swizzle); doc comment cites Mathlib's reflection. |
| yield part bound | duplicate | `le_add_of_nonneg_right` | **drop** | Mathlib's name says it. |
| yield bound by discriminant | duplicate | `discrim_le_zero` | **keep as veneer** | Promoted; reads in the yield family and says what it hands back. Cites `discrim_le_zero`. |
| descent | duplicate | `WellFounded.induction`, `Nat.strong_induction_on` | **keep as veneer** | Promoted; "descent" (Fermat's infinite descent) reads better than well-founded induction for this direction. |
| yield root of zero | duplicate | `List.prod_eq_zero_iff` | **drop** | The name is unclear; Mathlib's is not. |
| yield bound by triangle | duplicate | `norm_add_le`, `real_inner_le_norm` | **keep as veneer** | Promoted; the yield family's name for the triangle inequality, squared form over fractions. |
| yield link factor | duplicate | `List.dvd_prod`, `Finset.dvd_prod_of_mem` | **drop** | It is `List.dvd_prod` after the slope; nothing to add. |
| yield off seam | duplicate | `Nat.ModEq`, the `omega` tactic | **drop** | `omega` proves it outright. |
| yield minimum witness | duplicate | `Nat.find`, `Nat.find_min` | **keep as veneer** | Promoted and approved by name; the witness family; cites `Nat.find`. |
| yield equal composition power and power mod prime | duplicate | `add_pow_char`, `ZMod.pow_card` | **keep as veneer** | It reads the climb (the operation's power) as the Frobenius; cites `add_pow_char`. |
| yield prime divides binomial coefficient | duplicate | `Nat.Prime.dvd_choose_self` | **keep as veneer** | Name approved by him; cites Mathlib's. |
| yield lone step witness | duplicate | `Nat.chineseRemainder` | **drop** | Mathlib's Chinese remainder is the name everyone knows. |
| yield fills | duplicate | `Finset.eq_of_subset_of_card_le` | **drop** | Mathlib's name says it. |
| yield diagonal missing row witness | duplicate | `Function.cantor_surjective` | **keep as veneer** | Promoted and approved by name; cites Cantor's lemma. |
| yield fits | duplicate | `List.Nodup.length_le_of_subset` (core Lean), `Finset.card_le_card` | **drop** | Generic name; Mathlib's says it. |
| yield collision witness pair | duplicate | `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` | **keep as veneer** | Mathlib's name is long; ours says pigeonhole in the witness family. |
| yield bases ordered like powers | duplicate | `pow_le_pow_iff_left₀` | **drop** | Added tonight; Mathlib's name is clear. |
| read | wrapper | field access (`Aff.b`); an affine map at 0 | **keep as veneer** | As **view as intercept** (his earlier wording): the intercept has no Mathlib name of its own. Dec 13, 2026: **dropped** in his review ("Drop read"); proofs read `.b`. |
| stretch | wrapper | field access (`Aff.m`); `AffineMap.linear` | **keep as veneer** | The slope is central to the operation; `AffineMap.linear` reads worse. Dec 14, 2026: now the field `Aff.slope` itself, not a move (Brennan: "Make it a field"). |
| swap_middle | wrapper | `mul_mul_mul_comm` | **drop** | Mathlib's lemma does it. |
| compose rules | wrapper | `mul_assoc`, `mul_comm`, `mul_one` on `Weighted k` | **drop** | The instance gives them. |
| is undo | wrapper | `mul_eq_one_iff`, `map_eq_one_iff` | **drop** | The instance and the hom give it. |
| turn | wrapper | right multiplication `(· * c)` | **keep as veneer** | Axiom 6's own name. Dec 14, 2026: **dropped** in review round 2; its proofs use composition directly. |
| climb | wrapper | `Monoid.npow` on `Weighted k`; `Function.iterate` | **keep as veneer** | The helix picture of the power; doc comment cites `npow`. |
| stretch_climb | wrapper | `map_pow` | **drop** | The slope hom gives it. |
| shrink | wrapper | `map_inv`, `Units.mul_inv` | **drop** | The hom gives it. |
| solve | wrapper | `eq_div_iff`; `AffineEquiv` | **drop** | Fold into defer, which says more. |
| test after | wrapper | `Function.Injective.eq_iff` | **drop** | Fold into yield_equal_numbers_by_equal_affine_maps. |
| circ_ac (tactic) | wrapper | the `ac_rfl` tactic (core Lean) | **drop** | Once the operation has the instances, `ac_rfl` does it. |
| yield_equal_chains_by_equal_affine_maps (tactic) | wrapper | `simp only [map_mul, map_pow]` then `ac_rfl` | **keep as veneer** | The method's name; automation. |
| by_slopes (tactic) | wrapper | `simp` with the slope hom | **keep as veneer** | Automation for the slope picture. |
| by_numbers (tactic) | wrapper | `decide`, `ring` | **drop** | The built-ins do it. |
| view_as_composition_normal_form (tactic) | wrapper | `simp only` with a set | **keep as veneer** | Keeps the one written form. |
| set the stretch aside | wrapper | the `positivity` and `gcongr` tactics | **keep as veneer** | One step for a job that takes two tactics. |
| yield bound by join | wrapper | `Finset.prod_le_prod` | **drop** | Mathlib's lemma after the slope hom. |
| bend | wrapper | `Complex.cos_two_mul` | **drop** | Mathlib's name is clear. |
| is end peaked | wrapper | `ConvexOn.le_max_of_mem_Icc` | **drop** | Mathlib's convex form says it (see the merge proposals for the discrete form). |
| yield bound by end | wrapper | `ConvexOn.le_max_of_mem_Icc` | **drop** | Same. |
| GROUP BY | wrapper | `Finset.prod_one_add` | **keep as veneer** | His SQL reading; doc comment cites `Finset.prod_one_add`. |
| filter | wrapper | `List.filter` | **drop** | Same name, same thing. |
| yield probabilistic sum stays in unit interval | wrapper | `unitInterval` | **keep as veneer** | The dial −1 reading of chances (see the merge proposals). |
| scan | wrapper | `List.scanl` | **drop** | Same thing. |
| is on wall | wrapper | `List.prod_eq_zero_iff` | **keep as veneer** | The wall is the operation's own word. |
| yield composition monotone in both inputs | wrapper | `mul_le_mul`, the `gcongr` tactic | **drop** | `gcongr` does it (see the merge proposals). |
| halve | wrapper | `pow_mul` | **drop** | Mathlib's name is clear. |
| decline | wrapper | `Option` (core Lean) | **drop** | Fold into defer. |
| slide | wrapper | `compose_apply` rearranged | **drop** | Fold into lift's fact. |
| unwrap | wrapper | `toIcoMod` | **drop** | Generic name; Mathlib's says it. |
| yield bound by hull | wrapper | `Finset.sum_le_sum`, `Finset.mul_sum` | **keep as veneer** | Promoted; one step where Mathlib needs two (see the merge proposals). |
| yield crossing | wrapper | `Nat.find` | **drop** | Fold into yield minimum witness. |
| differentiate | wrapper | `Polynomial.derivative`, `Polynomial.taylor` | **drop** | Mathlib's names are standard. |
| yield bound by line | wrapper | `ConvexOn.map_sum_le` | **keep as veneer** | A line floor needs no convexity; see the merge proposals. |
| yield period divides size | wrapper | `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`, `Function.minimalPeriod` | **keep as veneer** | Promoted and approved by name. |
| yield power curve above tangent line | wrapper | `one_add_mul_le_pow` (Bernoulli) | **keep as veneer** | The tangent picture; cites Bernoulli. |
| yield alternating sum between zero and first term | wrapper | `Antitone.alternating_series_le_tendsto` (infinite form only) | **keep as veneer** | Mathlib has only the infinite form; Lee–Yang needs the finite one over fractions. |

Kept as veneers (25): view as reflected, yield bound by discriminant, descent, yield bound by triangle, yield minimum witness, yield equal composition power and power mod prime, yield prime divides binomial coefficient, yield diagonal missing row witness, yield collision witness pair, read, stretch, turn, climb, yield_equal_chains_by_equal_affine_maps (tactic), by_slopes (tactic), view_as_composition_normal_form (tactic), set the stretch aside, GROUP BY, yield probabilistic sum stays in unit interval, is on wall, yield bound by hull, yield bound by line, yield period divides size, yield power curve above tangent line, yield alternating sum between zero and first term. Each gets its Mathlib name in its doc comment (done in this pass for the
moves whose comment is in the core library).

## Says more (22)

| Move | Closest Lean or Mathlib name (checked) |
|---|---|
| lift | `AffineMap`; with the instance, a monoid hom into `R →ᵃ[R] R`, whose `Monoid` is composition |
| swap | `mul_comm` on `Weighted k` (affine maps in general don't commute) |
| yield_equal_numbers_by_equal_affine_maps | `Function.Injective.eq_iff` with `Weighted.liftHom_injective` (ours: the lift is injective on every dial) |
| absorb | `Function.const_comp` (core Lean) (ours: the wall −1/k) |
| yield_slope_of_composition_equal_product_of_slopes_of_numbers | `map_mul` on `Weighted.slopeHom` (ours: the k) |
| no_twist | none found (Dec 14, 2026: dropped as a move in review round 2, kept in the docs as an example) |
| carry (tactic) | none found |
| is unimodal | `MonotoneOn`, `AntitoneOn` (no one-hump test) |
| yield bound by peak | none found |
| swap across | none found |
| is commuting | `Commute` (generic, no cross-product test) |
| yield wall fixed | `Function.IsFixedPt` (generic) |
| defer | none (Mathlib divides with the junk value x / 0 = 0) |
| view as scaled | per direction: `Matrix.diagonal`, `Matrix.mulVec_diagonal`, `Pi.mul_apply` (Mathlib has the scaling, not the dial that rescales with it) |
| morph | none found (no discrete turn count) |
| push | none found |
| yield within 45 | none found |
| yield near octant | none found |
| blend | none found |
| yield no turns | none found (a one-liner) |
| yield turns add | none found |
| yield zero count by leash | none found (Rouché's theorem is not in Mathlib) |

## Groups that could merge into one general move

His guideline (Dec 11, call): "making a function that will be useful, where the name makes sense, but the
parameters are a little bit more open." His clarification (10:09 PM CT): "I still want it to be a single
responsibility, but if it's the same action just with a different object, that's okay. That's actually probably
preferred." So a group is flagged only when its moves do the same action on different objects or with different
settings, as **view as reflected** does for flip and swizzle; two different actions are never proposed as one move.
Proposals only; the names are his call.

1. **Bound a weighted average by a line.** yield bound by hull (a flat ceiling) and yield bound by line (a slanted
   floor) do the same thing with a different line. Shape: `yield_weighted_average_beside_line (s b : R)
   (w v : Fin n → R)`; takes weights ≥ 0 and every point (x, v) on one side of y = s·x + b; returns the weighted
   average on that side. Settings: the hull is s = 0.
2. **Test a one-hump shape.** is unimodal (one peak) and is end peaked (one valley, so the ends are highest) are one
   test with the sign pattern as the setting. Shape: `is_slope_sign_pattern (pattern : up_then_down | down_then_up)
   (d : Nat → R)`.
3. **Bound by the extreme of that shape.** yield bound by peak and yield bound by end, likewise one yield with the
   pattern as the setting. Shape: `yield_bound_by_extreme (pattern)`; returns the bound at the peak or at the ends.
   (Kept apart from 2: a test and a yield are different actions.)
4. **Keep an interval under composing.** yield composition monotone in both inputs (dial k ≥ 0) and yield probabilistic sum stays in unit interval (dial −1, chances in
   [0, 1]) are the same action on a different dial and interval. Shape: `yield_composition_keeps_interval (k lo hi :
   R)`; takes a, b in [lo, hi] with the dial's condition; returns a ∘ b in the interval. Settings: chance range is
   k = −1, [0, 1].
5. **Leash by angle.** yield within 45 and yield near octant fix the angle at 45° and eight sectors. Shape:
   `yield_within_sector (n : Nat) (P Q)`; takes a gap under the sector's size; returns Q's sector at most one step
   from P's. Settings: n = 8 is the octant and 45°; n = 4 is the quarter turn the blend uses.
6. **Smallest witness.** yield crossing (the first sample above zero) is yield minimum witness with one predicate.
   Shape: keep `yield_minimum_witness (P : Nat → Prop)` and name crossing (P i := f (i + 1) > 0) in its doc comment.
7. **Above a tangent.** yield power curve above tangent line is fixed to the power curve t^(n+1). Shape: `yield_power_curve_above_tangent_line
   (f slope : R → R) (gap : R → R → R)`; takes f b − (f a + slope a·(b − a)) = gap a b and gap ≥ 0; returns f above
   its tangent. Settings: t^(n+1), whose gap is a square times a sum of powers.

Looked at and not proposed, because the actions differ: descent with yield minimum witness (one proves a statement
for every number, the other hands back a number), and yield fits with yield collision witness pair (one bounds a
length, the other hands back two points).

## Assumptions

- "Closest" means the lemma a Mathlib user would reach for. Mathlib's version is often more general (any monoid, any
  ordered field); ours is over fractions in core Lean.
- The marks and proposals are judgments made from each move's statement.

## Known vs new

Nothing on this page is new mathematics. The marks, proposals and merge shapes are ours.
