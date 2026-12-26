# Pull by position: a number system whose knob varies from grain to grain (Dec 8, 2026)

**Tree [0.4.4.5.1-S](../../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels › 0.4.4.5 Gain and lose · result and bound (C138, C139) · names: [collisions](../../../../../docs/NAMING-COLLISIONS.md)

Goal (Dec 8, 2026): build an algebra where the pull varies by position. It follows
[0.4.4.5](../README.md), where one knob (the square of the newest unit) decides whether a dimension can be lost, and
in a frame that knob is the pull.

Lean: [`Lean_0_4_4_5_1__PullByPosition.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_5_1__PullByPosition.lean)
(15 theorems, no `sorry`, over fractions). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**13 of 13 pass** (exact fractions; the mode spectra are floats, marked). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/).

## The result first

**Side by side works, and the boundary is a one-way valve.** Give each grain its own copy of a + b·u with its own
u² (u² = −w where pulled, u² = 0 where not) and multiply grain by grain. Then:

- **Each region keeps its own number system.** The readings of the whole are exactly the local channels put together
  (`grain_readings`). A complex grain beside a dual grain has one reading, the dual grain's plain part
  (`complex_dual_reading`), and the values that square to nothing live only on the unpulled grains
  (`ghost_where_unpulled`). The unpulled region can decay; the pulled region can't.
- **Across the boundary, products pass one way.** Complex to dual: nothing (`no_complex_to_dual`). Dual to complex:
  only by dropping the ghost (`dual_to_complex_drops`). Between two pulled regions with pulls w and w′, a turn passes
  only when w/w′ is the square of a fraction (`transport_pulls`): pulls 1 and 4 connect, pulls 1 and 2 don't
  (`no_transport_1_2`). On grains, unequal pulls usually meet at a wall.

![Grains and their boundary](figures/grains_and_boundary.png)

**Then the honest surprise: once grains meet their neighbours, the dual part can't be removed.** Axiom 6's tick
gets its pull from meetings with neighbours, and a meeting sees only differences, so it keeps a frame's own zero
(axiom 2, `meet4_zero`). An on-site pull, one that pulls a grain toward a fixed centre, would move that zero, so it is
ruled out (`onsite_zero_iff`). That has a sharp consequence:

- **Every connected cluster keeps exactly one ghost, its common motion.** No meeting pull can touch it
  (`common_ghost`); on a connected ring it is the only ghost (`connected_only_common`); cut the ring twice and each
  piece keeps its own (`two_clusters`). Checked on 200 random rings: ghosts = clusters, exactly. For any finite net, in
  whole numbers, it is proved on [3.3.3.4.26](../../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_26__total-of-clocks/README.md).
- **So the picture becomes:** a pulled region turns (complex) in its relative motions and drifts (dual) as a whole;
  an unpulled grain is a lone cluster, all ghost. A single meeting across the boundary merges two ghosts into one, and
  a weak meeting e leaves a near-ghost whose pull shrinks like e (checked, floats).
- **Too strong a meeting splits instead of turning.** With meetings of strength 3 the fast relative modes leave the
  band (pull above 4) and split into growth and decay (checked, floats).

![Modes by region](figures/modes_by_region.png)

## What this says about forces emerging and fading

A force here is a pull, and the pull now varies from place to place. Where it is on, the relative motions turn
(complex); where it is off, they are ghosts (dual) that a reading removes exactly. What no meeting can ever remove is
the common drift of a connected cluster. So the dual part is not a leftover of where the pull happens to be zero: the
own-zero rule forces it everywhere, one per cluster. In physics language (context only, unproven here) this is the
free drift a closed system keeps, the zero mode a massless coupling can't pin.

## Misses and what is not derived

- What sets the pull at each grain is still open. Here it is chosen; axiom 6 rests on "a pull is a meeting" but says
  nothing about where meetings happen.
- "Pulled stays complex" holds only for relative motions. A region can't be complex as a whole under meeting pulls,
  because its common motion is always dual. Getting a whole region complex would need an on-site pull, which the
  own-zero rule forbids. We keep that as a negative result.
- The grain-by-grain product is a choice: values on different grains don't multiply into each other. Any coupling of
  values across grains beyond the boundary maps here is not built.
- The spectra and the near-ghost scaling are floats; the ghost counts are exact.

## Open

- A rule for where meetings happen (a grain meets the neighbours it is in sync with?) would turn the chosen pull into
  a derived one.
- Whether the wall between pulls whose ratio isn't a square is a real feature of grains or an artefact of fractions
  (over the reals every positive ratio connects).
- Build the near-ghost scaling in Lean for a small ring.

## Assumptions

- Values are fractions. The algebra is the product of the grains' own algebras ℚ[u]/(u² − pᵢu − qᵢ), multiplied grain
  by grain.
- A reading is a linear map that keeps products and 1. A transport across a boundary is a map a + b·u ↦ a + b·r.
- The tick's pull is a meeting pull with chosen strengths per edge (axiom 6, unflagged Dec 18, 2026; C121). Lean covers four grains;
  rings of 4 to 14 grains are checked with exact ranks, the 24-grain spectra with floats.
- Borrowed and unproven here: maps out of a product of rings pick one factor (we prove the two-grain case);
  ℚ(√−w) ≅ ℚ(√−w′) iff w/w′ is a rational square in general (we prove the needed direction for our maps); zero modes of a
  graph Laplacian are one per component in general (we prove four grains).
- No forced fit: the pulls 1, 2, 3, 4 and the strengths were picked as small examples, not tuned to a target.

## Known vs new

| claim | status | source |
|---|---|---|
| ring maps from a product of algebras to a field factor through one piece | known | standard algebra |
| a + bu ↦ a + br keeps products iff r obeys u's equation | known | standard |
| ℚ(√−w) and ℚ(√−w′) are isomorphic iff w/w′ is a rational square | known | standard field theory |
| graph Laplacian: the constant vector per component spans the zero modes | known | spectral graph theory (Fiedler 1973 and earlier) |
| an on-site pull breaks the own zero; meeting pulls keep it | reframing | 4.4.29.32.1.4 own-zero tick |
| a number system whose knob varies by grain, with the boundary as a one-way valve | unsure (new as stated) | ours |
| under the own-zero rule every connected cluster keeps one dual direction, so "pulled stays complex" holds only for relative motions | unsure (new as stated) | ours, on C121 |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the 13 checks.
- [`figures.py`](figures.py) → [`figures/`](figures/): the two pictures (our own drawings, matplotlib only).
- [`Lean_0_4_4_5_1__PullByPosition.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_5_1__PullByPosition.lean): the 15 theorems.
