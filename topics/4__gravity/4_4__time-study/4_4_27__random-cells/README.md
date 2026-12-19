# Can the self-writing log run on randomly placed cells?

**Tree [4.4.27-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.25](../4_4_25__cell-unit/) (one cell is a unit of spacetime; a regular grid picks a frame) and [4.4.20](../4_4_20__grown-helix/) (the self-writing log)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/) and [4.4.20](../4_4_20__grown-helix/),
> not a logarithm (written ln). A "cell" is one event of it. A "small diamond" is four cells x ≺ a, b ≺ z with nothing
> else between x and z (a and b side by side). A "pairing" picks for each cell at most one small diamond it tops and at
> most one it starts. A "birth" is a cell no chosen diamond writes, so its value must come in from outside. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Left: the grid, one small diamond per cell, all on the light lines. Right: random cells; red diamonds are a one-to-one pairing, green rings are births](figures/rc1-diamonds.png)

**Status: open.** Dec 1, 2026. Page 4.4.25 found that a regular grid of log cells picks a frame and, past 1+1, a
direction, and that random cells would avoid both. This page follows that lead, alongside the grid. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **7 of 7 pass** in about a second. Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/) rc1 to rc4 (about 20 s; numbers in [`results.json`](results.json)). Helpers:
[`randomcells.py`](randomcells.py). Hashes: [`SHA256SUMS`](SHA256SUMS). Claims C62 and C63 in
[CLAIMS.md](../../../../docs/CLAIMS.md). No Lean: everything here is a numerical check.

## The result first

**Yes, but only one way, and it costs the waves. On random cells the log undoes exactly only if each cell is written
from one chosen small diamond in a global one-to-one pairing. That pairing picks no frame: a moving observer finds the
same cells, diamonds and pairing. But some cells are written by no diamond, so their values must come in from outside
(about a quarter at 1600 cells, falling as cells are added), and the log no longer carries waves: written from a wave, it
drifts away, and more cells make the drift worse.**

**The local rules fail.** Asking every small diamond to obey the operation freezes the log to a handful of free values. Letting
each cell use its own smallest diamond cannot run backward. So on random cells the operation's exact undo survives, the frame
goes, and the price is a nonlocal choice plus values that enter at births. Causal-set theory hit the same wall from the
other side: its wave operator also needs nonlocal sums (Sorkin 2007; Benincasa and Dowker 2010).

**Lead: modest.** Is there a pairing, or a nonlocal rule built from the axioms, that keeps the exact undo and gets the waves
back as the cells get dense? Nothing here says yes or no.

## The journey

### 1. What the grid does

On the log's grid ([4.4.20](../4_4_20__grown-helix/)) each cell z sits atop exactly one small diamond: the cell x just
below it and the two cells a, b beside it. The log's rule is the operation on that diamond, L(z) ∘ L(x) = L(a) ∘ L(b), so z is
written from the other three, and run backward, x is rebuilt from z, a, b. In ψ = ln(1 + kL) the rule reads ψ_z + ψ_x =
ψ_a + ψ_b, whose answers are f(u) + g(v): two waves, one moving each way at one cell per tick (check G1: 39 free values on
a 20 × 20 grid, wave miss 10⁻¹⁵).

### 2. Random cells have the diamonds, too many of them

Sprinkle cells at random in a patch of 1+1 spacetime (a Poisson sprinkling, the causal-set picture; Bombelli, Lee, Meyer
and Sorkin 1987). Order them by light cones. Small diamonds still exist, but a cell tops anywhere from none to several,
at every slant (rc1, right), and the number of nearest links per cell grows as cells are added (check C1: 5.4 links per
cell at 400 cells, 6.5 at 1600). That growth is the known nonlocality of causal sets (Moore 1988; Bombelli, Henson and
Sorkin 2009). So the question is which diamonds the rule uses.

![Three rules on random cells: every diamond freezes the log; the smallest diamond can't undo; a pairing undoes, with births](figures/rc2-three-rules.png)

### 3. Three rules

1. **Every small diamond obeys the operation.** Too many conditions for the values: the log freezes to a handful of free values
   (18 at 800 cells) while the grid keeps 2√N − 1 (55). Check R1.
2. **Each cell from its own smallest diamond** (smallest spacetime area). This writes every cell, but the rule isn't its
   own reverse: running backward picks different diamonds 56% of the time, and 8% of middle cells feed nothing later, so
   their values are lost. It can't undo. Check R2.
3. **A one-to-one pairing**: each cell tops at most one chosen diamond and starts at most one, found as a matching
   (smallest areas tried first). Run by the operation on exact integers (mod 2³¹ − 1, k = 7, so no value hits the wall), the
   backward run rebuilds all 1100 forgotten values with none wrong, and values in equal values out (500 each). Check R3.

The pairing is the only one of the three that keeps the operation's exact undo. Its catch: 27% of middle cells at 1600 cells
are tops of no chosen diamond, births where a value must come in, and 25% start none, deaths the backward run must be
told. The share written from inside rises with density (rc2, right: about two thirds at 400 cells, 86% at 6400), so
births may fade in the dense limit; we didn't find out.

![The same cells, diamonds and pairing seen from two frames](figures/rc3-no-frame.png)

### 4. No frame

A boost multiplies one light-line coordinate by e^η and divides the other by it. The order of cells and every spacetime
area stay the same, and the pairing uses nothing else, so a boosted observer finds exactly the same log (check R4,
rapidity 1.3; rc3). This is what the grid couldn't do ([4.4.25](../4_4_25__cell-unit/), C53).

![Written from a wave, the paired log drifts; the miss grows up the page and with more cells](figures/rc4-waves.png)

### 5. The waves are gone

Start the paired log from a wave and let it write. On the grid it stays on the wave forever. On random cells the miss
grows with time and with density: at 1600 cells the median miss goes 0.6, 1.4, 4.2, 21.5 (wave height 1) at 0.1, 0.3,
0.5, 0.7 of the way up, and at 6400 cells it reaches the thousands (check R5; rc4). Each chosen diamond is a little
crooked, and the crooks add up instead of cancelling. The local diamond rule is not a wave equation on random cells.

## Assumptions

- 1+1 spacetime, a Poisson sprinkling in a diamond-shaped patch, order by light cones. The middle of the patch (light-line
  coordinates between 0.25 and 0.75) is used for shares, to keep edges out.
- The log's rule is the operation on one small diamond, as on the grid; no other form of the rule (sums over larger diamonds,
  weights) is tried.
- The pairing is one particular matching (Kuhn's augmenting paths, smaller areas first). Other pairings may have fewer
  births or smaller wave misses; we checked only that this one undoes exactly, picks no frame and loses waves.
- Exact undo is checked on integers mod a prime (2³¹ − 1) with k = 7, so that no value crosses the wall; the waves are
  checked in ψ = ln(1 + kL), where the operation is plain addition.
- Every claim is a numerical check on a few hundred to 6400 cells, not a theorem. Shares are from one seed per size.

## Known vs new

| Piece | Status |
|---|---|
| Random sprinkling, number of cells = spacetime volume, no preferred frame | Known (Bombelli, Lee, Meyer and Sorkin 1987; Bombelli, Henson and Sorkin 2009) |
| Links per cell grow with density (nonlocality) | Known (Moore 1988; Bombelli, Henson and Sorkin 2009) |
| A wave operator on a causal set needs nonlocal sums | Known (Sorkin 2007; Benincasa and Dowker 2010; Aslanbeigi, Saravani and Sorkin 2014); the 2D retarded propagator as half the causal matrix (Johnston 2008) |
| Growing a causal set one cell at a time | Known (Rideout and Sorkin 1999) |
| The operation's self-writing log on random cells: all-diamond rule freezes, smallest-diamond rule can't undo, a pairing undoes exactly with no frame but needs births and loses waves | New, as far as we found (C62, C63) |

## Open

1. **A pairing or nonlocal rule that keeps the undo and the waves.** Causal-set wave operators sum over many layers with
   set weights; is there a version built from the axioms, still exactly undoable?
2. **Do births fade?** The share of cells written from inside rises from about two thirds to 86% between 400 and 6400
   cells. If it reaches 100% in the dense limit, values enter only at the start.
3. **Where births sit.** If births are where values come in, they are the natural home for a deterministic
   cause under the randomness (a hunch recorded in [INTUITIONS](../../../../docs/INTUITIONS.md)): a writer that places the cells could feed
   them. Untested.

## Sources

- L. Bombelli, J. Lee, D. Meyer and R. Sorkin, "Space-time as a causal set", Phys. Rev. Lett. 59 (1987) 521.
- L. Bombelli, J. Henson and R. Sorkin, "Discreteness without symmetry breaking: a theorem", Mod. Phys. Lett. A 24 (2009) 2579.
- C. Moore, "Comment on 'Space-time as a causal set'", Phys. Rev. Lett. 60 (1988) 655.
- D. Rideout and R. Sorkin, "A classical sequential growth dynamics for causal sets", Phys. Rev. D 61 (1999) 024002.
- R. Sorkin, "Does locality fail at intermediate length-scales?", in *Approaches to Quantum Gravity* (2009), arXiv:gr-qc/0703099 (2007).
- D. Benincasa and F. Dowker, "The scalar curvature of a causal set", Phys. Rev. Lett. 104 (2010) 181301.
- S. Johnston, "Particle propagators on discrete spacetime", Class. Quantum Grav. 25 (2008) 202001.
- S. Aslanbeigi, M. Saravani and R. Sorkin, "Generalized causal set d'Alembertians", JHEP 06 (2014) 024.
- H. Kuhn, "The Hungarian method for the assignment problem", Naval Res. Logist. Q. 2 (1955) 83.
