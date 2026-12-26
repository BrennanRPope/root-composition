# Lovelock's assumptions: which ones the axioms deliver

**Tree [4.4.29.31-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 2, 2026, after asking why we can't just lean on Lovelock's theorem: "Okay. So its assumptions. I guess, yeah, let's start working on these assumptions. Is that what you were planning to do?" Background: the ruler check ([4.4.29.30](../4_4_29_30__ruler-check/README.md), C80) got Einstein's equation from frame sync by way of Lovelock's theorem (1971). The theorem is solid, but it takes a list of conditions as given. Leaning on it means assuming the cells already deliver all of them. This page takes them one at a time.

**Result. Of Lovelock's conditions, four are ours outright: a metric with one time direction, locality, fairness to turning each frame on its own, and fairness to renaming cells. Two more, smoothness and "at most second derivatives", hold only at scales much larger than a cell. Four dimensions follows from complex values, which come from the axioms once two flagged readings are added (axioms 6 and 7, Dec 2, with the maintainer's approval; C82). The hard one is fairness to sliding points smoothly: a plain sum of frame disagreements fails it (kept as a miss); a sum of loop turns passes it exactly in two dimensions and for flat space, but on a four-dimensional lattice it is only approximate, and that is a known open problem. Conservation of the source side follows once that fairness holds. So C80's Einstein match now rests on the axioms plus one unproven piece, not on a whole theorem.**

![The scorecard of Lovelock's conditions: green ours (metric with one time direction, local, fair to turning frames, fair to renaming cells), blue large scales only (smooth, second order), gray from flagged axioms (four dimensions, from complex values), orange unproven (fair to sliding points smoothly, conserved source); neighbour-only sync's higher-derivative terms fading as h squared; flat space relabelled, where loop turns cost nothing and a plain sync sum costs 2.93; turning each frame by its own angle, which multiplies the plain sum by 40 and leaves loop turns unchanged](figures/la1_lovelock_assumptions.png)

## The journey

**1. What the theorem asks for.** Lovelock (1971) proves: in four dimensions, a field equation built from a metric and its derivatives, local, at most second order, and with an identically vanishing divergence, is Einstein's, plus a cosmological constant. The divergence condition is what fairness to relabelling buys: Noether (1918) turns that fairness into the Bianchi identity, so the source side has to be conserved. Each condition is a question for the axioms (docs/AXIOMS.md: the operation; local frames, a clock and three rulers per point; frames tending to agree; flagged axioms 4 and 5).

**2. A metric with one time direction (L1).** A frame at each point is a metric: the clock and three rulers say how to measure time and length there. The sign pattern, one time and three space, isn't a choice. The operation on dial 1, through C10's map (proved in Lean), composes velocities exactly as (u + v)/(1 + uv), agreeing to 2·10⁻¹⁵. Fifty boosts in a row never pass light's speed, and the composed frame keeps −t² + x² to 10⁻¹². The all-ruler rule (u + v)/(1 − uv) has no wall and runs through infinity. **Ours.**

**3. Local (axiom 3).** Frames sync only with their neighbours. Axiom 4's long threads carry no trade and no sync, so nothing they do enters the sync cost. **Ours**, read straight off the axioms.

**4. At most second derivatives, and smooth (L2).** Neighbour-only sync compares each frame with the next, so its cost is made of first differences. On a lattice of spacing h, that cost and its field equation approach the smooth ones with errors falling as h^1.99. The neighbour equation is f″ + (h²/12) f⁗ + …, so every derivative past the second carries h² or less. Far above the cell size the equation is second order and smooth. At the cell size it is neither. **Large scales only**, which is all Einstein's equation is tested at.

**5. Four dimensions.** When this page was first written, axiom 2 said "a clock and three rulers": stated, not derived. The maintainer then swapped that count for a flagged axiom 6, values are complex ("What about holding complex numbers as an flagged axiom?", then "Make the swap", 05:24). From complex values the 1 + 3 follows: 2×2 Hermitian values have determinant t² − x² − y² − z², and the operation's wall on them is the light cone (0.4.4, G3 and G4); one complex dial is likewise 1 + 3 (C47). **Follows from a flagged axiom**, which also carries quantum's complex amplitudes. Later on Dec 2 (05:48) Brennan replaced that axiom with the two readings that make complex values fall out of axioms 1 to 3 (axioms 6 and 7, both flagged; [4.4.29.32](../4_4_29_32__why-complex/README.md), C82), so four dimensions now rests on those two.

**6. Fairness to relabelling, the rule-it-out test (L3).** This is the condition that does the heavy lifting, and it splits into three.

- *Turning each frame on its own (L3a).* There is no shared clock: each point keeps its own zero of turn (axiom 2). So a fair cost can't change when one frame is turned. A plain sum of differences, Σ(φᵢ − φⱼ)², fails: turning each frame by its own random angle took it from 200 to 8,049. A sum over loop turns (carry a frame around a small loop and see how far it has turned) didn't move, 90.709930 before and after. The axiom forces the loop form. **Ours.**
- *Renaming cells.* The log knows who neighbours whom, not coordinates (axiom 4: "a neighbour is a thread in the log, not a place"), so any cost written in neighbour terms is unchanged by renaming cells. **Ours.**
- *Sliding points smoothly (L3b, L3c).* This is the continuum relabelling Lovelock means. On a flat sheet whose points are relabelled by a smooth wiggle, the plain sum of frame differences settles at 2.93 as the mesh refines (2.890, 2.922, 2.930, 2.932): it charges for a change of labels, so it is **ruled out as the fair cost** (kept miss). Loop turns give zero to 10⁻¹⁵ on every mesh. On a sphere the total loop turn is 4π on both a latitude–longitude mesh and a cube mesh at every size (Descartes, Gauss–Bonnet), while the plain sum depends on the labels and grows without limit (any frames on a sphere need defects, the hairy-ball theorem). So loop turns are fair to sliding points exactly in two dimensions. In four dimensions the loop-turn sum is Regge's (1961), and there it is fair to sliding points only for flat space. For curved space on a lattice the fairness breaks and comes back only as the cells shrink (Roček and Williams 1981; Bahr and Dittrich 2009). **Unproven for now, and the hardest.** *Update, Dec 15, 2026:* on a finite grid the first-order part is now proved in Lean for every grid whose steps commute, and the full part holds for whole-region totals as the grid refines; see [the ruler check on a finite grid](../4_4_29_30__ruler-check/README.md#on-a-finite-grid-dec-15-2026).

**7. Conservation (L4).** For any round static metric, the divergence of Einstein's tensor came out [0, 0, 0, 0] symbolically, with nothing imposed. Once the cost is fair, conservation is free. **Follows from step 6's last item**, so it is unproven exactly as far as that is.

**8. What Lovelock leaves open.** The theorem allows a cosmological constant: a term just as fair, with a size the axioms don't fix here.

## What it means

- C80 no longer rests on a theorem taken whole. It rests on the axioms (metric, time sign, locality, frame-turn fairness, renaming), on the large-scale limit (smooth, second order), on axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, for four dimensions (through complex values, C82), and on one unproven piece: fairness to sliding points smoothly in four dimensions.
- The frame-turn result is worth noting: "no shared clock" (axiom 2) is what rules out a plain sync sum and forces loop turns. That is the same structure as a gauge theory of rotations, and it falls out of an axiom the maintainer approved for other reasons.
- The hard piece is a known open problem in discrete gravity (how a lattice of cells recovers smooth relabelling). Our cells don't make it easier yet. A lead: Bahr and Dittrich's "perfect actions", which keep the fairness on coarse lattices.
- This page changes no axiom and no core result.

## What the published coarse-lattice work gets (Dec 2, reading)

Brennan, 05:44: "let's go ahead and read the articles now, and just get ourselves up to speed", and "Do you feel like the dynamical systems really helps this time?" Read for three questions.

- **Point-sliding fairness.** Proved only in low settings: one-dimensional reparametrised systems, two-dimensional electromagnetism and three-dimensional linearised gravity, where blocking cells into coarser cells (a "perfect action") keeps the fairness exactly (Bahr, Dittrich and He, arXiv:1011.3667; Dittrich, arXiv:1201.3840 and arXiv:1205.6127). Four-dimensional linearised gravity is left as future work there, and the full non-linear fairness is broken on any fixed lattice. In four dimensions there is only numerical evidence: in a cut-down spin-foam model on a hypercubic lattice, the coarse-graining flow has a fixed point (coupling about 0.64), and the fairness comes back approximately there (Bahr and Steinhaus, arXiv:1605.07649, 2016). **Stays unproven.**
- **Why things span many cells.** None of the four papers says. The standard answer is Wilson's: a lattice structure spans many cells only near a critical point of the coarse-graining flow, where the correlation length grows without limit (Wilson and Kogut 1974). Nothing here yet puts the clock net near one.
- **Does the flow help?** As the tool, yes: the same fixed point is where the published work finds the fairness returning, and where wide structures would appear. It ties the two questions together; it derives neither.

## Raw or unproven

No observations are used here; every check is internal mathematics. No number is taken from a fit with Einstein's equations.

## Assumptions

- The axioms as on docs/AXIOMS.md, with frames compared by the turn that carries one onto the next (the reading axiom 2 forces, L3a).
- The sync cost is built from neighbours only (axiom 3); long threads carry no sync (axiom 4's own wording).
- L2 uses a one-dimensional ring and a smooth test field; L3 uses square and spherical meshes in two dimensions; L4 checks the Bianchi identity for static round metrics only (it holds in general; Noether 1918).
- The four-dimensional statements in step 6 are from the literature, not computed here.
- Nothing here is proved in Lean. The frame-turn fact (a loop sum is unchanged by turning frames, a plain sum isn't) is simple enough to codify next.

## Known vs new

- **Known:** Lovelock 1971; Noether 1918 and the Bianchi identity; the velocity-addition structure (C10's map is ours, the formula isn't); lattice gauge invariance of loop products (Wilson 1974); Descartes and Gauss–Bonnet; the hairy-ball theorem; Regge calculus and its broken relabelling (Regge 1961; Roček and Williams 1981; Bahr and Dittrich 2009).
- **Ours (reframing):** sorting Lovelock's conditions against these axioms; reading "no shared clock" as what forces loop turns over a plain sync sum; renaming fairness from the log having neighbours, not places.
- Row C81 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_31__lovelock-assumptions/checks.py` (a few seconds) writes `checks_output.txt` and `results.json`; `python3 figure.py` in this folder redraws the picture.

## Sources

- D. Lovelock, J. Math. Phys. 12, 498 (1971).
- E. Noether, Nachr. Ges. Wiss. Göttingen, 235 (1918).
- K. G. Wilson, Phys. Rev. D 10, 2445 (1974).
- T. Regge, Nuovo Cimento 19, 558 (1961); M. Roček and R. M. Williams, Phys. Lett. B 104, 31 (1981).
- B. Bahr and B. Dittrich, Phys. Rev. D 80, 124030 (2009) ("Improved and perfect actions in discrete gravity"); [arXiv:0909.5688](https://arxiv.org/abs/0909.5688) ("Breaking and restoring of diffeomorphism symmetry in discrete gravity").
