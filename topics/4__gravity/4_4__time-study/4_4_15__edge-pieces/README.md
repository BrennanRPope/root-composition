# Do the gauge edge pieces at a horizon change the count of 2?

**Tree [4.4.15-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

![Edge pieces](figures/ep1_edge_pieces.png)

**Question:** do the extra gauge pieces at a horizon (the "edge modes" flagged in `../4_4_18__winding-twist/`) change the count of 2 states per step? Earlier work was checked first: no page had tested this, and `../4_4_1__g-weakness/` and `../4_4_2__one-equation/4_4_2_7__sharpen/` both use 2.

**Answer:** not the winding count, but maybe the step.
- The edge pieces never wind or twist, so the 2 winding states per step stay 2.
- Known work says edge pieces do add to a horizon's entropy. If they ride on every step, the area step grows from 2.77 to 5.55 for a 2-valued label, or 7.17 for a 3-valued one.
- Continuous labels would give no fixed step at all.

## Checks
- **E1:** the gauge edge label is the field straight through the horizon. It has winding 0 and twist 0.
- **E2:** gravity's analog, the "Coulomb" curvature through the horizon, also has winding 0 and twist 0.
- **E3:** so the edge pieces add no winding states. The winding count stays 2.
- **E4:** a Z_N gauge field has N^(L−1) edge labels on L boundary links, which is ln N per link. For N = 2 that is the toric code's whole area law.
- **E5:** if edge labels count, α = 4(ln 2 + s_edge). That gives 2.77, 5.55 or 7.17, and all three sit inside LIGO's range.
- **E6:** downstream effects. With a 2-valued edge label the step acts like 4 states:
  - the ringdown would need to be about 19× cleaner than GW150914, not 38×
  - lines would be about 22 Hz apart, not 11
  - the G reading becomes 4 ln 4, not 4 ln 2

## What it means
The count of 2 holds for what winds. The area step is now a fork: 2.77 if edge labels are bookkeeping, 5.55 if each step carries one 2-valued label.

Known work leans toward counting them. Donnelly–Wall showed edge modes supply the gauge field's "contact term", which is needed for horizon entropy to match A/4G. So 2.77 is no longer the only candidate.

Note: 5.55 = 4 ln 4, the same number raw i gave. That may be a coincidence; it is flagged, not claimed.

## Already known vs new here
- **Already known (K41):**
  - Gauge edge modes and their entropy: Donnelly 2012; Casini–Huerta–Rosabal 2014; Donnelly–Wall 2015/2016.
  - Gravity's edge modes: Donnelly–Freidel 2016.
  - The toric code's area law: Hamma–Ionicioiu–Zanardi 2005.
  - Kabat's contact term: 1995.
- **New here (U28):** placing the edge labels at winding 0, twist 0 on the time helix's grid, and the resulting fork in the area step.

## Caveats
- Whether edge labels are discrete and how many values they take is open.
- A pure U(1) gives continuous labels, whose entropy depends on the cutoff.
- This is not unification.

Checks: `python3 checks.py` gives 6 of 6. Figure: `python3 figures.py`.
