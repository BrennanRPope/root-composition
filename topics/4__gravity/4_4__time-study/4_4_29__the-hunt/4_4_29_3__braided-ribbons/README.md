# Bilson-Thompson's braided ribbons, read through the operation

**Tree [4.4.29.3-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 16:24: "Let's keep it in our front pocket", then "Go ahead and read that whole paper ... and
> see how our law fits with it." Read in full:
> - Bilson-Thompson, *A topological model of composite preons* (hep-ph/0503213, 2005; v2, 2006);
> - Bilson-Thompson, Markopoulou and Smolin, *Quantum gravity and the standard model* (hep-th/0603022, 2006).
>
> Both texts were read in full. Their figures were not visible, only the captions. Claim C68.

## The result first

The ribbon model fits the operation in two places and misses it in one.

- **It fits: a half twist is the operation's half turn.** A ribbon's charge is the number of turns the operation's coil makes,
  counted on the helix. The plain lift reads the coil mod one turn, so it forgets the charge.
- **It fits: colour is the triple helix's own turn of a third.**
- **It misses on one dial.** There the operation sees a braid only as a step on a triangular lattice, so it loses detail.

The loss goes away when each crossing reads the strand it passes. Each crossing is then a law step on a dial set by
that strand, the braids are told apart completely, and a full twist of the three strands gives −1. That is the sign
the triple-helix page lost.

![The ribbons](figures/bt1_the_ribbons.png)

## What the model is

| Piece | What it is | Paper |
|---|---|---|
| **Tweedle** | A ribbon twisted through +π or −π | 2005, Sec. II |
| **Helon** | A pair of tweedles, adding to 0 or ±2π. A **2π twist is charge ±e/3** | 2005, Sec. II; 2006, Sec. IV |
| **Triplet** | Three helons whose tops are joined together and whose bottoms are joined together | 2005, Sec. II |
| **No mixing** | A + and a − helon never sit in the same triplet. That leaves **15 states** | 2005, assumption 3; 2006, Sec. VI |
| **Fermion** | The triplet braided, like a plait of hair | 2005, Sec. III |
| **Boson** | The triplet unbraided: photon (no twist), W± (all +2π or all −2π), Z (each ribbon twisted both ways) | 2005, Sec. III |
| **Colour** | Which of the three places holds the odd ribbon out | 2005, Sec. II |
| **Antiparticle** | The top-to-bottom mirror image (the braid run backwards, B⁻¹) | 2005, Sec. III; 2006, eq. 14 |
| **Handedness** | The left-right mirror image | 2005, Sec. III |
| **Conservation** | Braids are made and destroyed only in braid–antibraid pairs, so lepton and baryon number come from counting braids | 2005, eq. 6 |
| **In quantum gravity** | Braids of edges in framed spin networks. The network's own moves can't undo them, so they last ("noiseless subsystems") | 2006, Secs. III and V |

**Electron:** three −2π ribbons, charge −e. **Neutrino:** no twists. **Up quark:** two +2π ribbons and one untwisted
ribbon, charge +2/3, in three colours. The 15 states are what's left when + and − are not mixed. Check B3 counts them
and their charges in thirds.

## How the operation fits

**1. A tweedle is the operation's half turn (B1).** At k = i a turn by θ is a = (e^(iθ) − 1)/k. A half turn is a = −2/k,
with lift −1, on every dial. Composed with itself it gives the operation's identity, 0. So UU (+2π), EE (−2π) and UE (0)
all have lift 1. **The lift can't see a helon's charge,** because the charge is a full turn and the lift only reads
turns mod one.

**2. The charge is the coil's turn count (B2).** Count each step's angle, the way the time helix's height counts
turns. Composing by the operation adds the angles, so the total twist is the sum and charge = turns ÷ 3. It adds when
particles combine and it is conserved for free. The pinned ends, joined at top and bottom, close the coil (lift = 1).
That forces whole turns, which is the paper's pairing rule, and makes charge come in whole thirds. This is known
ribbon topology; reading it as the operation's coil is ours.

![The lift forgets the charge; the helix keeps it](figures/bt2_lift_vs_helix.png)

**3. Colour is the helix's turn of a third (B4).** The braid s₁s₂ moves the three places round in a cycle, so it
carries the odd ribbon through all three colours. In the operation's one-dial picture (C67), s₁s₂ is the triple helix's own
120° turn. So the three colours of a quark are one triplet turned by a third.

**4. One dial sees the plait, but not everything (B5, B6).** On the one slope where the operation braids, e^(iπ/3) (C67),
the simplest plait s₁s₂⁻¹ has no net turn and becomes one step on a triangular lattice.

- The fermion, its antiparticle, its mirror image and both mirrors together land on four different steps.
- Bosons land on the identity.
- Repeating the plait walks further out, matching the papers' guess that more crossings mean heavier generations.

**Miss, kept:** one dial keeps only a turn and a step. Two braids that differ by a commutator look the same, and so do
the full twist and nothing. The braid group (Burau, faithful on three strands) tells them apart.

**5. What makes the operation braid fully: strands read each other (B7, C68).** Burau's crossing moves strand i to
(1 − t)x_i + t·x_{i+1}. As a map of x_i that is y = mx + b with m = 1 − t and b = t·x_{i+1}, which is one law step
on the dial **k = −1/x_{i+1}, set by the strand it passes**.

- With that, the braid rule holds at every slope.
- The commutator from point 4 is seen.
- The full twist is t³ times the identity. At t = e^(iπ/3), the slope where one dial braids, that is **−1**, the
  spinor sign that C67 lost.

So C67's "the operation can't braid" holds only for crossings on fixed dials.

![The operation's picture of the braids](figures/bt3_the_law_and_the_braid.png)

## What the operation adds to the model, and what it doesn't

- **Adds a reason for whole-turn charge:** the coil must close at the pinned ends. The papers assume the pairing.
- **Adds a rule for what a crossing does to the strands:** a law step on the passed strand's dial.
- **Doesn't add dynamics.** Like the 2006 paper's own moves, the operation here says what a crossing does, not when one
  happens. The 2006 paper says its evolution "cannot tell us anything about the Standard Model dynamics".
- **Doesn't add spin.** The −1 of point 5 belongs to a full twist of the three strands. Whether it is a particle's
  spin is open; the 2005 paper says the origin of spin is open.

## The model's own open problems (from the papers)

- **Dynamics.** "Just what physical process (if any) the twisting and braiding of helons represents" is foremost (2005, Sec. V).
- **Spin and mass.** The origin of spin is open. Mass is guessed to grow with crossing number, which the papers call
  an "ad hoc" assumption.
- **Generations.** Higher generations come from more complicated braids, but those are "under investigation". The
  2005 paper gives the second and third generation quarks strong isospin, against the Standard Model. Cabibbo mixing
  is unexplained.
- **Locality.** The braids are not local under the network's own moves (2006, Sec. VIII.A).
- **Not covered:** the Higgs and the graviton. Neither paper has a right-handed neutrino.

## Assumptions

- The fermion braid is taken as the simplest plait s₁s₂⁻¹. The 2005 paper describes it in words ("like that used to
  plait hair"); its Fig. 1, which shows the exact braid, wasn't visible to us.
- Mirror rules: C sends B to B⁻¹ (2006, eq. 14). P sends s_i to s₍₃₋ᵢ₎⁻¹ (left-right reflection); this is our reading.
- The one-dial picture uses 60° turns about two points (C67's setting). Burau uses the reduced 2 × 2 form.
- Checked numerically (checks.py, 7 of 7). Nothing is in Lean.

## Known vs new

| Piece | Status |
|---|---|
| Helons, triplets, charge from twist, colour, the 15 states, conservation | known: Bilson-Thompson 2005; Bilson-Thompson, Markopoulou, Smolin 2006 |
| Pinned ribbons have whole-turn twist; braid plus framing | known ribbon topology (framed braids) |
| Burau's representation, faithful on three strands, full twist t³ | known: Burau 1936; Magnus and Peluso 1969 |
| Half twist = the operation's half turn; charge = the coil's turn count the lift forgets | reframing (ours) |
| Colour = the triple helix's turn of a third | reframing (ours) |
| A crossing as a law step on the dial set by the passed strand (C68) | reframing of Burau (ours) |
| Kelvin's vortex atoms; Skyrme's solitons; Faddeev and Niemi's knotted solitons | known, the background for "matter is tangles" (not tested here) |

## Files

- `checks.py` (B1–B7, under a second), `checks_output.txt`, `results.json`
- `figures.py` → `figures/bt1_the_ribbons.png`, `figures/bt2_lift_vs_helix.png`, `figures/bt3_the_law_and_the_braid.png`
- `SHA256SUMS`
