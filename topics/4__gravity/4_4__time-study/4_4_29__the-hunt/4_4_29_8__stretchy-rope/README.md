# A stretchy rope: does the rope's stretchiness change how tangles behave?

**Tree [4.4.29.8-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 18:16: "is it possible to look at the stretchiness of the the rope that makes up the tangles to
> see if a stretchier rope might behave differently." It follows the particle list
> ([4.4.29.7](../4_4_29_7__particle-list/README.md)), whose miss was that nothing binds or sizes a particle. No new
> claims: the physics is known (Ginzburg–Landau and the abelian Higgs model). Reading the pieces as the operation's is ours.

## The result first

**A stretchier rope makes bigger tangles, and once each pair of neighbours compares through a turn of its own, the
stretchiness decides whether like tangles stick or fly apart.**

- **Stretchiness sets size, always.** The core radius goes as 1/√(stiffness): four times stretchier, twice as big.
- **The rope alone never binds like tangles, however stretchy (miss).**
- **With a turn on every link, it does.** Below a balance point (stiffness λ = 1) like tangles attract; above it they
  repel; at it they feel no force, and one tangle's energy is exactly π.
- **So a stretchy rope holds an electron together.** Its three like tangles merge into one triple tangle whose size
  is set by the stretchiness and whose field carries exactly three whole turns. A stiff rope lets them fly apart.

That answers the size half of the particle list's miss, with one added piece: the link turns. It is the known
type I / type II divide of superconductors, where stretchiness decides whether vortices clump or form a lattice.

![Stretchiness sets size and, with link turns, binding](figures/sr1_stretchy_rope.png)

## The steps (checks.py, 5 of 5, about 25 s)

**The setup.** The rope is the crowd of the operation's coils from [4.4.29.4](../4_4_29_4__crowd-of-coils/README.md): one
arrow u = width × e^(iθ) per site of a flat grid, neighbours paying the operation's misfit. Its **stretchiness** is how
cheaply the width can move away from 1: a cost (λ/8)(width² − 1)². Big λ is a stiff rope, small λ a stretchy one.
The operation gives the misfit but not this cost, so λ is a dial we sweep, from ¼ to 4.

**R1. A stretchier rope makes a bigger tangle.** The core radius (where width² = ½) was 4.39, 3.11, 2.20, 1.55, 1.10
for λ = ¼, ½, 1, 2, 4: it falls as λ^−0.501, against the expected λ^−½ (panel a).

**R2. Miss: the rope alone never binds.** A double tangle (two turns at one point) costs more than two single ones at
every stiffness tried: 1.17, 1.35 and 1.13 times as much at λ = ¼, 1, 4. Like tangles always push apart, as on
4.4.29.4 and 4.4.29.7. Stretchiness alone doesn't change that, because a lone coil's turning cost spreads out forever
and dwarfs anything the core can do.

**R3. The added piece: a turn on every link.** Let each neighbouring pair compare through a turn of its own,
U = e^(−ihA). That is a law element at k = i with width 1, sitting on the link. Going round a small square, the four
link turns compose to a net turn, and paying the operation's misfit for it gives the field energy ½(h²B)² (Wilson's lattice
gauge theory). Now the far turning can be cancelled by the links, every tangle's energy is finite, and the double
tangle compared with two singles is 0.92, 0.96, 1.00, 1.05, 1.10 for λ = ¼ to 4 (panel b). Stretchy attracts, stiff
repels, and at λ = 1 one tangle's energy is 0.994 π.

**R4. An electron's three tangles.** Three +1 tangles, as in Bilson-Thompson's electron, started 1.5 from the centre
(panel c):

- **stretchy (λ = ¼):** they merged into one triple tangle within 2,000 steps;
- **stiff (λ = 4):** they flew apart, from spread 1.53 to 3.73, stopped only by the grid's held edge;
- **balanced (λ = 1):** they barely moved (1.53 to 1.97 in 8,000 steps). At this point there is no force between
  them, and the slow drift is the grid, not physics.

**R5. The merged electron's size.** The triple tangle's core radius was 5.98, 4.79, 3.83 for λ = ⅛, ¼, ½, so
stretchiness sets its size too. Its field held 3.0001 whole turns: the three charges are all still there.

## The pair of coils

On [4.4.29.6](../4_4_29_6__tangles-in-3d/README.md) a pair of coils held a whole-number knot in 3D, but it had no size
of its own (Derrick). Stretchiness doesn't help there: that knot lives where the pair's width is fixed at 1, so the
width cost never enters its energy, and Derrick's shrinking stands. Not simulated; the argument is the scaling one.
What sizes such knots in the literature is a fourth-order term (Skyrme, Faddeev–Niemi), which the operation doesn't fix
either.

## What this means for the hunt

- **Size: answered, with an input.** The width's stiffness sets a tangle's size, as Brennan guessed.
- **Binding: answered, with a bigger input.** Like tangles stick only once the links carry turns of their own. Those
  link turns are the operation's own elements, but putting them on every link is our choice, not forced by the operation. In
  physics this is the electromagnetic field coupled to the coils (the abelian Higgs model).
- **But a merged electron is one tangle, not three.** Its three strands are no longer separate, so the colour reading
  (which strand is the odd one out) has nothing to hold on to. A real particle model would need the three to stay
  close without merging.

## Negative results, kept

- **The rope alone never binds (R2).** Stretchiness alone sizes tangles but can't hold like ones together.
- **Binding needs the link turns,** an added piece.
- **Merging loses the three strands,** so colour is gone in the merged electron.
- **Stretchiness doesn't size the pair-of-coils knot** (Derrick stands).
- **The balanced case drifts a little** on the grid (R4); in the continuum there is no force at λ = 1.
- **No dynamics:** relaxation only, so nothing here says how fast tangles meet or what they radiate.

## Forced fit

- **Tuned:** The width cost (λ/8)(width² − 1)² with λ chosen to set how stretchy the rope is, and the link turns, both put in by hand.
- **Against:** Tangles that hold a size, the miss of 4.4.29.7.
- **Where it broke:** The rope alone never binds (R2), and stretchiness doesn't size the pair-of-coils knot (Derrick stands).

## Assumptions

- Flat square grid (61 × 61, spacing 0.5), relaxation by steepest descent, the edge held at the starting pattern.
- The width cost (λ/8)(width² − 1)² is put in by hand; the operation fixes the misfit, not this term.
- R3–R5 put a law turn on every link and use the quadratic field cost ½(h²B)² (charge e = 1). Both are choices.
- Energies are compared on the same grid; the double tangle is the n = 2 vortex, not two cores relaxed together.
- The electron is three +1 tangles in a plane, a flat stand-in for Bilson-Thompson's three ribbons.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Width cost and core size ∝ 1/√λ | known: Ginzburg–Landau 1950 |
| Vortex lattices in type II, clumping in type I | known: Abrikosov 1957 |
| No force at the balance point, energy π per turn | known: Bogomolny 1976; de Vega and Schaposnik 1976; Taubes 1980 |
| Like vortices attract below λ = 1, repel above | known: Jacobs and Rebbi 1979 |
| Link turns and the plaquette cost | known: Wilson 1974 |
| Knots need a fourth-order term to have size | known: Derrick 1964; Skyrme 1961; Faddeev and Niemi 1997 |
| The link turn as a law element at k = i; stretchiness as the answer to the particle list's binding miss | reframing (ours) |

## Files

- `checks.py` (R1–R5, about 25 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/sr1_stretchy_rope.png`
- `SHA256SUMS`
