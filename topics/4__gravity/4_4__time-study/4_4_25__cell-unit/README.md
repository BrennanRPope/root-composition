# Can one cell of the self-writing log be the length unit?

**Tree [4.4.25-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.20](../4_4_20__grown-helix/) (the self-writing log) and [4.5.5](../../4_5_5__spin-networks/) (claim C46, the operation adds no length unit)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/) and [4.4.20](../4_4_20__grown-helix/),
> not a logarithm (written ln here). A "cell" is one site of that log at one tick; seen in spacetime it is the small
> diamond between the events just before and just after it. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![One cell is a small patch of spacetime; a boost squashes it along the light lines and keeps its area](figures/cu2-cell-is-a-patch.png)

**Status: open.** Dec 1, 2026. Question: should the theory have a length unit? The position taken is that the operation
shouldn't carry one, and that a cell of the self-writing log might. This page tests that, together with the hunch that the
length might be a spacetime quantity, not just a space quantity. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **10 of 10 pass** in about a tenth of a second. Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/) cu1 to cu5. Helpers: [`cellunit.py`](cellunit.py). Hashes: [`SHA256SUMS`](SHA256SUMS). Lean:
[`Lean_4_4_25__CellUnit.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_25__CellUnit.lean) (4 theorems).
Claims C52 and C53 in [CLAIMS.md](../../../../docs/CLAIMS.md).

## The result first

**One cell works as a unit, and the hunch is right about what kind: it is a unit of spacetime, not of space. In
1+1 no wave can see the cell at all, every wavelength moving at exactly one cell per tick, and a change of frame squashes
the cell while keeping its spacetime area. Counting cells measures spacetime area in every frame. That is causal-set
theory's bet (number of events = spacetime volume), and it buys Sorkin's known estimate of the cosmological constant's
size.**

**What the cell can't do: the operation doesn't fix how big it is (that still needs ħ and G, giving the Planck length). On a
regular grid it shows a frame and, with two or three space directions, a direction: signals fill a diamond, not a circle.
And one free value per Planck cell holds far more than a black hole of that size can.** The first is C46 again, the
second points to random rather than regular cells, and the third says information can't live one value per cell.

**Does it open a lead? Yes, a modest one we didn't build:** if the log's cells are a spacetime volume, the operation's
self-writing log and causal sets meet, and the open question becomes how the log can be written on randomly placed cells.
That is where 4.4.24's down-sets (on a branch) and Rideout–Sorkin growth already point.

## Step 1. In 1+1, no wave sees the cell

![The self-writing log carries a one-cell spike and a broad bump unchanged](figures/cu1-no-wave-sees-the-cell.png)

The log of [4.4.20](../4_4_20__grown-helix/) writes each new value by the operation and its undo:
L(i, t+1) ∘ₖ L(i, t−1) = L(i−1, t) ∘ₖ L(i+1, t). In lifts m = 1 + k·L the operation is multiplication, and in ln m it is the
grid wave equation at Courant number 1. Its solutions are f(i − t)·g(i + t) for any f and g
(`GrownHelix.waves_solve`). Run by the operation itself on random shapes, the log keeps that form to 4·10⁻¹⁵ (check W1). Every
wavelength, down to two cells per wave, moves at exactly one cell per tick (cos ω = cos κ, W2).

So a ruler made of waves can't measure the cell. Grid spacing usually shows up as waves of different lengths moving at
different speeds. Here it doesn't, and that is special to one space direction at this one time step.

## Step 2. The cell is a patch of spacetime (the hunch)

A cell is one step of space and one tick of time together, the diamond between the events just before and just after it.
In light-line coordinates u = t + x and v = t − x its size is u·v. A boost of rapidity η stretches u by e^η and shrinks v
by e^−η. The product stays (Lean: `CellUnit.patch_kept`).

| Seen at rapidity | spacetime area | proper time tip to tip | width at one time | height |
|---|---|---|---|---|
| 0 | 2 | 2 | 2 cells | 2 ticks |
| 0.7 | 2 | 2 | 0.99 | 2.51 |
| 4 | 2 | 2 | 0.037 | 54.6 |

The width and the height change with the frame; the area and the proper time don't (check P1). A length on its own
contracts, a duration on its own dilates, and a patch of spacetime is the same for everyone. So the unit that every
observer agrees on is the patch: a unit of spacetime volume, and its square root, a proper time (or proper length). The
cell is not "just a space quantity".

![Counting cells in a causal diamond gives its area in every frame; a grid gets ragged as the frame moves](figures/cu3-counting-is-area.png)

Counting agrees. Count the log's events inside a causal diamond of proper time 40 ticks, seen from frames moving at
rapidity 0 to 5. On average the count is the diamond's spacetime area in every frame (check P2). But a regular grid's count
gets ragged as the frame moves: its scatter is 0% at rest, 7% at η = 1, 131% at η = 4, once the diamond is thinner
than a cell. Random events at the same density scatter by 5% (1/√N) in every frame. This is the frame catch 4.4.20
already named, made into a number. Its fix is known: place cells at random (Bombelli, Lee, Meyer and Sorkin 1987;
Bombelli, Henson and Sorkin 2009, "discreteness without symmetry breaking").

## Step 3. More space directions: the grid shows a direction

![2-D log: speed of each wavelength by direction, and one disturbed cell filling a diamond](figures/cu4-more-directions.png)

With two or three space directions the log needs a d-th root of the composed neighbours,
L(t+1) ∘ L(t−1) = (L composed over the 2d neighbours)^(1/d). In lifts it is a geometric mean, and in ln m the grid wave
equation at its stability edge. Long waves move at 1/√d cell per tick in every direction. Shorter ones don't: along an
axis the speed falls short by (κ²/24)(1 − 1/d), along the body diagonals it is exact, and in between it follows the
formula to 0.5% (check D1).

The signal from one disturbed cell fills a diamond, not a circle (check D2; Lean: `CellUnit.reach_axis`,
`reach_diag`, `stop_diag`). Six ticks out it has gone six cells along an axis, √2 times as far as light. Along the
diagonal it stops exactly at the light circle. The 1+1 exactness of step 1 is open item 5 of 4.4.20, and here is why
it can't carry over: 1+1 needs no root.

Is that ruled out by experiment? Not at the Planck size. The grid's speed error is even in energy, with no linear term.
At 31 GeV, the top photon from the burst GRB 090510, it is 1.8·10⁻³⁷, or 4·10⁻²⁰ s of delay over the burst's
7 billion years (check D3). Fermi-LAT bounds the linear term past the Planck energy, but the quadratic one only near
10¹¹ GeV (Vasileiou et al. 2013), while this grid's quadratic scale is 7·10¹⁹ GeV. So the direction is a problem of
principle, not of data. Random cells remove it.

## Step 4. One value per cell holds too much

![A value in every cell grows with volume; what gravity allows grows with area](figures/cu5-information.png)

The log is fixed by its first two rows (`GrownHelix.writes_prev_unique`). So a region of radius R cells holds about
2 × volume free values. The most any region can hold is a black hole's entropy, area/4 in Planck units
('t Hooft 1993, Susskind 1995, Bousso 2002). Volume beats area past R = 3/8 of a Planck length in 3+1 (1/4 in 2+1, 3/4
with one row; check I1). A one-metre ball would hold 10³⁵ times too much.

So if the cell is Planck-sized, almost none of its values can be free: the free information has to sit on boundaries,
or nearly all configurations have to be unreachable. Causal sets meet the same wall and get an area law by counting links
across a horizon (Dou and Sorkin 2003). This is a bound on the log as written, kept.

## Step 5. What fixes the size

Nothing in the axioms or the log (check S1). The log's rule has no step in it: one cell per tick sets the speed, cell/tick
= c, and nothing else. The operation's dial rescales away, λ·(a ∘ₖ b) = λa ∘_{k/λ} λb, as on [0.4.4](../../../0__trunk/0_4_4__operation-at-levels/). A size
in metres needs ħ and G: ℓ_P = √(ħG/c³) = 1.616·10⁻³⁵ m. That is claim C46 from the other side.

What the spacetime reading adds is a count. If each cell is a fixed spacetime volume, the universe so far holds
N ≈ 10²⁴⁴ cells, and a count of that size jitters by √N. Sorkin's "everpresent Λ" turns that jitter into a cosmological
constant of size 1/√N ≈ 1.4·10⁻¹²² in Planck units, against an observed 2.8·10⁻¹²² (check S2; Sorkin 1991, 1997;
Ahmed, Dodelson, Greene and Sorkin 2004). A length unit alone gives no such count; a spacetime unit does. That is known
physics, not ours, and it is order of magnitude only.

## What it adds up to

| Question | Answer | Where |
|---|---|---|
| Does the operation need a length unit? | No; its dial rescales away | S1, C46 |
| Is a log cell a unit? | Yes, of spacetime: its area is the same in every frame | P1, P2 |
| Can waves see it? | Not in 1+1; with more directions, short waves can | W1, W2, D1 |
| Does a regular grid pick a frame or a direction? | Yes (ragged counts; a diamond-shaped signal); random cells don't | P2, D2 |
| How big is it? | The operation can't say; ħ and G say ℓ_P | S1 |
| Can each cell hold a free value? | No, not at the Planck size | I1 |
| Does a spacetime unit explain anything else? | Sorkin's size for Λ, known | S2 |

## Assumptions

- The log is the self-writing rule of 4.4.20. In 2+1 and 3+1 it is extended by the d-th root of the composed neighbours
  (a choice; it is the standard grid wave equation at its stability edge, not forced by the operation).
- Light speed is one cell per tick in 1+1 and 1/√d cell per tick for long waves in d space directions.
- The black-hole bound is the Bekenstein–Hawking entropy A/4 in Planck units; "free values" counts real numbers as one
  each, which is generous to the log.
- The gamma-ray numbers are approximate: GRB 090510 at redshift 0.9, lookback about 7.3 billion years, top photon 31 GeV.
- Sorkin's estimate takes the past spacetime volume as H₀⁻⁴ and keeps only the order of magnitude.
- Proven in Lean: `patch_kept` and the 2-D reach (`reach_axis`, `reach_diag`, `stop_diag`). Everything else here is
  checked numerically.

## Known vs new

| Piece | Status |
|---|---|
| Grid wave equation exact at Courant number 1 in 1+1, dispersive and direction-dependent in more | Known (Courant, Friedrichs and Lewy 1928; Trefethen 1982, group velocity of difference schemes) |
| Boosts keep spacetime area; a regular lattice picks a frame, random sprinkling doesn't | Known (Bombelli, Lee, Meyer and Sorkin 1987; Dowker, Henson and Sorkin 2004; Bombelli, Henson and Sorkin 2009) |
| Number of events = spacetime volume | Known, causal sets ("order + number = geometry", Sorkin) |
| Lorentz-violation bounds from bursts | Known (Amelino-Camelia et al. 1998; Abdo et al. 2009; Vasileiou et al. 2013) |
| Volume vs area information | Known ('t Hooft 1993; Susskind 1995; Bousso 2002) |
| Everpresent Λ ~ 1/√N | Known (Sorkin 1991, 1997; Ahmed, Dodelson, Greene and Sorkin 2004) |
| Reading the self-writing log's cell as the spacetime unit, and the d-th root as what breaks exactness past 1+1 | Ours (a reframing) |

## Open

1. **Write the log on random cells.** The log's rule needs neighbours on a grid. On a causal set there are none; the
   d'Alembertian there is known (Sorkin 2007; Benincasa and Dowker 2010). Does the operation's write-and-undo have a version
   on a sprinkling, and does it stay exactly undoable? *Tried on [4.4.27](../4_4_27__random-cells/):* yes, by a
   one-to-one pairing of small diamonds that picks no frame, but some cells need values from outside and the log loses
   its waves (C62, C63).
2. **Where does the free information live?** A version of the log whose free values sit on a boundary would meet the
   area bound.
3. **Can the cell's size come from the axioms plus one physical input?** Today it needs two (ħ and G).

## Sources

- R. Courant, K. Friedrichs, H. Lewy, Math. Ann. 100 (1928) 32–74.
- L. Bombelli, J. Lee, D. Meyer, R. Sorkin, Phys. Rev. Lett. 59 (1987) 521.
- F. Dowker, J. Henson, R. Sorkin, Mod. Phys. Lett. A 19 (2004) 1829.
- L. Bombelli, J. Henson, R. Sorkin, Mod. Phys. Lett. A 24 (2009) 2579.
- G. 't Hooft, "Dimensional reduction in quantum gravity" (1993); L. Susskind, J. Math. Phys. 36 (1995) 6377;
  R. Bousso, Rev. Mod. Phys. 74 (2002) 825.
- D. Dou, R. Sorkin, Found. Phys. 33 (2003) 279.
- R. Sorkin, "Forks in the road, on the way to quantum gravity" (1997); M. Ahmed, S. Dodelson, P. Greene, R. Sorkin,
  Phys. Rev. D 69 (2004) 103523.
- V. Vasileiou et al., Phys. Rev. D 87 (2013) 122001; A. Abdo et al., Nature 462 (2009) 331.
- D. Benincasa, F. Dowker, Phys. Rev. Lett. 104 (2010) 181301.

## Files

- [`cellunit.py`](cellunit.py): the log, the cell's shape under boosts, counting, the d-dimensional log, constants.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): 10 checks (W1–W2, P1–P2, D1–D3, I1, S1–S2).
- [`figures.py`](figures.py) → [`figures/`](figures/): cu1 to cu5.
- Lean: [`Lean_4_4_25__CellUnit.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_25__CellUnit.lean).
