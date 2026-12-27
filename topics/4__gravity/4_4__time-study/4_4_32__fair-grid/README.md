# A whole-number grid fair to every observer, and curvature from order and counting (Dec 24, 2026)

**Tree [4.4.32-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.25](../4_4_25__cell-unit/README.md) (a cell of the log is a unit of spacetime), [4.4.27](../4_4_27__random-cells/README.md) (random cells lose the waves) and [4.2.3](../../4_2_3__curved-space/README.md) (curved space from counting)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/README.md), not a logarithm (written
> ln). "Grid" means a plain repeating grid (a lattice): the whole-number combinations of a few fixed steps. The "size" of
> a step is T² − X² (time squared minus space squared), which every observer agrees on. "Fair" is defined in step 1.
> "Order" is which event came first. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Two whole-number grids seen by three observers: the square grid collapses into a line, the golden grid stays spread out](figures/fg1_two_grids.png)

**What this is.** The order of events fixes the shape of a spacetime, all but its scale, and counting events can supply the
scale (both known). The hard part has been a set of events that is fair to every observer. This page tests a whole-number grid
for that job, asks whether the self-writing log still runs on it, and recovers curvature from order and counts alone. Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **19 of 19 pass** in about 20 s (numpy only). Pictures:
[`figures.py`](figures.py). The whole-number facts under the argument are proved in [`lean/`](lean/Lean_4_4_32__FairGrid.lean).

## The answer first

1. **A whole-number grid can be fair to every observer.** The test is one line: no step of the grid may lie on a light ray, nor
   come as near one as you like. Such grids exist with one, two and three directions of space, and for plain grids never with four or
   more.
2. **The price is exact light.** The log's perfect light waves need steps along light rays, which are the steps a fair
   grid can't have. The log still runs there and still undoes exactly, but its waves are slower than light.
3. **Curvature comes out of order and counting.** On a curved spacetime whose events are whole-number points, the count and
   the share of ordered pairs give the curvature back to within one percent (1.001 ± 0.008 times the known value).

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| The fair grid | **Passes for counting**, up to a bounded wobble, in 1, 2 and 3 space directions | **Doesn't pass yet**: no exact light waves; two side-by-side writes give the same values in either order, which is only half of the pair test |
| Curvature from order and counts | **Passes**: order and counts are the same for everyone | **Not tested**: no waves were put on the curved events |

**Is it a lead worth following? Yes.** Order plus counting now works on events that are deterministic and made of whole numbers. What is
missing is named at the end: a way to carry light, and a rule for where events get written. **It does not give
Einstein's equations, and it does not explain why space has three directions.** It bounds grids.

## The journey

### 1. What "fair" has to mean

A regular grid looks regular to one observer. To a fast one it is squashed along one light ray and stretched along the other, and
empty gaps open ([4.4.25](../4_4_25__cell-unit/README.md)). Random events avoid that (Bombelli, Henson and Sorkin), but on
them the log lost its waves ([4.4.27](../4_4_27__random-cells/README.md)). So the question is whether an orderly set can be fair.

**Fair:** there is one bound, good for every observer, on how far the count in a causal diamond strays from its volume, and that
bound shrinks compared with the volume as the diamond grows. In particular no observer finds large empty regions.

### 2. A grid from the golden ratio

Take the numbers a + b·φ with a, b whole and φ² = φ + 1. The other root of that equation is φ′ = 1 − φ. Place an event at the
light coordinates (a + bφ, a + bφ′). *Equation:* the step's size is (a + bφ)(a + bφ′) = a² + ab − b², a whole number, and it is never 0.
*Shape:* no step lies on a light ray, and all steps stay outside the curves "size = ±1". Multiplying by φ² stretches one light direction
and shrinks the other by the same factor, so it is a boost, and it lands the grid exactly on itself (F1). Every observer therefore
sees one of a short, closed list of views: speed up by a rapidity of 0.96 and the same view comes back.

![How far the count misses: the square grid gets worse with speed, random events miss by 32, the golden grid by about 1](figures/fg2_fair_count.png)

In regions of 1000 events the golden grid misses by about 1 at every speed; random events miss by 32, and the square grid
by more than 1000 at rapidity 5 (F2). It is also the fairest of its kind: by Hurwitz's theorem no grid with one event per unit area keeps its
steps further from the light rays. In the operation's terms φ is the turn with trace 1 and determinant −1, whose discriminant 5 is the
smallest positive one that isn't a square.

**This grid is not new.** Aslanbeigi and Saravani drew it in 2014 (as steps, without naming φ) and saw its count beat random events in
1 + 1. They argued that this should not last in more directions. That is where the next step differs.

### 3. More directions: one argument for all of them

**A grid is fair exactly when the sizes of its steps stay away from 0.** The argument is the same in every number of directions.

- *If they do:* a step's size is the same for everyone, and its length on anyone's map is at least the square root of its size. So no
  observer sees two events closer than a fixed distance. A boost keeps volume, so there is always one event per unit of volume. Events that can't be crowded in one
  direction, at a fixed density, can't be spread far apart in another (Minkowski's second theorem). So every observer sees a grid built from steps
  of bounded length, and the count can only go wrong near the edge of a region: by at most a constant times volume^((D−1)/D), where D counts time too.
- *If they don't:* take a step whose size is nearly 0. Some observer sees it as nearly no step at all. Events crowd along it, the density is
  fixed, and so arbitrarily large gaps open in another direction.

So the question becomes one about whole numbers: which size rules never give 0?

![The longest step an observer needs: it grows a thousandfold on the cubic grid and stays below 2.1 on the fair ones; a list says 1, 2, 3 directions yes, 4 or more never](figures/fg3_more_directions.png)

- **Two and three directions: yes.** Sizes 3t² − x² − y² and 7t² − x² − y² − z² are never 0. If one were, all its entries could be
  divided by 3 (or by 2) for ever (F3). No observer up to rapidity 8 needs a step longer than 2.1 on these grids, where the cubic
  grid needs 2108 (F4). In 3 + 1 at volume 6000 they miss by 12 to 15 events where random events miss by 77 (F5).
- **Four directions or more: never.** With five or more unknowns every whole-number size rule that has both signs gives 0
  somewhere (Meyer 1884; F7 shows the simplest family). If the rule isn't a multiple of a whole-number one, its values come as near 0
  as you like as soon as there are three unknowns (Margulis 1987).

So plain grids fair to every observer exist in 1 + 1, 2 + 1 and 3 + 1 and in nothing larger. This **does not** derive three directions of space:
one and two are also allowed, spacetime need not be a grid, and patterns that never repeat (quasicrystals) are not covered.
Those can have fair symmetry in any number of directions.

**A miss, kept.** Seen exactly from one of its own rest frames, the 3 + 1 grid lies in flat layers. A diamond standing square to
the layers is counted worse than random events would, by about 2.5 times the square root of its volume, at every size tried (F6). The bound above
still holds and the share still goes to 0. But the grid has rest frames, an endless family of them with none preferred. Random events
have none at all.

### 4. Do the log's waves run on it?

![On the square grid a light ray runs from event to event; on the golden grid it never meets a second event](figures/fg4_no_light_step.png)

The log writes a new value from the ones just before it, L(new) ∘ L(old) = L(left) ∘ L(right), and in 1 + 1 that carries light waves of any
shape exactly, because light runs from cell to cell.

- **Exact light is out.** On a fair grid a light ray meets at most one event (W1). A linear rule that every light wave f(T + X) obeyed would need
  its weights to cancel light ray by light ray, and with one event on each ray all the weights are 0. That holds for rules reading
  endlessly many cells too, as long as the weights add up, so rebuilding the rule from the grid's own boost doesn't get round it.
- **The log itself runs.** With the steps 1 and φ² in place of the light steps, the same rule fills the whole grid and undoes exactly.
  Its waves travel along those steps, at 45% of light speed (W2).
- **Nearly light is possible, light is not.** Any rule that reads a finite list of cells inside its past light cone has a top speed below
  light's, since each of its steps has (W3). Longer steps φ^(2n) come close fast: 75%, 89%, 96%, 98%, 99.4%. But each such rule picks one of the grid's rest frames.
- **Whole-number powers are worse off still.** With one row in between, a rule with whole-number powers whose waves neither grow nor die reads only
  one or two cells of that row, so its waves run along grid steps (W5). The general case is a known theorem about whole-number
  polynomials (Smyth 1981, Boyd 1981). This accounts for something seen earlier: past 1 + 1 the log needed a *root* of its
  neighbours to have round light cones ([4.4.25](../4_4_25__cell-unit/README.md), step 3).

**The pair test, half of it.** Writing two side-by-side cells in either order gives the same values (W4), since each reads
only its own past. That is relativity's half. An entangled pair also needs correlations stronger than any such local writing can give (Bell 1964), so the grid
log as it stands does not pass the quantum half.

### 5. Curvature from order and counting

![Whole-number points on a curved spacetime, cut by two light rays into four counted pieces](figures/fg5_whole_number_curvature.png)

**A curved spacetime made of whole numbers.** The whole-number answers of x² + y² − 3z² = N lie on a curved 1 + 1 spacetime, de Sitter
space, which curves the same everywhere. Which of two events came first is again a whole-number test: subtract them and look at the sign of the size (C3).
Because 3z² − x² − y² is never 0 for a real step, step 3's argument covers these events as well.

**Reading the curvature.** Two ways, both using only order and counts.

- *The share of ordered pairs.* In flat 1 + 1 spacetime half of all pairs in a diamond are ordered. With curvature K and area V the
  share is 1/2 + K·V/36 to first order; the check uses the full curve.
- *Four pieces.* Two light rays through an event cut a diamond into future, past, left and right. *Shape:* in flat space
  the four are rectangles and **future × past = left × right**. *Equation:* with curvature K the counts obey
  (1 − e^(−κF/2))(1 − e^(−κP/2)) = (e^(κR/2) − 1)(e^(κL/2) − 1), with κ = K times the area of one event. This is
  [4.2.3](../../4_2_3__curved-space/README.md)'s rule that a count is the ruler of its corner, with the dial set to minus the curvature, used four times.

| Events | Known curvature | Found |
|---|---|---|
| Golden grid, flat (C1) | 0 | +0.0004 ± 0.009 in K·V; random events scatter 20 times more |
| Golden grid squeezed along each light direction (C2) | 0, though the density varies more than 100 times | +0.0004 in K·V |
| Whole-number de Sitter events, share of ordered pairs (C4) | 1 | 1.001 ± 0.008 |
| The same, four pieces (C5) | 1 | 1.002 ± 0.009 |
| A crowd in the middle, curvature changing from place to place (C7) | a map from −0.88 to 0.88 | the same map, typical miss 0.04, correlation 0.997 |

![Three panels: the events with a crowd in the middle, the curvature found by counting, and the known curvature; the two maps match](figures/fg6_curvature_map.png)

C2 matters: more events in one place is not yet curvature. Curvature is the part of the crowding that can't be undone by relabelling
the light rays, and order plus counts sees only that part.

**What is put in and what comes out.** Put in by hand: where the events are, and so the curvature itself (N, or the shape of the crowd). Coming out: the
curvature measured in events, with its sign, from order and counts, with no ruler or clock. Nothing here says why events would be written
that way.

## What the next steps would take

1. **A rule for where events get written.** This is the gravity step. In 1 + 1 Einstein's theory has nothing to say, so it has to be done in 3 + 1:
   recover curvature on the 7t² − x² − y² − z² grid with the known 3 + 1 counting weights (Benincasa and Dowker), then ask the log for a rule that ties the
   extra or missing events to the energy written there. Without that rule this is geometry, not gravity.
2. **Light.** Three openings: let the light values live on the light rays instead of on the events; let the reach of the rule grow with the
   wave, and count what that costs; or find a rule in which the pick of rest frame can't be seen.
   [4.4.33](../4_4_33__paths-and-frames/README.md) follows this up: near-light signals can be had, and finitely many paths (through time) always bring a rest frame, but it can be a local one.
3. **Patterns that never repeat.** They escape the limit of step 3. Do they carry waves better?
4. **The size of the miss in 3 + 1.** Averaged over the grid's frames, F5 suggests that the squared miss grows more slowly than the volume. That
   would go against a 2014 conjecture that nothing does better than random events in 3 + 1. It is a number to prove, not a proof.
5. **Lean.** Write the descent of F3 as an induction.

## Assumptions

- Flat or fixed curved spacetime, given in advance. No event reacts to another.
- "Fair" is about counts in causal diamonds. Other measures can still see a frame: the longest chain of events between two
  events of the golden grid depends a little on direction.
- Light speed in the grids' own units (√3 and √7 steps of space per step of time) is put in by hand, as are the grids.
- The step from "sizes stay away from 0" to "fair" uses Minkowski's second theorem; the limit at four directions uses Meyer's and Margulis's.
  All three are cited, not proved here.
- W1's argument is for linear rules in 1 + 1. W3 is for rules that read only their past light cone.
- F2, F4 to F6 and C1 to C7 are numerical checks. F1 and F3 are exact. In C4 and C5 events are sorted by light coordinates; C3 checks that this
  is the whole-number order. Left and right can be told apart from the order only up to swapping them, which doesn't change the formula.
- The four-piece formula assumes constant curvature inside the diamond.

## Known vs new

| Piece | Status |
|---|---|
| The order of events fixes the geometry up to scale; counting supplies the scale | Known (Hawking, King and McCarthy 1976; Malament 1977; Bombelli, Lee, Meyer and Sorkin 1987) |
| Random events pick no frame | Known (Bombelli, Henson and Sorkin 2009) |
| Grids that a boost maps onto themselves; the 1 + 1 example of step 2 and its counts | Known (Schild 1949 for cubic grids; Saravani and Aslanbeigi 2014) |
| Patterns that never repeat, with boost symmetry, and first counts on them, also in 3 + 1 | Known (Boyle and Mygdalas 2026; Mygdalas's 2026 thesis, whose abstract reports evidence that they beat random events) |
| Minkowski's second theorem, Hurwitz's, Meyer's and Margulis's theorems; compactness from size rules that never give 0 | Known mathematics |
| **Plain grids fair to every observer exist in 1 + 1, 2 + 1 and 3 + 1 and in nothing larger, by one argument; 7t² − x² − y² − z² as a 3 + 1 example** | The parts are known; put together for spacetime, not found in print in a short search |
| **Fair grid and exact light waves exclude each other; the log's rule on φ-steps, with exact undo, below light speed** | Not found in print; the argument is elementary |
| Whole-number wave rules run along grid steps | Known theorem (Smyth 1981; Boyd 1981); its reading for the log is ours |
| Whole-number points on a de Sitter hyperboloid | Known (Aicardi 2007; their even spread is due to Duke 1988) |
| Curvature from counting chains and layers | Known (Benincasa and Dowker 2010; Roy, Sinha and Surya 2013) |
| **Curvature read off deterministic whole-number events, and the four-piece rule** | Not found in print; the geometry under it is known |

The search was short, and chapter 11 of Mygdalas's thesis, where the counts are, could not be opened, only its abstract and outline. Anyone
building on the bold rows should read it first.

## Sources

- S. W. Hawking, A. R. King, P. J. McCarthy, "A new topology for curved space-time…", J. Math. Phys. 17 (1976) 174; D. Malament, "The class of continuous timelike curves determines the topology of spacetime", J. Math. Phys. 18 (1977) 1399.
- L. Bombelli, J. Lee, D. Meyer, R. Sorkin, "Space-time as a causal set", Phys. Rev. Lett. 59 (1987) 521.
- L. Bombelli, J. Henson, R. Sorkin, "Discreteness without symmetry breaking: a theorem", Mod. Phys. Lett. A 24 (2009) 2579.
- M. Saravani, S. Aslanbeigi, "On the causal set–continuum correspondence", Class. Quantum Grav. 31 (2014) 205013, [arXiv:1403.6429](https://arxiv.org/abs/1403.6429) (read online).
- L. Boyle, S. Mygdalas, "Spacetime quasicrystals", [arXiv:2601.07769](https://arxiv.org/abs/2601.07769) (2026); S. Mygdalas, thesis, [arXiv:2610.09855](https://arxiv.org/abs/2610.09855) (2026; abstract and outline read).
- A. Schild, "Discrete space-time and integral Lorentz transformations", Canad. J. Math. 1 (1949) 29.
- A. Meyer, "Mathematische Mittheilungen", Vierteljahrsschr. Naturforsch. Ges. Zürich 29 (1884) 209; G. A. Margulis, on the Oppenheim conjecture (1987).
- C. J. Smyth, "A Kronecker-type theorem for complex polynomials in several variables", Canad. Math. Bull. 24 (1981) 447; D. W. Boyd, "Kronecker's theorem and Lehmer's problem for polynomials in several variables", J. Number Theory 13 (1981) 116.
- F. Aicardi, "Symmetries of quadratic forms classes and of quadratic surds continued fractions, part I", [arXiv:0708.1571](https://arxiv.org/abs/0708.1571); W. Duke, "Hyperbolic distribution problems and half-integral weight Maass forms", Invent. Math. 92 (1988) 73.
- D. Benincasa, F. Dowker, "The scalar curvature of a causal set", Phys. Rev. Lett. 104 (2010) 181301; M. Roy, D. Sinha, S. Surya, "The discrete geometry of a small causal diamond", Phys. Rev. D 87 (2013) 044046, [arXiv:1212.0631](https://arxiv.org/abs/1212.0631).
- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics 1 (1964) 195.

## Files

- [`fairgrid.py`](fairgrid.py): the grids, boosts, counting, the whole-number curved events and the two curvature readings.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): F1 to F7 (fairness), W1 to W5 (waves), C1 to C7 (curvature).
- [`figures.py`](figures.py) → [`figures/`](figures/): fg1 to fg6, drawn with Pillow.
- [`lean/Lean_4_4_32__FairGrid.lean`](lean/Lean_4_4_32__FairGrid.lean): the golden boost, the remainders behind F3 and the four corners, in core Lean.
