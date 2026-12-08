# Does a dial that pushes back give time a direction? (what general relativity says, and the operation's answer)

**Tree [4.4.23-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 0.7 (the slope-intercept view) · follows [4.4.22](../4_4_22__written-dial/), [4.4.21](../4_4_21__written-edge/) and [4.4.20](../4_4_20__grown-helix/)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/), not a logarithm. "Climb" is
> ln|m| of a slope m ([4.4.20](../4_4_20__grown-helix/)). "Two-way dial" is this page's name for a dial that is
> written by the content and also steers it. "Carry" is how a value is taken from one dial to another. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Geometry and content moving each other: a pulse of content travels; a curved patch of dial leaves as two waves at the write speed; where the dial's waves cross the content, they change it](figures/ga2_geometry_and_content_move_each_other.png)

**Status: open.** Dec 1, 2026. Asked by Brennan on a voice call. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **11 of 11 pass** (exact fractions and integers mod a prime, one run in floating
point; under a second). Numbers in [`results.json`](results.json). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/) ga1 to ga3. Hashes: [`SHA256SUMS`](SHA256SUMS). Proved in Lean (core Lean, no mathlib) in
[`Lean_4_4_23__TwoWayDial.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_23__TwoWayDial.lean): the
duality, every write undoing, the rule being its own time reverse, one dial in giving one dial out, and the dial pushing
back on the climb (T1, T4 to T7). Claim C35 in [CLAIMS.md](../../../../docs/CLAIMS.md).

## The answer first

**No. A dial that pushes back does not give time a direction, and general relativity says the same thing.**

1. **General relativity's equations have no arrow either.** Einstein's equations read the same with time run backward:
   matter curves space and space moves matter in both directions alike. Its arrow comes from outside the equations, from
   the universe *starting* smooth (the Past Hypothesis; Penrose's Weyl curvature hypothesis), after which gravity's
   clumping makes structure grow.
2. **The operation can have the two-way coupling.** The simplest version needs nothing new but a choice of how a value is
   carried between dials: carry the value, not the slope. Then the rule is the operation twice, with value and dial trading
   places: the content is composed on the geometry's dial, and the geometry is composed on the content's value as the
   dial. The dial now steers the climb (proved), every write undoes (proved), and one dial in gives back the plain law
   and the wave log of 4.4.20 (proved).
3. **It has no arrow, more plainly than 4.4.22.** The rule is its own time reverse: the record read backward obeys the
   same rule with nothing undone and nothing mirrored (proved). Two-way coupling doesn't add a direction; it removes the
   mirror that 4.4.22 needed.
4. **The operation doesn't copy general relativity's way out either.** Started smooth, the two-way log does not clump: at first
   order the content and the dial are two free waves that ignore each other, and in runs the dial's ripples grow by the
   same amount with or without content (checked). So even the "start smooth" route gives no arrow from this rule.

**What this rules out, kept as a bound:** two-way coupling is not the missing ingredient for time's arrow. As far as
this work has found, the arrow still comes only from uneven memory ([4.4.21](../4_4_21__written-edge/)) or from a
boundary condition put in by hand, exactly the two places physics puts it.

## How it came up

On a call, after [4.4.22](../4_4_22__written-dial/) showed that a dial written by the log runs one way (the climb drags
the dial, the dial never pushes back, and no arrow appears), Brennan asked whether the evolving dial gives time a
direction, then: "can we look at general relativity for that answer?" General relativity is the obvious place to look:
its geometry is not a fixed stage, it is moved by matter and moves matter in turn ("matter tells space how to curve,
space tells matter how to move", in Wheeler's line). If anything in the axioms should produce an arrow from coupling, a
two-way dial should.

The test, set before starting: (1) how does general relativity get its arrow; (2) give the dial a push back on the climb
in the simplest way the operation allows; (3) does a direction appear, is everything still undoable, and do the old results
return when the dial is fixed? Report a no plainly.

## Step 1: where general relativity's arrow comes from

This is known physics; the page only points to it.

- **The equations are time-symmetric.** Einstein's field equations are unchanged under t → −t; the time reverse of any
  solution is a solution (an expanding universe reversed is a collapsing one). So the arrow is not in the dynamics.
- **The Past Hypothesis.** The usual account puts the arrow in a boundary condition: the universe began in a state of very
  low entropy (Boltzmann; Feynman, *The Character of Physical Law*, 1965, ch. 5; D. Albert, *Time and Chance*, 2000).
- **Penrose's Weyl curvature hypothesis.** Penrose made it gravitational: at the initial singularity the Weyl curvature
  (the part of curvature that lets matter clump and carries gravitational waves) was zero, while at final singularities
  it is not (R. Penrose, "Singularities and time-asymmetry", in *General Relativity: An Einstein Centenary Survey*,
  1979; *The Road to Reality*, 2004, ch. 27 to 28). A smooth start is a low-entropy start for gravity.
- **Gravitational clumping.** For self-gravitating matter, the high-entropy state is clumped, not spread out
  (self-gravitating systems have negative heat capacity: D. Lynden-Bell and R. Wood, MNRAS 138, 495, 1968;
  T. Padmanabhan, Phys. Rep. 188, 285, 1990). So from a smooth start, entropy grows as structure forms, and that growth is
  the arrow we see.
- **Two-headed arrows.** If the dynamics are symmetric and the start is the smoothest moment, structure grows away from
  it *both* ways, giving two arrows pointing away from one slice (S. Carroll and J. Chen, hep-th/0410270, 2004;
  J. Barbour, T. Koslowski and F. Mercati, "Identification of a gravitational arrow of time", PRL 113, 181101, 2014, the
  Janus point, already on this repo's call notes).

So general relativity's lesson for the operation is two-fold: two-way coupling alone gives no arrow; an arrow needs a smooth
start *plus* dynamics that clump. The rest of the page tests both halves on the operation.

## Step 2: how a dial can push back

### A wall to get round first: one composition can't do both (T3)

[4.4.22](../4_4_22__written-dial/) found that slopes multiply under any composition, so in any rule made of the operation's
compositions the climb runs by itself. The mirror fact is just as simple: compose things that all sit on one dial and
the result sits on that dial, so the dial can't move ([`same_dial`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_22__WrittenDial.lean)).
So in a single composition the dial either moves (whole maps on their own dials, climb alone) or steers (everything on
one dial, dial frozen), never both. A two-way rule needs **two moves per write**: one that lets the geometry act on the
content and one that lets the content act on the geometry.

### Which way to carry a value between dials (T2)

To compose a neighbour's value on my dial, it has to be carried from its dial to mine. Changing units (a → s·a, every
k → k/s) is a symmetry of the operation, and every carry of the form a → a·(k_from/k_to)^p respects it. Only p = 1 keeps the
slope 1 + k·a, and keeping the slope is exactly 4.4.22's rule. **Every other carry lets the dial reach the climb.** The
simplest is p = 0: carry the value as it is.

![A: with every entry's slope held fixed, the next slope ignores the cell's dial in the one-way rule and follows it in the two-way rule. B: the carry a → a·(k_from/k_to)^p for two pairs of dials; only p = 1 keeps the slope](figures/ga1_the_dial_pushes_back.png)

This is what geometers call a connection: a rule for comparing things at different places. 4.4.22 said push-back would
need one. The operation doesn't pick it (any p passes the unit test), so p = 0 is a choice, and it is the one input this page
adds.

### The rule: the operation twice, value and dial trading places (T1)

The slope 1 + k·a is symmetric in k and a: the element a on dial k and the element k on dial a are the same map's slope,
and dials compose by the operation with a value as the dial, (1 + a·k)(1 + a·j) = 1 + a·(k ∘_a j). That gives the second move
for free. Each cell holds a value a and a dial k, and each write is:

  **values:** a_i(t+1) = a_{i−1}(t) ∘ undo(a_i(t−1)) ∘ a_{i+1}(t), composed on the cell's dial k_i(t);
  **dials:** k_i(t+1) = k_{i−1}(t) ∘ undo(k_i(t−1)) ∘ k_{i+1}(t), composed on the cell's value a_i(t) as the dial.

The content moves on the geometry's dial; the geometry moves on the content's dial. Wheeler's two clauses are one rule
with the two letters swapped. Nothing here is new except the carry: both halves are 4.4.20's self-writing log.

## Step 3: the tests

**Push-back works (T5).** Change one cell's dial and value together so its slope stays the same and no other entry
changes: in 4.4.22 the next slopes can't change, here they change every time (200 of 200 random rows). The dial moves at
every cell on every write. Proved in Lean on a two-line example (`climb_feels_dial`: same slopes everywhere, dial 1 or
2, next lift 4 or 9).

**Every write undoes (T4).** Each half is the operation on a single dial, which is a commutative group, so the old entry is the
new one undone against its neighbours: o = (l ∘ r) ∘ undo(n). Running the rule from the last two rows of a 150-write
record gives the first two back exactly (`write_relation`, `reads_back`).

**Old results come back (T7).** One dial everywhere: the dial half gives k ∘ undo(k) ∘ k = k, so the dial never moves,
and the value half is exactly the 4.4.20 log (`fixed_dial_stays`, `fixed_dial_write`). No content (every value 0): the
dials compose on dial 0, so they add and obey the grid wave equation by themselves, waves of geometry in empty space.
Flat (every dial 0): the values obey the same wave equation, 4.4.22's flat case. Figure ga2, A shows the uniform case:
the pulse just travels.

**The light cone (T8).** A change to one cell reaches exactly one more cell per write, both ways.

**What the moving geometry does (figure ga2).** Put a curved patch of dial into a smooth background and send a pulse of
content at it. The patch leaves as two waves at the write speed (C), and wherever those waves cross content they change
it (B, the difference from the same run with the dial never written). Geometry moves content and content moves geometry.

**No arrow (T6).** Each half says new ∘ old = left ∘ right on one dial. That is symmetric in new and old, so the record
read backward, with nothing undone and nothing mirrored, obeys the same rule (`time_symmetric`). In 4.4.22 a reversal
needed every entry undone, and with varying dials a left-right mirror too; here it needs neither. Two-way coupling makes
the rule *more* plainly time-symmetric, which is exactly the situation of Einstein's equations.

### General relativity's way out, tried: a smooth start (T9, T10)

If the arrow is not in the rule, general relativity says look at the start: begin smooth and let gravity clump. So start
the two-way log from a smooth slice (rows 0 and 1 equal, so by T6 the history is the same in both time directions) with
small ripples, and ask whether the push-back makes structure grow.

![A: spread of the climb, both time directions from a smooth slice, with and without push-back. B: the dial's ripples with and without content; dashed, with the grid's two marginal modes removed, they come back every 64 writes](figures/ga3_smooth_start_no_clumping.png)

- **At first order the halves don't talk (T9).** Around a uniform state, to first order both halves are the plain grid
  wave equation, uncoupled; the push-back only starts at second order (the error of the free-wave prediction falls
  100-fold when the ripple falls 10-fold, exact). Small ripples just travel. There is no first-order instability, which
  is what gravitational clumping (the Jeans instability) is.
- **No clumping in runs (T10).** Over 200 writes the climb's spread grows about the same with and without push-back
  (within 10%), and the dial's ripples grow by the same factor (27.6, 27.6, 27.7) whether the content ripple is 0, 0.02
  or 0.1. Content does not make the geometry clump. The growth that is there is the grid's own: the wave equation on a
  grid at the write speed has two marginal modes (the mean and the checkerboard) that grow linearly. Take them out and
  the dial's ripples stay under 6.9 times their start and come back to it every 64 writes (half the ring): waves passing
  and returning.
- **A miss, kept.** A first try (in the scratch work, not on the page) used a source term, the dial multiplied by a power
  of the content's slope. It blew up within about 50 writes for every power tried and was a hand-made choice anyway; the
  duality rule replaced it.

So the "spread grows away from the smooth slice, both ways" picture of figure ga3, A is there, but it is the grid, not
gravity, and it is the same with the push-back switched off. **General relativity's route to an arrow (smooth start plus
clumping) does not go through on this rule.**

### And a correction to 4.4.22: a dial per pair of directions doesn't escape the bound (T11)

4.4.22's next idea was a dial on each pair of directions (maps of the plane, matrix slopes), on the guess that only the
determinant would run alone. That guess was wrong: the slope of a composite is the product of the matrices, so the
*whole* matrix runs alone under any rule made of compositions (checked: same matrix seeds, different intercepts, the
matrix fields agree at every write). A dial per pair of directions still needs a carry like T2's to push back. 4.4.22's
"what's open" item 1 now points here.

## What this means

**The answer to Brennan's question is no, and the reason is the same as in general relativity.** A rule in which geometry
and content move each other, built from the axioms and undoable at every step, is its own time reverse; so are Einstein's
equations. The direction we see is not in the coupling.

**What the addition explains that it wasn't built for:** the two-way rule was built only to let the dial push back, but
it shows *why* the earlier rules needed a mirror for time reversal (4.4.22: maps from different dials don't commute) and
this one doesn't (each half lives on one dial, which commutes). And the a ↔ k duality, which the operation had all along,
turns out to be the whole of Wheeler's two-clause slogan: the same rule, letters swapped.

**What it bounds:** two-way coupling is not where the arrow is. General relativity's other ingredient, clumping from a
smooth start, is absent here at first order. So the arrow, if the operation has one, has to come from where 4.4.21 found it
(uneven memory) or from a start condition, and the question "what makes the operation decide where each new entry is written"
is still the open one.

**Does it open a lead?** A small one: the push-back is second order, so whether it attracts (clumps) or repels at large
ripples is not settled; T10 only shows it doesn't at small ones, and large ripples run into the walls (1 + k·a = 0). The
honest status is that this rule is a working two-way toy with no arrow and no clumping; a rule that clumps at first order
would need a carry with p ≠ 0 that couples at first order, which is untried.

## What's open

1. **A carry that couples at first order.** With p = 0 the push-back is second order. Other carries (p ≠ 0, 1) or carries
   that depend on lifts might couple at first order and clump. Untried.
2. **Large ripples.** Does the second-order push-back attract or repel? Runs at ripple 0.2 hit the walls within 300
   writes; a projective treatment of walls (4.4.22, item 5) would be needed to follow them.
3. **Uneven memory on the two-way rule.** Combine 4.4.21's arrow (an uneven write rule) with the two-way dial: does the
   direction then show in the geometry too?
4. **The whole-matrix bound in Lean.** T11 is the textbook homomorphism fact, checked here; not written in Lean.

## Assumptions

- **Maps and dials.** An element a on dial k is the map y = (1 + k·a)x + a. Each cell carries a value and a dial as two
  numbers; reading the dial as geometry (flat at k = 0) follows the trunk pages and is a reading.
- **The carry.** Values are carried between dials unchanged (p = 0). The operation does not choose this; it is the one input
  added. The unit symmetry (T2) allows any p.
- **The write rule.** Both halves are the 4.4.20 symmetric write on a ring of cells. Exact checks use integers mod the prime
  1,000,003 and exact fractions; undos need 1 + k·a ≠ 0 (away from walls), asserted in the checks and passed in as an
  explicit inverse in Lean.
- **What is checked how.** T1, T4, T5 (one example), T6 and T7 (the dial half) are proved in Lean over any commutative
  ring. T2, T3, T8, T9 and T11 are exact checks on random and chosen examples; T10 is a floating-point run (5 seeds,
  128 cells, 200 writes). The readings (connection, Wheeler's slogan, clumping as the Jeans instability) are readings.
- **General relativity.** Step 1 reports published physics; nothing there is ours.

## Known vs new

| Claim | Status | Where |
|---|---|---|
| Einstein's equations are time-symmetric; the arrow is put in by a low-entropy start (Past Hypothesis), made gravitational by Penrose's Weyl curvature hypothesis; self-gravitating matter's high-entropy state is clumped | known (Penrose 1979, 2004; Albert 2000; Lynden-Bell and Wood 1968; Padmanabhan 1990) | Step 1 |
| Two arrows pointing away from a smoothest moment in time-symmetric dynamics | known (Carroll and Chen 2004; Barbour, Koslowski and Mercati 2014) | Step 1 |
| A second-order rule x(t+1)·x(t−1) = F(x(t)) in a commutative group is reversible and time-symmetric | known (Fredkin's reversible second-order construction; Toffoli and Margolus 1987) | T4, T6 |
| The linear part of an affine map is a homomorphism, so matrix slopes run alone | known (textbook) | T11 |
| A connection is needed to compare quantities at different places | known (differential geometry) | T2 |
| The value-dial duality as the second half of a write; the carry family and "only p = 1 keeps the slope"; the two-way rule, its undo, its exact time symmetry, one dial in giving the plain law; no first-order coupling and no clumping from a smooth start; the correction that the whole matrix runs alone | **ours**; T1, T4 to T7 proved in Lean, the rest checked here (claim C35) | T1 to T11 |

## Sources

- R. Penrose, "Singularities and time-asymmetry", in S. W. Hawking and W. Israel (eds.), *General Relativity: An Einstein
  Centenary Survey* (Cambridge, 1979); *The Road to Reality* (Cape, 2004), ch. 27 to 28.
- D. Z. Albert, *Time and Chance* (Harvard, 2000). R. P. Feynman, *The Character of Physical Law* (MIT Press, 1965), ch. 5.
- D. Lynden-Bell and R. Wood, "The gravo-thermal catastrophe in isothermal spheres", MNRAS 138, 495 (1968).
  T. Padmanabhan, "Statistical mechanics of gravitating systems", Phys. Rep. 188, 285 (1990).
- S. M. Carroll and J. Chen, "Spontaneous inflation and the origin of the arrow of time", hep-th/0410270 (2004).
- J. Barbour, T. Koslowski and F. Mercati, "Identification of a gravitational arrow of time", PRL 113, 181101 (2014).
- T. Toffoli and N. Margolus, *Cellular Automata Machines* (MIT Press, 1987), for reversible second-order rules.
- J. A. Wheeler, *Geons, Black Holes and Quantum Foam* (Norton, 1998), for "spacetime tells matter how to move".
- In this repo: [0.7](../../../0__trunk/0_7__slope-intercept/), [4.2.2](../../4_2_2__gr-bridges/),
  [4.4.20](../4_4_20__grown-helix/), [4.4.21](../4_4_21__written-edge/), [4.4.22](../4_4_22__written-dial/).

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 11 checks, T1 to T11 |
| [`checks_output.txt`](checks_output.txt) | their saved output |
| [`results.json`](results.json) | the same, as data |
| [`figures.py`](figures.py) | draws the pictures |
| [`figures/`](figures/) | ga1 the dial pushes back, ga2 geometry and content move each other, ga3 smooth start, no clumping |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
