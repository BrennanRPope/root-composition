# Can the dial be written by the log, so the geometry moves with the dynamics?

**Tree [4.4.22-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 0.7 (the slope-intercept view) · follows [4.4.20](../4_4_20__grown-helix/) and [4.4.21](../4_4_21__written-edge/)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/), not a logarithm. "Written dial"
> is this page's name for a dial k that the log itself sets, cell by cell and write by write. "Climb" is ln|m| of a
> slope m, as on [4.4.20](../4_4_20__grown-helix/). See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![The dial written by the log: a bump of climb in a flat log splits into two pulses that carry curvature outward at one cell per write, leaving flat behind; with other intercepts the same cells are curved by other amounts, and the climbs agree exactly](figures/gd2_the_dial_written_by_the_log.png)

**Status: open.** Dec 1, 2026. Asked by Brennan after a voice call ("the difference between geometry and dynamics. I
was wanting to encompass both"). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **9 of 9
pass** (exact fractions and integers mod a prime; about 0.3 seconds). Numbers in [`results.json`](results.json).
Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) gd1 to gd3. Hashes: [`SHA256SUMS`](SHA256SUMS). Proved
in Lean (core Lean, no mathlib) in [`Lean_4_4_22__WrittenDial.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_22__WrittenDial.lean): D1 (the dial mean), D3 (one dial stays put), D5 (the slope of a write
is the product of slopes, so the climb runs alone) and D9 (the symmetric write is its own mirror). Claim C30 in
[CLAIMS.md](../../../../docs/CLAIMS.md) is a theorem; the flat and curved pictures (D8) and the rest stay checked.

## The result first

**Yes, the dial can be written by the log, and the operation already says how: write the log on whole maps y = mx + b, and
read each entry's dial off it as k = (m − 1)/b. No new rule is needed. Every write still undoes exactly, nothing is
erased, the geometry moves (every cell's dial changes on every write), changes in it travel inside the light cone, and a
cell is flat (k = 0) exactly when its climb is undone. When everything starts on one dial, the dial never moves and the
plain law and the wave result of 4.4.20 come back exactly; when everything starts flat, the values obey the wave
equation directly.**

**The catch is that the coupling runs one way. The climbs (the slopes) run by themselves as the 4.4.20 wave log, and the
dial is dragged along by them; the dial never pushes back. That is forced: slopes multiply under any composition, so in
any rule built from the operation's own compositions and undos the climb is a closed sub-log. So geometry and dynamics do come
from one rule, but not as general relativity's two-way coupling, where matter curves space and curved space moves matter.
And no arrow of time appears: with dials varying, reversing time comes paired with a left-right mirror, but some
reversal always works.**

1. **The dial of a composite is a mean (D1).** Do f (dial k1, value a1), then g (dial k2, value a2). The composite's dial
   is (k1·w1 + k2·w2)/(w1 + w2), with w1 = m2·a1 and w2 = a2, the parts of the composite's intercept each value put in.
   The dials average, weighted by content. Equal dials give the same dial back. (The same fact about walls is on
   [1.5.5](../../../1__dials/1_5_5__fractals-through-the-operation/); it is the fixed point of a composed affine map, known.)
2. **What a dial rule may look like (D2).** Changing the unit of value is a symmetry of the operation, so a dial update can only
   be k times a function of lifts. The first guess, "compose k with the entry under the operation", fails this test.
3. **A miss: the record's own dial freezes (D3).** Taking each new entry on the dial of what is written so far leaves the
   dial fixed for ever: maps on one dial commute.
4. **The log written on whole maps (D4).** Each cell's entry is a whole map with its own dial; the 4.4.20 write rule is
   used unchanged. It reads back exactly, and the dial field moves.
5. **The climb runs alone (D5).** The slope field is exactly the 4.4.20 lift log, whatever the intercepts. Checked for
   three rules, and true of every rule made of compositions and undos.
6. **The old results are special cases (D6).** One dial in, the same dial out and the 4.4.20 values; all shifts in, the
   wave equation on the values.
7. **The cone (D7).** A change of one cell's dial spreads exactly one cell per write, both ways.
8. **Flat and curved (D8).** Flat exactly where m = 1, for any intercepts. A bump of climb splits into two pulses moving at
   the write speed, with flat behind them.
9. **No arrow (D9).** Reversed and undone, the symmetric rule obeys itself; the one-sided rule obeys itself only after a
   left-right mirror as well.

## How it came up

On a voice call the assistant had told Brennan that the operation itself never changes and that dynamics sit on top of it as
write rules ([4.4.19](../4_4_19__append-only-log/) to [4.4.21](../4_4_21__written-edge/)). The self-writing log of
[4.4.20](../4_4_20__grown-helix/) uses the operation as its update rule and gives the wave equation, and the
[fluid lens](../../../5__fields/5_3_2__fluid-lens/) let k vary from place to place, but k never changed *because of* the log. Brennan:
"I'm saying the difference between geometry and dynamics. I was wanting to encompass both." Asked whether to try
letting k itself change as the log is written, so the geometry evolves along with the dynamics: "That's what I'm wanting
to do."

The model in mind is general relativity, where the geometry is not a fixed stage: matter tells space how to curve and
space tells matter how to move. Here the geometry is the dial k (flat at k = 0, curved otherwise) and the dynamics is the
log. Earlier calls set the bar: it must stay deterministic ("I think that's the key"), every write undoable (he finds a
wall that "swallows everything" repugnant), and it should, if it can, say something about time's arrow.

The test, set before starting: (1) is it still exactly undoable; (2) does an arrow appear, and from what; (3) does flat
and curved behaviour emerge; (4) does it give back the plain law and the wave result as special cases.

## The steps, including the misses

An element a on dial k is the map y = mx + b with slope m = 1 + k·a and intercept b = a
([0.7](../../../0__trunk/0_7__slope-intercept/)). Composing the maps composes the elements by the operation
a ∘ₖ b = a + b + k·ab. Read the other way, every map with b ≠ 0 sits on exactly one dial, k = (m − 1)/b, and the shifts
(m = 1) sit on dial 0. That reading is what this page leans on.

### Try 1: what does the operation say happens when dials meet? (D1)

On one dial the operation closes: compose two elements of dial k and you get an element of dial k. So the first question is
what happens when two maps from *different* dials are composed. Do f, then g:

  composite slope m1·m2,  composite intercept m2·a1 + a2,  composite dial (m1·m2 − 1)/(m2·a1 + a2).

The numerator splits: m1·m2 − 1 = k1·(m2·a1) + k2·a2. So

  **k3 = (k1·w1 + k2·w2)/(w1 + w2),  w1 = m2·a1,  w2 = a2.**

The composite's dial is the two dials averaged, each weighted by what its value contributed to the composite's
intercept (checked on 3000 random pairs, exactly). Equal dials give that dial back, which is why the plain law never moves
a dial. The weights can be negative, and then the mean lands outside the two dials (about half of random pairs did): a
mean, but not always a convex one.

![Left: two maps on dials 0.5 and 0.25, their walls at x = −1/k, and the composite with its own wall. Right: 1500 random pairs all lie on the diagonal, so the composite's dial is exactly the content-weighted mean of the two dials](figures/gd1_the_dial_is_a_mean.png)

This is the operation's own answer to "how does the geometry change when the content changes": content written from one dial
into another pulls the dial toward its own, in proportion to how much it puts in. Nothing was added to get it.

### Try 2: what may a dial rule look like at all? (D2)

Before building a rule, a test any rule must pass. Changing the unit of value, a → s·a with k → k/s, changes nothing the
law can see: every lift 1 + k·a and every composition stays the same. A rule for the next dial has to respect that, or
the same log written in metres and in feet would have different physics. So the next dial can only be the old one times
some function of lifts.

The first idea we had, "compose k with the entry under the operation" (k → k ∘ₖ a = k + a + k²a), fails at once: it adds a
dial to a value, and the same log in two units gives different lifts (checked exactly). **A miss, kept**: it rules out a
whole family of guesses. The composite dial of try 1 passes (it scales as 1/s on 200 random pairs), and so does, for
example, k → k·m.

### Try 3, a miss: let the record set the dial (D3)

The most direct reading of "the log writes the dial": take each new entry on the dial of everything written so far. It
does nothing. Maps on one dial share their wall and commute, so the record stays on its first dial for ever (20 records of
40 writes, exactly). **A dial that the log only adopts can't move.** By try 1, a dial moves only when entries from
*different* dials are composed. So each entry has to carry its own dial.

### Try 4: write the log on whole maps (D4, D7)

That points to the natural rule: keep the 4.4.20 self-writing log exactly as it was, but let each cell hold a whole map
y = mx + b instead of an element of one fixed dial. Each cell's dial is then read off its own entry, and try 1 says what
happens to it at every write. No new rule, no extra dial, nothing chosen by hand.

With dials varying, the order of composition matters, so the rule has to say where the old entry's undo goes. The
symmetric choice puts it in the middle:

  L_i(t+1) = L_{i−1}(t) ∘ undo(L_i(t−1)) ∘ L_{i+1}(t).

It reads back exactly: L_i(t−1) = L_{i+1}(t) ∘ undo(L_i(t+1)) ∘ L_{i−1}(t). On a ring of 61 cells, 150 rows, the first two
rows come back from the last two, exactly. The geometry really moves: every one of the 61 cells changed its dial on the
last write alone. And a change to one cell's dial spreads exactly one cell per write, reaching the edge of the cone both
ways (D7), as locality says it must ([C28](../../../../docs/CLAIMS.md)'s cone holds for any rule of this shape).

**Questions 1 and 4 of the test pass. The geometry is now written by the log, write by write, and nothing is lost.**

### Try 5: the catch, the climb runs by itself (D5)

Then the disappointment, which is also the clearest thing on this page. The slope of a composite is the product of the
slopes, always, whatever the dials. So the slope field of this log obeys the 4.4.20 lift log by itself, without ever
looking at an intercept or a dial. Checked: same slopes, two different intercept seeds, and the slopes agree at every
one of 80 rows while the dials differ (figure gd2, C). It holds for the one-sided rule and for a rule with a mass term
too, and for any rule made only of the operation's compositions and undos, because "slope of a composite = product of slopes"
is true of all of them.

![Left: the climb runs alone and drags the dial; the dial never feeds back. Right: the reversal test for the two write rules](figures/gd3_one_way_and_the_mirror.png)

So the picture is one-way:

- **the climb (slopes)** runs by itself, the wave log of 4.4.20;
- **the values (intercepts)** ride on it: their update is linear, with coefficients set by the slopes;
- **the dial** k = (m − 1)/b is their ratio, so it is driven by both and drives neither.

In general relativity the geometry pushes back on the matter. Here it doesn't. **This is a bound on the operation:** a dial
written by the operation's own compositions can follow the dynamics but can never steer them. To get the push back, a rule has
to use something that is not a composition, for instance read a dial off one cell and use it as a number in another.
That is a new ingredient, a way of comparing dials at different places, which is what a connection is in geometry. We did
not add one this round.

There is a second reason not to expect general relativity from a one-number dial even with push back. The
[gravity bridges page](../../4_2_2__gr-bridges/) shows that a dial that varies only by place gives at most Nordström's
scalar gravity, which bends no light and is ruled out. Real gravity needs a dial on each pair of directions, which is a
metric. On that kind of dial the maps are matrices, the climb becomes a determinant, and only the determinant runs alone;
the rest is not commutative and need not decouple. That is the obvious next try (what's open, item 1).

### Try 6: flat and curved (D6, D8)

Question 3. Since k = (m − 1)/b, **a cell is flat exactly when its climb is undone** (m = 1), whatever its value. So
whether a place is flat is decided by the climb alone; how curved it is depends on the values too (figure gd2, A against
B: the same cells curved, by different amounts).

What the curvature does follows from 4.4.20's wave solutions. Put a bump of climb into a flat log (every entry a shift).
The slopes become exactly f(i − t)·g(i + t): the bump splits into a left-moving and a right-moving pulse, each moving
one cell per write, and every cell they have passed is flat again (checked exactly: at row 20 the only curved cells are
the four in the two pulses). **Curvature moves at the write speed, as waves, and leaves flat space behind.** That is
the qualitative behaviour of gravitational waves, but it comes from a scalar, so try 5's caveat holds: it is the scalar
(Nordström-type) picture, not general relativity's.

And the special cases of question 4 (D6):

- **One dial in, one dial out.** Seed every cell on dial k: every entry stays on dial k for ever, and the values are
  exactly the 4.4.20 log on that dial (80 rows mod p). The plain law, with its fixed dial, is the case where the content
  never brings in another dial.
- **Flat in, flat out.** Seed every cell with a shift: the dial is 0 everywhere and the values obey
  b_i(t+1) = b_{i−1}(t) + b_{i+1}(t) − b_i(t−1), the grid wave equation, on the values themselves. On a curved dial the
  wave equation holds for the climbs (4.4.20); on the flat dial it holds for the values. Same wave, two coordinates.

### Try 7: does an arrow appear? (D9)

Question 2. Run the test of [4.4.20](../4_4_20__grown-helix/): reverse the rows, undo every entry, and ask whether the
result is a record of the same rule.

- The symmetric rule (undo in the middle) passes exactly. Reversing the rows without undoing fails, as before.
- The one-sided rule, L_i(t+1) = L_{i−1}(t) ∘ L_{i+1}(t) ∘ undo(L_i(t−1)), fails that test, and passes once left and
  right are swapped as well.

This is the "shoes and socks" fact of [C27](../../../../docs/CLAIMS.md): undoing a composite reverses its order. Once
dials vary, the order in a write is an order in space, so reversing time reverses left and right too. It is the same
pairing physics knows as CPT, where a rule that is not time-symmetric on its own is symmetric once a mirror is added. **No
arrow:** for both rules some reversal gives back a valid record, so the record can't say which way it was written. The
written dial does not supply the missing bit of 4.4.20; the arrow still comes, as far as this work has found, only from
uneven memory ([4.4.21](../4_4_21__written-edge/)).

## What this means

Brennan wanted one rule that holds both the geometry and the dynamics. **The operation gives it, without anything added:**
write the log on whole maps and the dial is part of what is written. It is undoable, local, deterministic, flat where the
climb is undone, curved where it isn't, and it reduces to the plain law and the wave log when the content brings in no
other dial. That explains something it wasn't built for: why the plain law has a fixed dial at all (try 1: content
from one dial can only pull toward that dial, so a log that starts on one dial stays there).

**But the dynamics drive the geometry and not the reverse.** That is a bound, not a failure of this toy: no rule made of
the operation's compositions can let a one-number dial steer the climb. Getting general relativity's two-way coupling needs
either a way to compare dials across places (a connection) or a dial per pair of directions (a metric), and the second
is where the gravity pages already point.

**Does it open a lead?** Yes, a concrete one: write the same log on the direction dial (2×2 maps per pair of directions,
as on [4.2.2](../../4_2_2__gr-bridges/)) and ask whether the non-commuting part couples both ways while the determinant
runs alone. That is testable with the repo's tools, it is tied straight to the quantum-gravity question, and this page
shows exactly which piece (the determinant) would still be one-way.

## What's open

1. **The direction dial.** *(Corrected Dec 1 by [4.4.23](../4_4_23__two-way-dial/), check T11: on maps of the plane the whole
   matrix slope runs alone under compositions, not only its determinant, so this needs a carry to push back. The
   original text follows.)* Write the log on matrices (a dial on each pair of directions). Only the determinant is forced
   to run alone; does the rest give two-way coupling between geometry and content, and does anything like Einstein's
   equation's structure show up? Untried.
2. **A connection.** *(Tried on [4.4.23](../4_4_23__two-way-dial/): carrying values between dials gives push-back, and no arrow.)* A rule that reads a neighbour's dial and uses it as a number (comparing dials across places) can push
   back on the climb. Which such rule, if any, the operation singles out is open; any choice is new input.
3. **Lean, the rest.** D1, D3, D5 and D9 are proved (Dec 1). Still open in Lean: the climb running alone for *every*
   rule made of compositions and undos (proved for the page's write; the induction over all words is not written out),
   and the one-sided rule's need for a mirror (one counterexample, checked as D9).
4. **Uneven memory on whole maps.** Combine 4.4.21's arrow with the written dial: does an uneven rule leave a direction in
   the dial field as well as in the climb?
5. **Walls at infinity.** A map y = mx with m ≠ 1 has b = 0 and no finite dial (its wall is at 0, k = ∞). The checks skip
   such entries; a projective treatment of the dial would include them.

## Assumptions

- **Maps and dials.** An entry is a whole map y = mx + b with m invertible; its dial is k = (m − 1)/b where b ≠ 0, and 0
  for shifts. Identifying "geometry" with the dial (flat at k = 0) follows the trunk pages; it is a reading.
- **The write rule.** The 4.4.20 rule on a ring of cells, with two choices of where the undo of the old entry goes
  (middle or end). Exact checks use integers mod the prime 1,000,003 (so every slope has an undo) and exact fractions; the
  pictures use floating point.
- **One-way coupling.** D5 is checked for three rules and proved in Lean for the page's write (`slope_of_write`,
  `climb_runs_alone`); the general statement (any rule made of compositions and undos has a self-contained slope log)
  follows from `slope_comp` and the undo's slope, argued here, not proved for every word.
- **What is checked how.** D1 to D9 are exact checks on chosen and random examples. D1, D3, D5 and D9 are also proved
  in Lean over any commutative ring, with slope inverses passed in explicitly (no division). The physical readings (curvature pulses as gravitational-wave-like, the CPT comparison) are readings.

## Known vs new

| Claim | Status | Where |
|---|---|---|
| Every map y = mx + b with b ≠ 0 lies on one dial k = (m − 1)/b; a composite's fixed point is a weighted mean of the fixed points | known (affine maps of the line; 0.7, 1.5.5) | D1 |
| The dial form: composite dial = content-weighted mean of dials, w1 = m2·a1, w2 = a2 | known math, written in the operation's terms here | D1 |
| Slope is a homomorphism of the affine group, so any word log has an autonomous slope log | known (textbook group theory) | D5 |
| Reversible second-order cellular automata | known (Fredkin; Toffoli and Margolus 1987) | D4 |
| A one-number dial gives at most scalar (Nordström) gravity | known, shown on 4.2.2 | try 5 |
| The written dial as "geometry written by the log"; the one-way bound on the operation; flat exactly where the climb is undone; time reversal paired with a mirror once dials vary | **ours**; D1, D3, D5, D9 proved in Lean, the rest checked here (claim C30) | D3 to D9 |

## Sources

- Fixed points of composed affine maps: any text on affine geometry; Hutchinson, "Fractals and self-similarity", Indiana
  Univ. Math. J. 30 (1981) for the iterated-map setting used on 1.5.5.
- Reversible cellular automata: T. Toffoli and N. Margolus, *Cellular Automata Machines* (MIT Press, 1987).
- Scalar gravity: G. Nordström (1913); its failure to bend light, see the [gravity bridges page](../../4_2_2__gr-bridges/).
- CPT and time reversal: R. G. Sachs, *The Physics of Time Reversal* (Univ. of Chicago Press, 1987).
- In this repo: [0.7](../../../0__trunk/0_7__slope-intercept/), [1.5.5](../../../1__dials/1_5_5__fractals-through-the-operation/),
  [4.2.2](../../4_2_2__gr-bridges/), [4.4.20](../4_4_20__grown-helix/), [4.4.21](../4_4_21__written-edge/).

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 9 exact checks, D1 to D9 |
| [`checks_output.txt`](checks_output.txt) | their saved output |
| [`results.json`](results.json) | the same, as data |
| [`figures.py`](figures.py) | draws the pictures |
| [`figures/`](figures/) | gd1 the dial is a mean, gd2 the dial written by the log, gd3 one-way and the mirror |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
