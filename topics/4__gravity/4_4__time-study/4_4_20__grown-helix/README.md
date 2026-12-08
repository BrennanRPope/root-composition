# Does the time helix have to grow one way? And is the speed of light how long it takes to write the log?

**Tree [4.4.20-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 0.4.4 (the operation at levels) and 0.7 (the polar view) · follows [4.4.19](../4_4_19__append-only-log/)

> **Names:** "log" here is the append-only record of [4.4.19](../4_4_19__append-only-log/) (a list that only grows), not
> a logarithm; where a logarithm is meant the page writes ln. "Climb" and "turn" are this page's words for the two parts
> of a law step in the polar view. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![One law element repeated is a helix: in the polar view about the wall each step turns by arg m and climbs by ln|m|; the snapshot below forgets whole coils](figures/gh1_helix_on_the_cylinder.png)

**Status: open.** Nov 30, 2026. Two questions Brennan asked on a voice call, both checked with the operation. Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **12 of 12 pass** (exact fractions, Gaussian
rationals and integers mod a prime; about half a second). Numbers in [`results.json`](results.json). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/) gh1 to gh4. Hashes: [`SHA256SUMS`](SHA256SUMS).
**Dec 1, 2026:** the operation-level pieces are now proved in Lean, in
[`Lean_4_4_20__GrownHelix.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_20__GrownHelix.lean) (11 theorems; claims C27 and C28 in
[CLAIMS.md](../../../../docs/CLAIMS.md)). See [Round 2: proving it](#round-2-proving-it-in-lean-dec-1).
**Dec 4, 2026:** the mass rule is swapped for the built four-part rule (Brennan, 14:52: "Swap it"); see
[the swap](#the-swap-dec-4-a-mass-rule-that-keeps-the-writer-at-light-speed). The massless rule, the core result
(C28), is unchanged.

## The result first

**The operation does not make the helix grow one way: every step undoes, and the operation can't tell a log from the same log run
backward. But it does say exactly where an arrow could live: never in the turning, only in the climb, and the climb has
room for exactly two arrows, one each way. Picking one is a single extra bit the operation doesn't supply. Once that bit is
given, Brennan's picture comes out exactly: the steps that can still be undone are precisely the pure turns.**

**On light: the operation already says that some speed can't be passed and that it is the same for every observer. It does not
fix its value; that is a choice of units. And a log that writes itself one row per tick, using the operation and its own undo,
is exactly the wave equation: its signals run at the write speed. So "light is the log's write speed" holds in this toy,
but the cone it gives opens to the past as well as the future, and the grid it is written on picks out one frame.**

1. **No arrow from composition (H1).** Undoing is a symmetry of the operation itself: inv(a ∘ b) = inv(a) ∘ inv(b). On matrices,
   where order matters, reversing a log and undoing each entry gives another valid log. Whatever can be said about a log
   in the operation's own terms is equally true of it run backward.
2. **The helix is the operation's own picture (H2).** In the polar view about the wall, a law step y = mx + b is a turn by
   arg m and a climb by ln|m| along an axis, with the wall infinitely far down and infinity infinitely far up. One element
   repeated traces a helix.
3. **Turning can never carry an arrow (H3).** The circle closes: 4 forward fifths of a turn are exactly 1 backward fifth.
   No rule that uses the angle survives composition.
4. **Climbing can, in exactly two ways (H4).** "Only climb up", |m| ≥ 1, is closed under the operation, and inside it the only
   steps that can be undone are the pure turns. "Only climb down" is its mirror, and undoing swaps them. The operation keeps
   both. That choice is the arrow, and it is the one extra input.
5. **Nothing the operation already has picks the side (H5, H8).** Not the wall (it is infinitely many steps away, and the far end
   is its mirror), not the sign of k (a → −a turns dial k into dial −k), not the light cone (it has two halves and undoing
   swaps them), not the scattering of [4.4.19](../4_4_19__append-only-log/) (L7 there).
6. **Coils are kept only by the log (H6).** A snapshot of turns forgets whole coils; the spin lift of
   [0.4.4](../../../0__trunk/0_4_4__operation-at-levels/) keeps the count mod 2; a shear block keeps every coil.
7. **The climb is the single carrier's entropy change (H7).** Each step scales areas by |m|², so "only climb up" means
   "no step shrinks a blob": a second law for one carrier, which is exactly the input, not a consequence.
8. **c is a wall, same for everyone, value open (H9).** On the s rung, c ∘ v = c for every v, nothing composes past c,
   and rescaling carries any c onto any other.
9. **A log that writes itself is a light cone (H10 to H12).** Each new row is the operation composition of neighbours with the
   undo of the row before. It reads back exactly from any two rows; a change spreads exactly one cell per tick, both ways in
   time; and without mass it is the wave equation, all content moving at the write speed. **Mass (swapped Dec 4):** the
   log's mass rule is now the one built from the operation's turns and their undo
   ([4.4.20.1](4_4_20_1__leaning-helix/README.md), findings 15 to 17): every piece of the writer moves at light speed in
   every direction of space, and mass is how it turns, with no grid. The old rule (one more power of the cell's own
   entry) is kept below as a miss: it let the writer fall behind its own front.

## How it came up

The [append-only log page](../4_4_19__append-only-log/) ended with a bound: the operation's steps carry no arrow, so time's arrow
needs one extra input (a clumped start, or a simple one). On the same call Brennan said: "I want to get into this ... even
more deeply and figure this out. Because I think this might be the key to really cracking this whole code. Time's arrow,
and ... we talked about having time as a helix before. So how does that concept ... let's say the helix is grown."

The helix idea from earlier on the call: turning is the reversible part (a rotation you can undo), and the climb along the
axis is depth. One-way growth, coils added at one end only, would be the extra input that gives the arrow.

Then: "I actually thought this before, it's that the speed of light is ... how long it takes to write the log."

So two questions:

1. Does the operation's composition force one-way helix growth, given that every law step is undoable? If not, what is the
   least extra input that does, and does the operation already have it?
2. Does reading the light cone as a limit on writes follow from the axioms, and does it fix anything beyond "a limit
   exists", such as the value of c or why it's the same for every observer?

## The steps, including the misses

An element a on dial k is the map y = mx + b with slope m = 1 + k·a and intercept b = a
([0.7](../../../0__trunk/0_7__slope-intercept/)); composing the maps composes the elements by the operation
a ∘ₖ b = a + b + k·ab, and the slope m is the element's *lift*: lifts multiply.

### Try 1: can composition itself tell forward from back? No (H1)

Before looking for an arrow in the helix, check whether the operation could hold one at all. For an arrow to come from
composition there would have to be some fact, stated in the operation's own terms, that is true of a log and false of the same
log run backward.

There isn't. On one dial the undo map is a symmetry of the operation: inv(a ∘ b) = inv(a) ∘ inv(b), checked exactly on 900
pairs over three dials. On matrices order matters, so the right statement is: reverse the log and undo every entry, and
you get a log whose fold is exactly the undo of the original fold (checked on a 12-step 2×2 log). Any law-only property
of logs carries over to the reversed log with "before" and "after" swapped.

This is the operation's version of Loschmidt's old point: reversible steps can't, by themselves, single out a direction. It is a
bound, and it settles question 1's first half: **composition does not force one-way growth.** The rest of the page asks
where an arrow *could* sit, and what has to be added.

### Try 2: find the helix in the axioms (H2)

The polar view ([0.7](../../../0__trunk/0_7__slope-intercept/), the README's polar bullet) writes the slope as a radius and
an angle, m = |m|·e^{i·arg m}. On the complex dial the operation's maps do one more thing that makes the helix appear: each one
turns and scales about the same point, the wall's point −1/k. Exactly:

  (m·z + a) + 1/k = m·(z + 1/k).

So, measured from the wall, a step multiplies the distance by |m| and adds arg m to the angle. Take the logarithm of the
distance and the step becomes a plain shift on a cylinder: **around the cylinder by arg m (the turn), along its axis by
ln|m| (the climb).** The wall sits infinitely far down the axis (ln of distance 0), and infinity infinitely far up. One
element repeated climbs the same amount and turns the same amount each step: a helix (figure gh1, A). Seen from above, in
the plane, the same steps are a spiral out from the wall (gh1, B).

So Brennan's helix is not something added to the operation. It is the operation's own polar view, with the wall as the axis's bottom.
His two parts map onto the slope m directly:

| Brennan's helix | In the axioms | Can it be undone? |
|---|---|---|
| turning (the reversible part) | arg m, the angle of the slope | yes, turn back |
| climb along the axis (depth) | ln\|m\|, the size of the slope | yes, climb down |
| the coil count | the turns summed without wrapping, kept only in the log (H6) | yes, unwind |

(The vortex pages' [pins](../../../6__big-problems/6_2_7__vortex-pins/) and charts use the same (ln r, θ) coordinates
about a wall.)

### Try 3, a miss: put the arrow in the turning (H3)

The first natural place to look for one-way growth is the turning, since a helix is drawn by turning one way. It fails, and
not by accident: turning has no room for an arrow at all.

- The circle closes. A turn by a fifth of a circle, done four times, lands exactly where one turn *backward* lands. So
  "only turn forward" doesn't rule out going back; it just takes more steps (checked exactly for quarter turns, and for
  fifths, sevenths and twelfths to 10⁻¹²).
- An irrational turn never repeats, but it comes back as close as you like: a golden-ratio turn lands within 0.01 radians
  of one backward step after 376 forward ones.
- Any rule of the form "this combination of climb and angle must not be negative" that uses the angle at all breaks under
  composition: two allowed turns of 0.9π make a 1.8π turn, which is the disallowed −0.2π (checked for 70 such rules).

The known statement behind this is that in a compact group (one that closes up, like the circle of turns) every closed
semigroup is already a group: there is no one-way road inside it. **So turning is reversible in the strongest sense: no
extra input can make it one-way.** Brennan's "turning is the reversible part" is not a choice; it is forced.

![Left: four forward fifths of a turn equal one backward fifth, so the circle has no room for an arrow. Right: on the unrolled cylinder, the climbing half and the falling half are each closed under the operation, the turn line is the only reversible part, and undoing swaps the halves](figures/gh2_where_an_arrow_can_live.png)

### Try 4: put the arrow in the climb (H4). It fits, given one bit

The climb is different: it doesn't close up. Take S, the steps that never climb down, |m| ≥ 1.

- **S is closed under the operation:** two climbing steps compose to a climbing step, since sizes multiply (3000 exact pairs).
- **Inside S, the only steps that can be undone without leaving S are the pure turns, |m| = 1.** Every step that actually
  climbs is one-way inside S.
- **Undoing swaps S with its mirror,** the steps with |m| ≤ 1.

So once the input "only climb up" is given, Brennan's description comes out exactly: **the reversible part is precisely
the turning, and everything that climbs is one-way.** That is the grown helix: coils added at one end, turning free.

But the operation holds S and its mirror on equal terms, and the undo map carries one onto the other (figure gh2, B). Nothing in
composition says which half is "up". **The minimal extra input is one bit: which half of the climb is the future, applied
to every step.** (Restricting to S is a semigroup restriction in the coordinator's sense; it is the only kind available,
since by try 3 no restriction on the angle works.)

### Try 5, misses kept: does the operation already have that bit? (H5, H8)

Each candidate, checked:

- **The wall.** The axis has a wall at the bottom, so the bottom looks special. It isn't, in the operation's own measure: 200
  steps toward the wall never reach it (a₂₀₀ = −1 + (2/3)²⁰⁰ exactly), and a step toward the wall and its undo climb the
  same distance |ln m|. The wall is as far away as infinity, and the undo map swaps the two ends. **Miss.**
  *Correction (round 2, [4.4.21](../4_4_21__written-edge/) try 1):* this miss holds for the steps that can be undone.
  With the wall itself included, it is the operation's absorbing element and infinity is not an element; the end-swap
  u ↦ 1/u respects multiplication but jumps at the wall, so continuity does pick a side. It does so only through the
  element that erases, at infinite distance, so it is kept as a bound; 4.4.21 finds a cleaner source (uneven memory).
- **The sign of k.** The wall sits on one side of zero, at −1/k, and that side looks like a direction. But a → −a carries
  the operation on dial k exactly onto the operation on dial −k: the sign of k is an orientation of the number line, a convention.
  **Miss.**
- **The light cone.** On the s = +1 rung ([0.4.4](../../../0__trunk/0_4_4__operation-at-levels/) round 3), lifts written in null
  coordinates p, q multiply separately, and the quarter {p ≥ 1, q ≥ 1} is closed under the operation with only the identity
  reversible: a causal future. But its mirror {p ≤ 1, q ≤ 1} is the past, and undoing swaps them (H8). The cone is in the
  law; which half is the future is not. **Miss, but a useful one:** the cone is where the bit would be *stored*, the same
  way everywhere once chosen.
- **Many carriers scattering** ([4.4.19](../4_4_19__append-only-log/) L5 to L7): entropy rises away from a clumped
  moment in both directions. **Miss,** already on that page.

So the extra bit is not in the axioms. What the operation *does* supply is the shape of the arrow once it is given: it must sit on
the climb (not the turning), it is the same bit as the light cone's future half, and the operation's composition carries it
consistently from step to step.

### Try 6: what keeps the coils? (H6)

Brennan's helix is "grown": coils get added. Who remembers how many?

Take half turns. Two half turns are one coil.

| What is kept | 0 coils | 1 coil | 2 coils |
|---|---|---|---|
| the snapshot, the complex lift m (one number) | 1 | 1 | 1 |
| the spin lift of [0.4.4](../../../0__trunk/0_4_4__operation-at-levels/) (2×2) | I | −I | I |
| a shear block, a law element at k = 1 on matrices | climb 0 | climb 1 | climb 2 |

The one-number snapshot forgets every coil, the spin lift keeps one bit (odd or even, the half turn), and only a block
that never closes, the shear, counts them all. A turn block together with a shear block is a screw motion, the helix as a
single affine map y = Mx + b (the rotation M about an axis, the shift b along it). So **the coil count, the height of the
grown helix, is exactly what the snapshot drops and the log keeps**: the "path, not state" of
[4.4.19](../4_4_19__append-only-log/) step 2, now with a picture.

### Try 7: what does the climb mean? (H7)

On the complex dial every law step scales every area by exactly |m|² (300 exact triangles). So a blob of carriers'
entropy changes by 2 ln|m|, twice the climb. That is the single-carrier bound of [4.4.19](../4_4_19__append-only-log/)
(L4: one carrier's entropy changes only by log|M|), read on the helix.

So "only climb up" is the same statement as "no single step shrinks a blob": a second law for one carrier. That is worth
seeing, but it is not a derivation. It shows that the extra bit of try 4 *is* the second law in its simplest form, put in
by hand. It is not depth in Bennett's sense either; depth needs the steps to vary ([4.4.19](../4_4_19__append-only-log/)
L14).

### Question 2, try 8: the operation's own speed limit (H9)

On the second rung the slopes of lifts compose by v₁ ⊕ v₂ = (v₁ + v₂)/(1 + s·v₁v₂)
([0.4.4](../../../0__trunk/0_4_4__operation-at-levels/) D4). With s = 1/c²:

- speeds below c compose to speeds below c (2000 exact pairs);
- c ⊕ v = c for every v: whatever your speed, light still comes at c. That is "the same for every observer", and it is a
  fact about the operation's composition, not an extra postulate;
- c is the wall: n steps of 0.5c give tanh(n·rapidity), which never arrives (figure gh4, B);
- rescaling v by 2/3 carries the c = 3 law exactly onto the c = 2 law. The value of c is a choice of units, as the dial s
  rescales to its sign (D3 there). In physics this is already so: since 1983 the metre is defined from c.

So the operation fixes **existence and observer-independence** of the limit, and **not its value**. That is the honest ceiling,
and it is the right one: a pure number for c would be a mistake, since c has units.

![Left: composing speeds on the s rung never passes c, and c composed with anything is c. Right: repeated steps approach c without reaching it](figures/gh4_what_fixes_c.png)

### Try 9: a log that writes itself (H10, H11)

Now Brennan's reading directly: c as the time it takes to write the log. Build a log that writes itself. A ring of cells;
each tick appends one new row. Each cell's new entry is the operation composition of its two neighbours' latest entries,
composed with the *undo* of its own entry one row back:

  L_i(t+1) = L_{i−1}(t) · L_{i+1}(t) · L_i(t−1)⁻¹   (lifts multiply).

Using the operation's undo makes the log append-only and lossless: from any two consecutive rows the whole log can be rewritten
forward or read back (H10: swap the last two rows, write on, and rows 0 and 1 come back exactly; done mod a prime so it
is exact). This is the old trick for reversible cellular automata (Fredkin; Toffoli and Margolus), done with the operation.

**A change can't spread faster than one cell per write** (H10): change one cell and, at every tick, the changed cells are
exactly the ones within t cells, edge included. That is a light cone, and its slope is the write speed: c = one cell per
tick. Any local writing rule gives such a cone (in quantum lattices this is the Lieb–Robinson bound).

What the operation adds is sharper (H11). In logarithms of the lifts the rule reads ℓ(t+1) + ℓ(t−1) = ℓ_{i−1}(t) + ℓ_{i+1}(t),
which is **the 1+1 wave equation**, at the one time step where the grid version is exact. Its solutions are exactly
products F(i − t)·G(i + t): one signal running left at the write speed and one running right, nothing slower and nothing
faster. That matches the s = +1 rung, whose lifts are two independent channels along its two null lines (H8). **So in this
toy, light is not merely limited by the write speed; light is the writing itself.** Brennan's sentence holds here
literally.

![A one-cell change in the operation's self-writing log spreads one cell per tick into a cone that opens to the future and to the past. Right: with a mass term the front is the same, but the inside fills: slower things](figures/gh3_the_log_writes_itself.png)

### Try 10: slower things, and the two catches (H12)

> **Kept miss (Dec 4).** This mass rule is no longer the page's. It keeps the front at the write speed but lets the
> writer fall behind it, and no reweighting of it on a grid fixes that without a power the operation doesn't build
> ([4.4.20.1](4_4_20_1__leaning-helix/README.md), findings 11 and 12). It is replaced by the built rule in
> [the swap](#the-swap-dec-4-a-mass-rule-that-keeps-the-writer-at-light-speed). The catches below still hold.

Real things move slower than light. Add a mass term: one more law power of the cell's own entry (in logarithms, the grid
Klein–Gordon equation). The rule stays reversible and the front still moves at exactly one cell per tick. But inside the
cone the picture changes: without mass a one-cell change leaves a flat plateau (the same ratio, 2, on every cell it
reaches, carried by its two edges); with mass it breaks up into 60 different values by tick 60 (figure gh3, B). Content
now travels inside the cone, slower than the write speed. **The write speed is a limit, not the only speed**, which is how
light speed behaves.

Two catches, kept as bounds:

- **The cone opens both ways.** A change spreads into the past exactly as into the future (H10, gh3). The write-speed
  reading gives a cone and no arrow. The arrow needs try 4's bit here too: rows appended only at one end.
- **The grid picks a frame.** "One cell per tick" is said in the grid's own frame. A moving observer sees the cone's edges
  as edges still (null lines go to null lines under a boost), but the grid itself is not the same for them. So the write
  picture alone gives "a limit exists and has a fixed direction", while "the same for every observer" comes from the operation's
  speed composition (try 8). The two agree on the cone and disagree on whether there is a preferred frame. Causal set
  theory meets exactly this: a regular lattice breaks Lorentz invariance, and a random sprinkling of points restores it
  (Bombelli, Lee, Meyer and Sorkin 1987; Dowker, Henson and Sorkin 2004).

### The swap (Dec 4): a mass rule that keeps the writer at light speed

Brennan, 14:52: "Swap it". The question from [4.4.20.1](4_4_20_1__leaning-helix/README.md) was whether the writer of the
log can stay at light speed when it has mass. Try 10's rule says no. The rule now used says yes:

- **The rule.** A value has four real parts, two copies of the plane joined. Three speed flips, each an undo followed
  by a turn, and one mass turn, two flips in a row, make a first-order rule G whose square is
  ∂ₜ² = ∂ₓ² + ∂ᵧ² + ∂_z² − m², the wave rule with a mass gap (`LeaningHelix.Zigzag.space_wave`). In the plane it is
  the two-part version (`built_wave`).
- **Why it fixes the miss.** Along every direction of space a speed flip done twice is nothing
  (`space_flip_twice`), so every measured speed of the writer is light speed, with no grid; mass makes the parts
  circle (`space_mass_twice`), and on a line that circle shows as the zigzag. Slower motion is the average of
  light-speed pieces turning, not pieces that lag.
- **Forced, not chosen.** Four real parts is the smallest count that works (Lean), and by known algebra every working
  system is this one relabeled or copies of it (finding 17).
- **What it costs.** It rests on axiom 6's flagged reading (turns are complex multiplication) and applies the undo to
  every value as a mirror. It is a rule in smooth space. How the log writes four parts cell by cell, and whether that
  written log keeps reading back from two rows as C28 does, is not shown: open item 7.
- **Known.** This is the real (Majorana) form of Dirac's equation, whose signals also never pass light speed; what is
  ours is building it from the operation's turns and undo.

### What causal set theory already says

The picture this page arrives at, a universe that grows by adding elements to an order whose structure is the light cone,
is causal set theory's: Rideout and Sorkin's sequential growth models (2000) add one element at a time, always to the
future. There too the arrow is put in by hand (new elements never go into the past), and there too the order fixes the
light cones but not the scale: the causal order alone fixes spacetime's geometry up to a local scale factor (Hawking, King
and McCarthy 1976; Malament 1977), and counting elements supplies the rest. This page's results are consistent with that
and add nothing new to it as physics. What is new is seeing where in the *law* each piece sits.

## Round 2: proving it in Lean (Dec 1)

Brennan asked on Nov 30 whether these results could get closer to being listed as theorems. Until then every one was a
check on examples. This round took each H result and asked: can it be stated as one sentence about the operation, true on any
commutative ring and any dial, and proved in core Lean? What came out, and what didn't:

![What is proved, checked and open about time's arrow after this round](../4_4_21__written-edge/figures/wr5_proved_checked_open.svg)

1. **Try: "the operation can't tell a log from its reverse" as stated. A miss, and why.** "Any fact stated in the operation's terms" is
   not one Lean statement; it is a claim about every statement at once. So this round proved the facts it rests on
   instead. Undoing respects the operation: the undo of a ∘ b is (undo a) ∘ (undo b) (`undo_comp`), and the undo is unique
   (`undo_unique`). A log reversed with every entry undone folds to the undo of the original, in any semiring, so for the
   lifts of matrices too, where order matters (`fold_reverse_undo`). These are textbook; the point is that the bound now
   rests on proofs, not examples.
2. **Turning carries no arrow (H3): proved for rational turns.** For turns by fractions of a full turn (Fin n), any set
   closed under composition contains an undo of each of its turns (`turn_rule_contains_undo`). Irrational turns on the
   continuous circle are not covered; there the known theorem (closed subsemigroups of a compact group are groups) is
   still quoted.
3. **The climb's two arrows (H4): not proved.** The climb is ln|m|, and core Lean has no real logarithm. What it reduces to,
   "c ≥ 0 and −c ≥ 0 force c = 0", is one line, so restating it would add nothing. Stays a checked result.
4. **The self-writing log (H10, H11): proved in its undo-free form.** Written as
   L_i(t+1) ∘ L_i(t−1) = L_{i−1}(t) ∘ L_{i+1}(t), the rule is literally the same with t+1 and t−1 swapped (`writes_mirror`),
   and two consecutive rows fix the row before (`writes_prev_unique`). Every f(i − t) ∘ g(i + t) is a solution, one signal
   each way at exactly one cell per row (`waves_solve`).
5. **The light cone: a surprise worth keeping.** The proof that a change spreads at most one cell per row (`light_cone`)
   never used the operation. It holds for any rule that builds a cell from its two neighbours and its own entry one row back.
   So the cone bound is a fact about locality, not about the operation, as the page already said for Lieb–Robinson. What the operation
   adds is the exact wave solutions in 4.
6. **Not proved, kept as bounds on this round:** that the products in 4 are *all* the solutions (the grid splits into two
   parity classes, more bookkeeping than this round spent), that a change actually reaches the cone's edge (since
   proved, mass or not, in [4.4.20.1](4_4_20_1__leaning-helix/README.md), `Front.cone_and_edge`), and the
   physical reading that light *is* the writing. Those stay checked results or readings.

**Does it open a lead?** Not a new one. It firms up the floor under the arrow question: the operation alone provably carries no
arrow, so whatever gives time a direction has to be added, and 4.4.21's uneven memory is the candidate.

## What this means for the two questions

**Question 1.** The operation does not force one-way growth (try 1). It forces something weaker and still useful: an arrow, if
there is one, can live only on the climb, never on the turning (try 3), and there are exactly two ways to put it there
(try 4). The minimal extra input is **one bit, which half of the climb is the future, applied to every step**. Given the
bit, Brennan's grown helix follows exactly: turning stays free and reversible, climbing becomes one-way, and the coil count
is what only the log remembers (try 6). The bit is not the wall, not the sign of k, not the cone, not the scattering
(try 5). It is the same bit as the light cone's future half and as a one-carrier second law (try 7).

**Question 2.** Reading the wall as a limit on writes holds up, and more: with the operation's undo, a self-writing log is the
wave equation, so its light runs at exactly the write speed (try 9) and massive things run slower, built from
light-speed pieces that turn (the swap; try 10's rule, kept as a miss, let them lag). The operation fixes
that the limit exists and is the same for every observer (try 8). It does not fix c's value (units), and the self-writing
grid needs the operation's speed composition to get observer independence, because the grid alone picks a frame.

**Does it open a lead?** A small one, on its own merits: the arrow is now one named bit with a fixed place in the axioms
(the climb, equivalently the cone's future half), rather than a vague "extra input". That turns open item 1 of
[4.4.19](../4_4_19__append-only-log/) into a sharper question: is there anything in the axioms at many places (many dials,
many centres) that can carry one bit consistently? And the self-writing log is a concrete toy for asking Brennan's
question 2 with the arrow added: append rows only at the top and see what changes.

## What's open

1. **Where does the bit come from?** Round 2 ([4.4.21](../4_4_21__written-edge/)): from an uneven write rule, which leaves a readable direction with every write undoable. Not from the axioms at one place. Whether many law steps at many places can carry it,
   for instance by a boundary where the log starts (Brennan's "grown"), is untried.
2. **Is the bit the same as the clumped start?** 4.4.19 needs a clumped or simple start; this page needs a choice of half.
   A log that starts at one row and only grows upward has both at once. Whether either implies the other is open.
3. **Sprinkle instead of a grid.** Rebuild the self-writing log on randomly placed points (causal-set style) and check that
   the cone no longer picks a frame.
4. **Depth on the helix.** The climb is the one-carrier entropy (try 7), not logical depth. Whether varying law steps up a
   grown helix give depth that only grows is 4.4.19's open item 7, unchanged.
5. **Higher dimensions.** The self-writing log here is 1+1. In 3+1 the wave equation's grid form is not exact at any time
   step, so "light is the writing" may hold only approximately there
   **Dec 1, 2026:** [4.4.25](../4_4_25__cell-unit/) measures it: with d space directions the log needs a d-th root of
   the composed neighbours, long waves move at 1/√d cell per tick, short ones by direction, and a signal fills a diamond.
6. **The coil count and quantum phase.** Whole coils are what the snapshot drops (try 6); the spin lift keeps one bit of
   them. Whether that bit is the same thing as the half turn of [4.4.17](../4_4_17__four-or-two/) and the time helix's
   winding states is untried.
7. **Writing the built mass rule as a log** (since the Dec 4 swap). The four-part rule is proved in smooth space. Writing
   it one row per tick, on a grid or a sprinkle, and checking that the record still reads back from two rows and keeps
   its front at the write speed is untried.

## Assumptions

- **The operation's steps.** An element a on dial k acts as y = (1 + k·a)x + a, used away from the wall a = −1/k where it has an
  undo. The helix is read on the complex dial (complex a, real k); the polar view uses the slope m = 1 + k·a.
- **Turning and climbing.** "Turn" is arg m and "climb" is ln|m|. Identifying Brennan's helix with this cylinder is a
  modeling choice (his helix came from the time-study pages, where the winding was quantum phase; here it is the operation's own
  slope). The coil count is read from the turns summed without wrapping.
- **Semigroups.** H3's claim covers half-plane rules on the cylinder, checked for 70 angles; the general statement (closed
  subsemigroups of a compact group are groups) is quoted, not proved here. H4 is exact on random Gaussian rationals.
- **The self-writing log.** A ring of 241 cells, integers mod the prime 1,000,003 standing in for nonzero lifts so every
  step is exact; the rule uses two rows (a second-order rule), chosen so that the operation's undo makes it reversible. Try
  10's mass term (kept as a miss) is one integer law power. The page's mass rule since Dec 4 is the built four-part
  rule, which assumes axiom 6's flagged reading, the undo applied to every value as a mirror, and smooth space (proved
  in Lean on rationals in 4.4.20.1). "Speed" means cells per tick; the cell size and tick are units.
- **Speeds.** The s rung's composition is taken from 0.4.4 D4; s = 1/9 and 1/4 are examples.
- **What is checked how.** H1 to H12 are exact checks on chosen examples, except the turn/climb ratio in H2 and the
  irrational and q-fold turns in H3 (floating point, 10⁻¹²). Round 2 proves H1, H3 (rational turns only) and the
  undo-free self-writing log's reversibility, cone bound and wave solutions in Lean, over any commutative ring (the
  matrix reversal over any semiring); the turn theorem treats a turn as an element of Fin n. The two physical readings
  (the arrow as one bit on the climb; light as the log's write speed) are readings, not theorems.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| In a commutative group undoing is a symmetry; reversible steps can't single out a direction | known | group theory; Loschmidt 1876 |
| The operation's maps turn and scale about −1/k, so in log-polar coordinates they are shifts on a cylinder | known math (maps with a fixed point, Koenigs-style linearisation); the cylinder-helix reading of Brennan's time helix is new framing | [0.4.9](../../../0__trunk/0_4_9__conjugacy/), [0.7](../../../0__trunk/0_7__slope-intercept/) |
| Closed subsemigroups of a compact group are groups, so a circle of turns has no one-way road | known | Hilgert, Hofmann and Lawson 1989 (Lie semigroups and causal orders) |
| {\|m\| ≥ 1} is a semigroup whose units are the pure turns; undoing swaps it with its mirror | known math, new framing as Brennan's "turning reversible, climb one-way" with one extra bit | — |
| The wall, the sign of k, the cone and the scattering don't pick the side (H5, H8) | new as statements about the operation, each one line of known math | — |
| The snapshot forgets coils, the spin cover keeps them mod 2, a non-compact (shear) block keeps all; turn + shear = screw | known (universal cover; SU(2) → SO(3); Chasles–Mozzi screw theorem) | — |
| The climb equals half a single carrier's entropy change, so "only climb up" = "no step shrinks a blob" | new link to [4.4.19](../4_4_19__append-only-log/) L4; trivial math | — |
| Velocities compose with c invariant; c's value is a unit choice | known | Einstein 1905; SI metre 1983; 0.4.4 D4 for the operation form |
| Local update rules give a light cone; reversible second-order automata | known | Lieb and Robinson 1972; Fredkin; Toffoli and Margolus 1987 |
| The leapfrog wave equation at Courant number 1 is exact (d'Alembert); its multiplicative form is the operation's reversible write rule | known numerics (Courant, Friedrichs and Lewy 1928); the operation reading is new framing | — |
| A grown order with the light cone as its structure, arrow put in by hand; lattice breaks Lorentz invariance, sprinkling keeps it; order fixes geometry up to scale | known | Bombelli et al. 1987; Rideout and Sorkin 2000; Dowker, Henson and Sorkin 2004; Hawking, King and McCarthy 1976; Malament 1977 |
| Undo respects the operation; reversed logs of undos; closed sets of rational turns hold their undos; the self-writing log is its own mirror, has a cone, and is solved by f(i − t) ∘ g(i + t) | known math, **proved in Lean** here (claims C27, C28) | Lean_4_4_20__GrownHelix.lean |
| The writer stays at light speed with mass: four real parts, three flips and a mass turn give the wave rule with a gap (the swap) | known (Majorana form of Dirac's equation; Clifford algebra Cl(3,1) ≅ M₄(ℝ)); built from the operation's turns and undo here, **proved in Lean** | 4.4.20.1, `space_wave` |
| The cone bound needs no law at all, only locality | known (Lieb and Robinson 1972), proved here for every local rule of this shape | `light_cone` |
| The arrow is one bit on the climb (same as the cone's future half); light is the self-writing log's write speed | **open readings**, Brennan's questions and framing, Nov 30 | tally row U30 |

No new mathematical fact is claimed, so nothing goes to the [new-facts levers](../../../9__reviews/9_3_4__new-facts-levers/).
Tally rows K44 (the anchors) and U30 (the readings) in [KNOWN-VS-NEW.md](../../../../docs/KNOWN-VS-NEW.md).

## Sources

- J. Loschmidt, on the reversibility objection, *Sitzungsber. Akad. Wiss. Wien* (1876).
- J. Hilgert, K. H. Hofmann and J. D. Lawson, *Lie Groups, Convex Cones, and Semigroups* (Oxford, 1989).
- A. Einstein, "Zur Elektrodynamik bewegter Körper", *Ann. Phys.* (1905); 17th CGPM (1983), definition of the metre.
- E. H. Lieb and D. W. Robinson, "The finite group velocity of quantum spin systems", *Commun. Math. Phys.* (1972).
- T. Toffoli and N. Margolus, *Cellular Automata Machines* (MIT Press, 1987), on second-order reversible rules (Fredkin's
  construction).
- R. Courant, K. Friedrichs and H. Lewy, "Über die partiellen Differenzengleichungen der mathematischen Physik",
  *Math. Ann.* (1928).
- L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, "Space-time as a causal set", *Phys. Rev. Lett.* (1987).
- D. P. Rideout and R. D. Sorkin, "A classical sequential growth dynamics for causal sets", *Phys. Rev. D* (2000).
- F. Dowker, J. Henson and R. D. Sorkin, "Quantum gravity phenomenology, Lorentz invariance and discreteness",
  *Mod. Phys. Lett. A* (2004).
- S. W. Hawking, A. R. King and P. J. McCarthy, *J. Math. Phys.* (1976); D. B. Malament, *J. Math. Phys.* (1977), on the
  causal order fixing the conformal geometry.

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 12 exact checks: H1 to H8 (question 1), H9 to H12 (question 2) |
| [`checks_output.txt`](checks_output.txt) | saved output, 12 of 12 pass |
| [`results.json`](results.json) | each check's line and its numbers |
| [`figures.py`](figures.py) | draws the four figures (numpy, matplotlib) |
| [`figures/`](figures/) | gh1 the helix on the cylinder, gh2 where an arrow can live, gh3 the self-writing log, gh4 what fixes c |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
