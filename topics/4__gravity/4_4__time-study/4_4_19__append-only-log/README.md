# Is the universe an append-only log? Information kept, entropy as scattering, and time's arrow as how hard the log is to read back

**Tree [4.4.19-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 1.8 (entropy as a dial) and 7.5 (information)

> **Names:** some words on this page (log, index, view, snapshot) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play. Here "log" is a record that only grows (as in computing), not a logarithm.

![The idea in one picture: reality writes a log of law steps, the entries scatter, and a view acts as the index that reads one slice back](figures/al1_log_scatter_view.png)

**Status: an open hypothesis, not a result.** Nov 30, 2026. The operation (a ∘ₖ b = a + b + k·ab, every step undoable away from
the wall) can check a few pieces of the idea, and those checks pass. The idea as a whole, that time's arrow *is* the gap
between cheap writing and hard reading, is a reading of known physics. It is not derived from the axioms, and the operation alone
gives no arrow (step 6). A second round the same day (below) adds a picture of many event streams and a candidate
source for the arrow, logical depth, and checks what the operation can say about it. **Dec 1, 2026:** "the law alone gives
no arrow" is now proved in Lean as claim C27, and the logs of 4.4.20 and 4.4.21 as C28 and C29
([CLAIMS.md](../../../../docs/CLAIMS.md)); the hypothesis itself is about nature and stays open (C25).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **15 of 15 pass** (exact fractions, about a
second). Numbers in [`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/)
al1 to al4. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**The operation's steps lose nothing: any chain of them written forward can be undone exactly, so a world built from them is a
log that is never erased. What fades is our ability to read it: once the record is spread over many carriers, a coarse
view sees disorder, and that spreading is what entropy measures, while the exact record underneath stays whole.**

1. **Writing loses nothing (L1).** 300 law steps forward, then their undo elements in reverse, give the start back
   exactly, on dials k = 0, 1, −1 and 3/7.
2. **A snapshot keeps the state but drops the path (L2, L3).** Folding the log into one element gives the same state
   wherever the fold is made. But different logs fold to the same element, so a snapshot is an array that overwrites:
   it says where you are, not how you got there.
3. **One carrier never scatters (L4), a bound on the operation.** A law step is a straight line, y = mx + b, so it keeps every
   blob a blob and only stretches it. Scattering needs many carriers, each with its own step.
4. **Many carriers scatter, and entropy is the scattering (L5).** 400 carriers start in one bin of a 20-bin view; the
   coarse entropy climbs from 0 to 2.97 of a possible 3.00 while all 400 stay exact and distinct.
5. **The record is all still there (L6).** Undo every step exactly and the clump comes back, entropy 0.
6. **The steps carry no arrow (L7), the main tension.** The picture at time −t is exactly the picture at +t, so entropy
   rises away from the clumped moment in both directions. The arrow still needs a clumped start as an input, as
   [4.4.2.6](../4_4_2__one-equation/4_4_2_6__record-arrow/) found for records.
7. **Reading back needs the whole index (L8, L9).** Undo with the steps known to only 2, 3 or 4 digits and the echo is
   lost near t = 5, 42 and 414: each digit buys about ten times more time. Knowing the exact steps of one slice reads that
   slice back while the rest stays scattered.
8. **A view is a law element (L10).** In the view y = x − v·t, carriers that share the step v read as one clump inside a
   crowd at near-maximum entropy.
9. **Round 2: chaotic streams cost a fixed number of digits per step to replay (L11 to L15).** A regular stream (a shear)
   needs one more digit of its start each time the replay doubles in length; a chaotic one (Arnold's cat map, also a law
   element) needs about 1.39 more binary digits for every single step, which is its Kolmogorov–Sinai entropy. A snapshot
   always exists, but for the chaotic stream it is as big as the replay it saves. Depth as the arrow swaps "a clumped start"
   for "a simple start", but it still grows both ways from that start (L15).

## How it came up

The starting position (Nov 30): information is never lost. We don't have the information about what the universe looks
like beyond a certain horizon, but that doesn't mean it doesn't exist.

Two questions are easy to run together and are kept apart here. The tree that falls with nobody near still existed, but
that doesn't mean reality stored the value; reality could have thrown it away. Whether a thing happened is one
question; whether reality keeps a record of it is another. And information at its core is logic; it becomes
physical when it is actually stored somewhere.

Two ways software stores things give the picture. An **array** overwrites in place: reads are fast, history is gone.
A **linked list, event log or append-only log** (event sourcing) only ever adds: writes are cheap, reads are slow, because
to know the present you replay or index the past. The universe may have mechanisms like either. Can any of it be
tested?

**The tension.** Physics points both ways.

- Quantum theory's evolution is unitary: run exactly backward, any state returns. On that view nothing is ever lost,
  which is the position taken here. Hawking's black-hole paradox was the hardest test of it, and he conceded in 2004 that
  black holes give the information back.
- Yet everyday things plainly do not run backward: ink spreads, eggs break. And erasing a bit has a measured price:
  Landauer's principle says erasure releases at least kT ln 2 of heat per bit, and Bérut and coworkers measured that
  bound in 2012. A world that overwrote would pay heat for every overwrite.
- Penrose's idea that gravity makes quantum states collapse would be a true overwrite, an erasure built into nature.

**The idea.** Reality keeps the log, but the log
scatters so widely that it acts like an overwrite. It is a perfect record that nobody can read back. Writing forward is
easy and reading back is hard, and that gap may be time's arrow. A good view, the operation's change of view, acts like an index
or snapshot that makes part of the log readable again.

**Entropy in the same picture.** Entropy is read as the scattering itself, moving from order to disorder. On this page that is made precise: the log is kept, and
entropy measures how widely it has spread. So entropy rises while nothing is erased. In the usual terms, coarse-grained
entropy grows while the fine-grained record stays fixed under reversible steps. That is Gibbs's old picture of ink in
water, and here it is the second half of the hypothesis.

## The steps, including the misses

Each step is one check in [`checks.py`](checks.py). Everything is done in exact fractions, so "nothing is lost" means
exact equality, not equality to rounding. An element a on dial k is the map y = mx + b with slope m = 1 + k·a and
intercept b = a ([0.7](../../../0__trunk/0_7__slope-intercept/)); composing the maps composes the elements by the operation, and
the undo element is a⁻¹ = −a/(1 + k·a).

### Step 1: a log of law steps loses nothing (L1)

Write 300 random law steps, then apply their undo elements in reverse order. On all four dials tried the start comes back
exactly. This is the group property of the operation away from the wall a = −1/k, so it is known math; associativity for every
k and the k = 1 inverse are proved in the Lean library (`circK_assoc`, `circInv_circ`, `circ_circInv`,
`no_circInv_at_wall`). For an append-only reading it means: if reality's steps are law steps, writing them never destroys
the means to go back.

### Step 2: a snapshot is an array (L2, L3)

Event-sourced software keeps snapshots so that reads don't replay the whole log. The operation has snapshots built in: by
associativity the whole log folds into one element, and the fold can be made at any point (L2). Replaying the log and
applying the snapshot give the same state.

But the snapshot forgets which log made it (L3). The logs [1/3, 2/5] and [−1/4, 6/5] fold to the same element 4/5 on
dial k = 1/2, and since the one-number law is commutative, so does [2/5, 1/3]: a snapshot on one dial drops even the
order. So the operation separates the two questions exactly:

- **The state** (where the carrier is) is never lost: the snapshot is undoable.
- **The path** (which steps happened) is kept only if something keeps the log. The snapshot alone throws it away, as the
  tree's fall can be real without reality keeping it.

In a closed world the steps are themselves carried by other carriers (the surroundings), so the path ends up written
into the joint state of everything, not into the one carrier. Unitarity covers that joint state. Whether the path is kept
is then the question of whether the surroundings' record is kept, which is the rest of this page.

### Step 3, a miss: one carrier never scatters (L4)

The first try at scattering was to follow one blob of points through a long chain of law steps on dial 2/3. It does not
scatter. A law step is a straight line, so the blob stays one blob with every point in the same order (or all flipped),
and its width changes by exactly |M|, the product of the slopes (L4). Its entropy changes by log|M| and nothing else, and
that change is undone with the steps.

This is a bound on the operation, kept on purpose: **the operation's own step cannot turn order into disorder for a single carrier.**
It also answers an item left open on the [time study page](../), which asked whether k > 0 composition makes
coarse-grained entropy grow: for one carrier, only by the stretch log|M|, with no mixing. Scattering has to come from
many carriers, each with its own step.

### Step 4: many carriers scatter, and entropy is the scattering (L5)

![400 carriers on a loop spread from one bin to all twenty; coarse entropy rises from the clumped moment in both directions while the exact record stays constant](figures/al2_scatter_entropy.png)

Take 400 carriers on a loop of length 1 (a closed box), all starting inside [0, 0.01), which is one bin of a 20-bin
coarse view. Each carrier gets its own law step on dial k = 0, a shift by its own amount: a velocity. Then let time run.

The coarse entropy, the Shannon entropy of the 20-bin histogram, goes from 0 at t = 0 to 2.97 by t = 100, against a
maximum of ln 20 = 3.00. All 400 positions stay distinct and exact; nothing merges and nothing is erased. The disorder is
in what the view can tell apart, not in the record. This is "entropy as the scattering itself", order moving to
disorder, made exact.

A side finding worth keeping: with steps of small denominator the carriers come back together. With velocities in
thousandths, all 400 line up on tenths at t = 100 and the entropy falls back toward 2.3. That is a Poincaré recurrence,
and it too says the record was never lost. The check uses steps with a large prime denominator to keep it out of the way.

### Step 5: the record is all still there (L6)

At t = 100, undo every carrier's step exactly: all 400 land on their exact starts and the coarse entropy is 0 again. This
is Loschmidt's old objection to a one-way entropy law, and it has a laboratory version: Hahn's spin echo (1950), where
spins that have fanned out until their signal vanishes are flipped and refocus into an echo. Scattered records can be read
back, given the steps.

### Step 6, the tension: the steps carry no arrow (L7)

The carriers' velocities come in ± pairs from the same start, so the picture at time −t is exactly the picture at +t (L7,
and the right panel above). Entropy rises away from the clumped moment toward the future and toward the past alike.

So the hypothesis does not derive time's arrow. It moves the question to why the log started clumped, which is the "past
hypothesis" of the physics literature (Albert 2000). Page [4.4.2.6](../4_4_2__one-equation/4_4_2_6__record-arrow/) found
the same for records: they point away from a blank moment, whichever side of now it sits on. The record arrow, the entropy
arrow and the reading arrow of this page are one arrow, fed by one extra input.

### Step 7: reading back needs the whole index (L8, L9)

![Left: undoing with the steps rounded to 2, 3 or 4 digits loses the echo near t = 5, 42 and 414. Right: knowing the exact steps of 100 carriers reads that slice back while the other 300 stay scattered](figures/al3_reading_back.png)

Now undo with each step known to only d decimal digits. The share of carriers that land back in their start bin drops
below one half near t = 5, 42 and 414 for d = 2, 3 and 4 (L8). Each extra digit of the record buys about ten times more
time. The record is perfect; a reader with less than all of it loses the past at a rate set by how much they're missing.

Here the loss grows only in proportion to time, because free carriers don't amplify errors. In chaotic systems small
errors grow exponentially, so reading back gets exponentially harder; that is known physics (the Loschmidt echo
literature) and is not tested here with law steps.

An index for one slice reads that slice back (L9). Knowing the exact steps of every fourth carrier undoes those 100 alone:
their entropy goes back to 0 while the other 300 stay at 2.97.

### Step 8: a view is a law element (L10)

Add 50 carriers that share one step v to the scattered crowd. In the view y = x − v·t, which is itself a law element (the
shift −v·t on dial 0), those 50 sit still and read as one clump, entropy 0, while the crowd as a whole sits at 2.90 (L10).
In physics this is a co-moving frame, Galilean and well known. In this project's language it is the operation's change of view:
the right view makes a slice of the log readable, which is the "index" of the hypothesis.

## Round 2: many event streams, and depth as the arrow

The second round carries the software picture further. Rerunning an event stream takes time, effort and energy, so in
computing separate jobs create snapshots in time, so that the data can be queried without replaying the event stream.
And the universe has not one stream but a very large number. Some relate to each other in very similar ways, so that
geometry shows them all behaving the same and their behaviour can be trusted; others are chaotic; but at the core they
are all event streams. The tentative reading of entropy: it measures how hard it is to piece that information back
together in an orderly way, having to rerun the transactions to see it, which nature sometimes has to do at a cost.
Nature, on this picture, keeps no snapshot jobs of its own.

The position taken on what makes the future new: new information is new the way the next digits of pi are new,
fixed by a rule, yet not known until someone works them out. It is made explicit, not drawn at random. This is
Bennett's **logical depth** (how long the shortest description takes to run) and Wolfram's **computational
irreducibility** (no shortcut beats running the steps), and the project takes that side of the debate. So the candidate arrow
is depth piling up step by step. Bennett's slow-growth law says depth can only build up gradually, so a deep state is
evidence of a long history.

### What the operation can check

![Two families of streams on the torus. The shear keeps a clump as one thin band; the cat map scatters it within eight steps. Right: digits of the start needed to replay the stream, one per doubling for the shear, about 1.39 per step for the cat map, the same backward](figures/al4_regular_and_chaotic_streams.png)

**Both kinds of stream are law steps (L11).** One level up from numbers, the operation acts on matrices: the element A on dial k
is the move v ↦ (I + kA)v, and composing elements by A ∘ B = A + B + k·AB is exactly multiplying the matrices. On the
torus (a square with its edges glued) two elements at k = 1 make the two kinds of stream described above:

- **A regular stream:** the shear, A = [[0, 1], [0, 0]], so (x, y) ↦ (x + y, y). A clump becomes a thin band and stays one.
- **A chaotic stream:** Arnold's cat map, A = [[1, 1], [1, 0]], so (x, y) ↦ (2x + y, x + y). A clump is smeared over the
  whole torus within about eight steps.

Both have determinant 1 and integer entries, so both undo exactly on the torus: 50 cat steps forward and back return 20
exact starting points exactly. So the chaotic streams keep the log too: they are still all event streams.

**Piecing it back together costs digits (L12, L13).** Give a reader the true start to d binary digits and let them rerun
the stream. Count the steps until their replay leaves the true one's coarse cell.

- For the **shear**, the replay lasts from about 30 steps at d = 8 to about 6 × 10¹¹ steps at d = 40. One more digit
  doubles the replay length, so replaying t steps costs only about log₂ t digits (L13).
- For the **cat map**, each step replayed costs about 1.37 more binary digits (measured). The exact rate is
  ln(φ²)/ln 2 = 1.39, the map's Lyapunov exponent, which by Pesin's formula is its **Kolmogorov–Sinai entropy rate**
  (L12). Brudno's theorem says the same number is the rate at which a typical trajectory's information content grows.

So "how hard it is to piece it back together" has a known, measurable form: for a chaotic stream it is the KS
entropy, the cost per step of rerunning the transactions, and it is the same number however the stream is read.

**Snapshots exist, but they don't make chaos cheap (L14).** Associativity means any run of law steps folds into one
element, so a snapshot is always available: 1000 steps fold in 15 compositions by repeated squaring, for either stream.
But the snapshot's own size tells the story. The shear's 1000-step snapshot is [[1, 1000], [0, 1]], 10 bits. The cat map's
has entries of 1389 bits, 1.39 bits per step folded. The cost of rerunning has not gone away; it has moved from time into
digits. In the software terms above, a snapshot job for a regular stream is cheap and one view summarises many streams; for a
chaotic stream the snapshot is as expensive as the replay it saves.

This is also a **bound on the operation kept on purpose**: the operation's composition is the opposite of irreducible. A run of
identical law steps can always be shortcut by folding. Any depth in a log of law steps has to come from what is written
in it (which step comes next, like which digit of pi comes next), or from the cost of the digits, not from composing.

### What depth fixes, and what it doesn't

- **It fixes the first limit's form.** The first round found that entropy rising needs a clumped, low-entropy start
  (step 6). Depth doesn't need that: a start can look completely disordered and still be shallow, like the digits of pi,
  which look random but come from a short rule. So depth swaps "a clumped start" for "a simple start", a start with a
  short description. Whether that is a weaker or more natural assumption is open.
- **It doesn't fix the two-way symmetry.** The cat map's undo is chaotic at the same rate, so replaying toward the past
  costs exactly what replaying toward the future does: 1.39 bits per step both ways (L15). From a simple moment, depth
  grows in both directions of time, just as entropy did. The arrow still points away from a special moment; depth changes
  what makes the moment special, not the fact that one is needed.
- **The earlier limit stays on the page as a bound.** The steps alone give no direction (L7), and that is still true.

## Can any of it be tested?

Honest answers, each with what it would show:

- **Does reality keep the log at all?** The first half of the hypothesis is ordinary unitary quantum theory, so it predicts
  nothing new. Its live rival is objective collapse (Diósi–Penrose, GRW, CSL), which would erase information. Collapse
  models predict tiny heating and spontaneous radiation. An underground experiment at Gran Sasso (Donadi and coworkers,
  published 2020–21) ruled out the simplest, parameter-free version of Diósi–Penrose; other versions remain open. **If
  collapse is ever seen, the log has erasures and the first half of this page fails.** That is a bound to keep.
- **Can scattered records be read back?** Yes, when the steps are known and controlled: spin echoes, Loschmidt echoes and
  quantum eraser experiments (Scully–Drühl 1982; Kim and coworkers 2000) all do it, and all fail as control precision runs
  out. Step 7 is a cartoon of that.
- **Do black holes keep the log?** The current picture (Page's curve, 1993; Hayden and Preskill's "black holes as mirrors",
  2007) is that information comes out, but scrambled across the radiation: kept, and very hard to read. That is the
  hypothesis in its strongest setting, and it is known physics, not ours.
- **Does overwriting cost?** Landauer's bound says erasure has a minimum heat price, and reversible computing (Bennett
  1973) can in principle avoid it. An array universe would pay that price on every overwrite; a log universe need not.
- **A test from the axioms itself?** None yet. The nearest candidate is open item 3 below: if "the best view" can be scored
  by how much entropy it removes, that is a number one could compute and compare.

## What's open

1. **Derive the arrow.** The clumped start is an input here, as in [4.4.2.6](../4_4_2__one-equation/4_4_2_6__record-arrow/).
   Nothing in the axioms yet says the log had to start clumped. [4.4.20](../4_4_20__grown-helix/) narrows this: an arrow can
   sit only on the climb ln|m| of a law step, and the missing input is one bit, which half of the climb is the future.
2. **Where do many different steps come from?** One carrier can't scatter (step 3). Scattering here comes from giving each
   carrier its own step and a closed box, both put in by hand. Whether the operation at many places (many dials, many centres,
   as in the vortex pages) supplies that on its own is open.
3. **Which view reads the most back?** A view that removes the most coarse entropy from a scattered state is a precise
   form of "finding the best view". Scoring views that way, and searching over law elements and the plane law's
   non-commuting steps, is untried.
4. **State or path?** The operation keeps the state of every carrier. Whether reality also keeps the path, the log rather than
   the snapshot, is the tree-in-the-forest question, and step 2 only sharpens it.
5. **The plane law could mix.** On the plane, law steps don't commute, so a single carrier might fold and scatter where the
   one-number law can't. That is the natural next check.
6. **Depth needs a simple start, and still points both ways (L15).** Which is the better extra input, a clumped start or a
   short description, is open; neither comes from the axioms yet.
7. **Varying steps.** The operation's own composition can always be folded (L14), so irreducibility must come from a log whose
   steps vary. Whether a log of varying law steps can be shown to have no shortcut is untried.
8. **Penrose.** If gravity collapses states, information is erased and the hypothesis needs an exception at that scale.

## Assumptions

- **The operation's steps.** An element a on dial k acts as y = (1 + k·a)x + a, used only away from the wall a = −1/k, where it
  has an undo element. Steps are rational numbers so every check is exact.
- **Modeling choices in the scattering demo, not from the axioms:** the carriers live on a loop of length 1 (the wrap is a
  closed box put in by hand); each carrier has its own step on dial k = 0 (a shift); the 400 carriers start clumped in
  one bin (the clumped start is an input); velocities come in ± pairs from shared starts so that time symmetry is exact;
  steps have a large prime denominator to keep recurrences out of the window.
- **Entropy.** "Coarse entropy" is the Shannon entropy of a 20-bin histogram, in nats; the bin count is a choice. "The
  exact record" is the list of positions and steps, kept exactly; for a finite set of distinct points under a bijection
  its information never changes. For one carrier on a dial k ≠ 0 the differential entropy of a blob shifts by log|M|
  (L4), so "fine-grained entropy is fixed" holds for the shift dial and for the count of distinct states, not for
  differential entropy under a stretch.
- **Round 2 (L11 to L15).** The streams live on the torus, the unit square with its edges glued (a modeling choice, like the
  loop in round 1). The two streams are fixed law elements at k = 1 on 2×2 matrices; a reader's start is the true start
  cut to d binary digits; "leaves the true cell" means the two replays differ by more than 1/20 in some coordinate; 12
  random starts with 200 binary digits each, d from 8 to 40. The digits-per-step rate is a fitted slope compared with the
  known value within 0.15 bits; logical depth itself is not computed (it isn't computable in general), only replay cost.
- **Echo.** "Back" means within 0.01 of the true start on the loop; steps are rounded to d decimal digits.
- **What is checked how.** L1 to L15 are exact checks in fractions on chosen examples, not proofs. The group facts behind
  L1 to L3 are proved in Lean for the library's cases named in step 1; nothing new on this page is in Lean.
- **The hypothesis itself** (time's arrow as the gap between writing and reading) is a reading, not a theorem, and is not
  checked by anything here.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Law steps are undoable away from the wall; chains fold associatively | known (group math), proved in the library | Lean `circK_assoc`, `circInv_circ`; [0.1](../../../0__trunk/) |
| Unitary evolution keeps information; black holes give it back | known | Hawking 2004 concession, published 2005; Page 1993 |
| Information leaves a black hole scrambled, hard to read | known | Hayden–Preskill 2007; Sekino–Susskind 2008 |
| Erasure costs at least kT ln 2 per bit; reversible computing can avoid it | known | Landauer 1961; Bennett 1973; measured by Bérut et al. 2012 |
| Coarse-grained entropy grows while fine-grained entropy is fixed under reversible steps | known | Gibbs 1902 (coarse-graining); Ehrenfests |
| Exact reversal undoes the spread; spin echo does it in the lab | known | Loschmidt 1876; Hahn 1950 |
| Reversible laws give an arrow only with a low-entropy start | known | Albert 2000 (past hypothesis); Zeh |
| Scattered which-path records can be erased or read back | known | Scully–Drühl 1982; Kim et al. 2000 |
| Gravity-induced collapse would erase information; simplest Diósi–Penrose ruled out | known | Penrose 1996; Diósi 1989; Donadi et al. 2020–21 (Gran Sasso) |
| One carrier under the operation never scatters; entropy changes only by log\|M\| (L4) | known math (an affine map is monotone), stated here as a bound on the operation | — |
| A snapshot of law steps keeps the state and drops the path; on one dial it drops the order too (L3) | known math (commutative group), new framing as array vs log | — |
| Reading back with d-digit steps lasts about 10ᵈ times longer per digit for free carriers (L8) | known physics in a toy, linear because nothing is chaotic | — |
| Chaotic maps cost their Kolmogorov–Sinai entropy per step to predict; KS entropy = sum of positive Lyapunov exponents; it is also the information growth rate of a trajectory | known | Kolmogorov 1958; Sinai 1959; Pesin 1977; Brudno 1983 |
| Arnold's cat map is a chaotic, invertible automorphism of the torus with entropy ln φ² | known | Arnold and Avez 1968 |
| Logical depth grows slowly; some processes have no shortcut | known definitions and claims, debated | Bennett 1988; Wolfram 2002 |
| The shear and the cat map are law elements at k = 1 on matrices; replay cost per step = KS entropy (L11 to L13) | known math, new framing as the operation's regular and chaotic event streams | — |
| A snapshot (fold) always exists by associativity, but for a chaotic stream it is as big as the replay it saves (L14) | known math, stated here as a bound: the operation's composition is never irreducible | — |
| Depth as the arrow swaps a clumped start for a simple start, and still grows both ways (L15) | **open**; the position taken here (Bennett, Wolfram), the two-way bound checked here | tally row U29 |
| Time's arrow is the gap between cheap writing and hard reading of a kept log; entropy is the scattering | **open hypothesis**, a reading of known pieces; this page's question and framing, Nov 30 | tally row U29 |

No new mathematical fact is claimed, so nothing goes to the [new-facts levers](../../../9__reviews/9_3_4__new-facts-levers/)
yet. Tally rows: K42 (the physics anchors), K43 (chaos, KS entropy and depth) and U29 (the hypothesis) in [KNOWN-VS-NEW.md](../../../../docs/KNOWN-VS-NEW.md).

## Sources

- R. Landauer, "Irreversibility and heat generation in the computing process", *IBM J. Res. Dev.* (1961).
- C. H. Bennett, "Logical reversibility of computation", *IBM J. Res. Dev.* (1973).
- A. Bérut et al., "Experimental verification of Landauer's principle linking information and thermodynamics",
  *Nature* (2012).
- E. L. Hahn, "Spin echoes", *Phys. Rev.* (1950).
- M. O. Scully and K. Drühl, quantum eraser proposal, *Phys. Rev. A* (1982); Y.-H. Kim et al., "A delayed choice quantum
  eraser", *Phys. Rev. Lett.* (2000).
- S. W. Hawking, "Information loss in black holes", *Phys. Rev. D* (2005), after his 2004 concession; D. N. Page,
  "Information in black hole radiation", *Phys. Rev. Lett.* (1993).
- P. Hayden and J. Preskill, "Black holes as mirrors", *JHEP* (2007); Y. Sekino and L. Susskind, "Fast scramblers",
  *JHEP* (2008).
- R. Penrose, "On gravity's role in quantum state reduction", *Gen. Rel. Grav.* (1996); L. Diósi, *Phys. Rev. A* (1989).
- S. Donadi et al., "Underground test of gravity-related wave function collapse", *Nature Physics* (online 2020, issue
  2021).
- J. W. Gibbs, *Elementary Principles in Statistical Mechanics* (1902); D. Z. Albert, *Time and Chance* (2000); H. D. Zeh,
  *The Physical Basis of the Direction of Time*.
- A. N. Kolmogorov (1958) and Ya. G. Sinai (1959) on the entropy of dynamical systems; Ya. B. Pesin, *Russian Math.
  Surveys* (1977); A. A. Brudno, *Trans. Moscow Math. Soc.* (1983); V. I. Arnold and A. Avez, *Ergodic Problems of
  Classical Mechanics* (1968).
- C. H. Bennett, "Logical depth and physical complexity", in *The Universal Turing Machine: A Half-Century Survey*
  (1988); S. Wolfram, *A New Kind of Science* (2002), on computational irreducibility.
- M. Fowler, "Event Sourcing" (2005), for the software picture of logs and snapshots.

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 15 exact checks: L1 to L10 (round 1), L11 to L15 (round 2) |
| [`checks_output.txt`](checks_output.txt) | saved output, 15 of 15 pass |
| [`results.json`](results.json) | coarse entropy over time, echo-loss times, round 2 replay costs, each check's line |
| [`figures.py`](figures.py) | draws the four figures (numpy, matplotlib) |
| [`figures/`](figures/) | al1 the idea, al2 scattering and entropy, al3 reading back, al4 regular and chaotic streams |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
