# Is the partial power set the causal order's down-sets? And is Rideout and Sorkin's random growth a deterministic log seen from above?

**Tree [4.4.24-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 1.4 (the power set dials) · follows [4.4.19](../4_4_19__append-only-log/) to [4.4.22](../4_4_22__written-dial/) and [1.4.6](../../../1__dials/1_4_6__fractional-powerset-dials/)

> **Brought onto main Dec 2, 2026.** Written Dec 1 on a side branch and kept there until the tidy-up. Since then [C88 and C96](../../../../docs/AXIOMS.md) made the order-free reading exact: the scalar operation is the order-free slice of straight-line maps, and the full maps, where order matters, stay in the theory. So where this page says "the operation is the rule for what is not ordered", read the scalar operation; stacking by lines y = mx + b is the part where order matters.

> **Names:** "partial power set" is the phrase for a slice of all subsets; here it is made exact as the
> **down-sets** of an order (order ideals; Rideout and Sorkin's **partial stems**). It is not the *fractional* power set
> of [1.4.5](../../../1__dials/1_4_5__fractional-powerset/), a size between X and P(X). "Log" is the append-only record of
> [4.4.19](../4_4_19__append-only-log/), not a logarithm. "Dust universe" is Rideout and Sorkin's name for growth where
> nothing is ever related. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![A five-element causal set and its partial power set: the 9 down-sets among its 32 subsets, the past cones in orange, and one birth order as a path up](figures/ps1_the_partial_power_set.png)

**Status: open.** Dec 1, 2026. then sharpened three times while the work ran, and
followed by a second round on short seeds (Step 7). Checks: [`checks.py`](checks.py) (tools in [`causets.py`](causets.py))
→ [`checks_output.txt`](checks_output.txt), **11 of 11 pass**, about 0.5 seconds, exact fractions and integers; and
[`checks_seed.py`](checks_seed.py) (tools in [`seedlib.py`](seedlib.py)) → [`checks_seed_output.txt`](checks_seed_output.txt),
**8 of 8 pass**, about 0.6 seconds. The heavy runs behind Step 7 are [`seed_sweep.py`](seed_sweep.py) →
[`seed_sweep.json`](seed_sweep.json) and [`iterative_fit.py`](iterative_fit.py) → [`iterative_fit.json`](iterative_fit.json)
(about 30 and 4 seconds, run by hand). Numbers in [`results.json`](results.json). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/) ps1 to ps3; ps4 and ps5 come from the two heavy runs. Hashes: [`SHA256SUMS`](SHA256SUMS). Lean (core Lean, no
mathlib): [`lean/Lean_4_4_24__DownSetGrowth.lean`](lean/Lean_4_4_24__DownSetGrowth.lean), compiled by CI's topic-file
build (it could not be compiled here). Claims C36, C37 and C42 in [CLAIMS.md](../../../../docs/CLAIMS.md).

## The answer first

**Second round (Step 7), first: a short seed is enough to look random, as long as the writer has room.** An operation step
run on whole numbers is the classic seeded random-number generator, so the test was direct. With the seed as a number,
the writer passes every test we ran once its seed holds at least as many bits as log₂ of the bits it is asked for: of
8, 16, 32 and 64 bits, **8 and 16 fail and 32 and 64 pass** for a million bits (the threshold is 20 bits there,
and 16 bits is enough for 65,000). The grown causal sets are weaker tests still: only the 8-bit seed is caught every time. With
the seed as switches that pick the rule, **the number of switches doesn't matter: zero switches already pass**, if every
piece multiplies and the state is big enough; any switch that can fire the dial-0 piece (adding without multiplying)
fails. the iterative search settled in three passes and its "closest fit" turned out to be luck: on a fresh
reference it is no closer than any other random-looking stream. So the exact match of Step 5 needs a seed as big as the
growth, but passing every test needs only a seed big enough not to repeat. That is a weaker kind of agreement, and
Step 7 says how much weaker.

**First round:**

**Yes, the partial power set is the down-sets, and much of it we had already met in disguise. The one new piece is a
split: things side by side combine by the operation, things one after another combine by maps y = mx + b, where order
matters. And Rideout and Sorkin's random growth can be written exactly by a deterministic writer made of operation steps; the
randomness is then the coarse view of a seed. But that costs as many seed digits as the growth has links, the writer has
to be chaotic, and inside their own rules the only growth that is deterministic in the order itself is the empty one.**

1. **The partial power set is the down-sets (B1, known).** The subsets of a causal set that keep their whole past form
   a lattice. Its building blocks are exactly the past light cones, and by Birkhoff's theorem (1937) they rebuild the
   order. Every path up the lattice is one birth order. By Hawking–Malament the order fixes the geometry up to scale, and
   counting fixes the scale. So this slice of the power set carries the whole story, as the call guessed.
2. **Seen before, in disguise.** For an unordered set the down-sets are the whole power set, and their weighted count
   is the operation, 1 + (t₁ ∘ … ∘ tₙ): that was [1.4.6](../../../1__dials/1_4_6__fractional-powerset-dials/). "Birth order is
   gauge" on [4.4.21](../4_4_21__written-edge/) (W10, W11) is the statement that a field of the operation depends on the down-set
   reached, not on the path up the lattice. And the open question of where each new element is born is the question of
   which down-set it sits on.
3. **New: side by side is the operation, one after another is y = mx + b (S1, S2, proved in Lean).** Counting down-sets,
   pieces side by side multiply their counts, and two points of weights k·a and k·b give exactly 1 + k(a ∘ₖ b). A piece
   stacked on another composes as maps: each order is the line y = mx + b with m its whole weight and b the rest, and
   stacking is composing. The operation commutes; stacking does not. This explains two results it wasn't built for: why the
   operation can't tell a log from its reverse ([4.4.20](../4_4_20__grown-helix/), H1) and why the scalar operation ignores birth
   order (4.4.21, W10). The operation is the rule for what is *not* ordered.
4. **Bound: real causal sets are rarely built that way (S3).** Side by side and one after another make only the orders
   with no N shape. Points scattered in a 1+1 spacetime have an N almost always (95% of 10-point sets).
5. **Rideout and Sorkin, read in full (G1).** Their growth adds one element at a time on a partial stem, which is a
   down-set, with chances fixed by general covariance and Bell causality. Their formula checks exactly, and t_n = t^n is
   transitive percolation.
6. **Bound: no determinism in the bare order (G2).** In their family the only growth with no chance in it is their
   "dust universe", where nothing is ever related. A chain needs p → 1 and is never reached.
7. **the reading works, exactly (W1, proved in Lean).** A writer made of the maps y = px and y = (1 − p)x + p, run
   from one seed, writes transitive percolation exactly. So their covariance and Bell causality hold for it exactly:
   their dice can be a deterministic log seen from above.
8. **The price (W2, W3).** The seed is spent, never saved: n elements use n(n − 1)/2 digits, the full entropy of the
   growth. Chaotic writers pass for the dice (the digits of √2, the cat map); regular ones fail (a rotation, a rational
   seed). That cost per element is exactly the entropy of [4.4.19](../4_4_19__append-only-log/)'s chaotic streams.
9. **Second round: a short seed passes the tests (Step 7, Q1 to Q8, claim C42).** The operation's step on whole numbers mod
   2^w is a linear congruential generator, and every such generator with an odd increment is an operation step (proved in
   Lean). A 64-bit seed, a 32-bit seed, or squaring by the operation with a 32-bit seed grows causal sets that no test here tells
   from a strong reference. What it takes is a seed of about log₂(bits read) bits, not one as big as the growth.

**Does it open a lead?** Yes, a modest one, with its edges marked. The deterministic writer under the dice is
consistent with Rideout and Sorkin and adds no prediction yet. Step 7 shows a *short* rule with a short seed does match
their statistics, as far as any test here can see, which is the half of the question that is cheap: computing has known
it since the 1950s. The half that would make it physics, a rule for where each element is born taken from the log
itself, is still open.
The series/parallel split is small but it is compression: it puts the operation's commutativity and the order's direction in
one picture.

## How it came up

On the call, after causal sets came up, the maintainer said (recorded): "that actually kind of ties back to that power set uh,
partial power set idea we were looking at earlier ... the power set of everything is like this one power set and then
the power set of these two particles might be its own ... if you start thinking about reality in terms of power sets and
where to draw the line between sets ... that kind of yields some functions we might be able to have for this uh,
toolkit." Also: "every particle ... is part of a lot of different sets", and reality as a distributed system, with causal
consistency rather than a global clock. The call's assistant offered to tie the down-sets of a causal set to that idea;
he said "Yeah, that'd be great."

Then, while the work ran, he added three things:

- "have we already looked at this in disguise? Because I feel like we're coming around to ... the same ideas ... from a
  different angle." (Answered in Step 2.)
- "let's read that whole paper for Rideout and Sorkin to make sure. ... Sequential growth sounds awesome. It sounds
  exactly like what I believe it to be." Then: "we could at least compare them and see which one's more precise."
  (Step 4.)
- Last, before dinner: "I was thinking maybe that their law is one step above mine cuz ... the randomness and all that
  might show up the same, but I think there's a deterministic cause to the randomness ... it might not be a direct
  comparison." (Step 5. This reframing turned out to be the right test.)

After the first round, on another call, he said (recorded): "I think it looks random. but I think it's actually
determinism underneath." Asked whether nature needs true randomness or randomness good enough to pass every test: "I
think that's it. Randomness, uh, the latter." He said yes to testing a small-seed writer; to sweeping seed sizes 8, 16,
32 and 64 bits ("you have to choose how big it is... how many different possibilities you want to have"); to a second
version where "the seed might not be just a number, but rather a set of switches, like different configurations",
perhaps "a function at its heart" ("instead of just having one number, it might be ... a few different ones. I don't
know how many"); and to "an iterative approach and see which ones create the closest fit, and then kind of go from there
and try again." (Step 7.)

## The steps, including the misses

### Step 1: find the earlier idea

A search of the repo for "power set", "partial", "subset" and "lattice" found two pages:
[1.4.5](../../../1__dials/1_4_5__fractional-powerset/) (a *fractional* power set, a size between X and P(X), which is a
different idea) and [1.4.6](../../../1__dials/1_4_6__fractional-powerset-dials/) (the power set with one dial per element,
where each element takes part only partly). Nothing used "partial power set" for a slice of subsets. So the page builds
from his words on the call. The closest earlier fact is 1.4.6's first finding: weigh each subset by the product of its
members' dials, and the total is (1 + t₁)⋯(1 + tₙ) = 1 + (t₁ ∘ … ∘ tₙ).

### Step 2: the slice that keeps its past (B1), and what repeats

Take any causal set: elements with "is in the past of". Call a subset a **down-set** if it contains the whole past of
each of its members. Not every subset is one: in Figure 1, {c} is not, since c's past {a, b} is missing. Of the 32
subsets of that five-element set, 9 are down-sets. This is a "partial power set" in an exact sense, and it is old,
well-studied mathematics:

- **The down-sets form a lattice**, closed under union and intersection (checked on 12 causal sets, 202 down-sets).
- **Birkhoff's theorem** (1937): the down-sets that are not the union of two smaller ones are exactly the **past light
  cones** of single elements (orange in Figure 1), and from them the order can be read back. So nothing is lost by
  keeping only this slice. Every down-set is the union of the cones of its newest members, and those newest members
  form an **antichain** (Rideout and Sorkin: "there is a one-to-one correspondence between partial stems and
  antichains").
- **Every path up the lattice is one birth order.** The paths from {} to the whole set are exactly the linear
  extensions, the orders in which the log could have been written (514 of them over the 12 sets). Relativity of
  simultaneity is then a picture: many paths, one lattice.
- **Hawking–Malament** (Hawking, King and McCarthy 1976; Malament 1977): the causal order fixes spacetime's geometry up to a
  local scale, and in causal set theory counting elements fixes the scale ("order + number = geometry"; Bombelli, Lee,
  Meyer and Sorkin 1987). So lattice → order → geometry.
- **The distributed-systems reading is known too.** In a distributed computation the "happened before" order (Lamport
  1978) has down-sets called **consistent cuts**: the global states an observer could see without a global clock. They
  form exactly this lattice (Mattern 1989). A distributed system with causal consistency instead of a global clock is
  this picture, already worked out in computing. Computing had it from physics: Lamport credits special relativity, where
  events have only a partial order, with the difference that relativity counts the signals that could be sent and he
  counts only the messages that were. The history, and the conjecture that reads the universe this way, are in
  [INTUITIONS.md](../../../../docs/INTUITIONS.md#the-universe-as-a-distributed-system).

**What repeats earlier work.** Three things on this page were already in the repo under other names:

| Here | Seen before as | Where |
|---|---|---|
| For an unordered set every subset is a down-set, and the weighted count is 1 + (t₁ ∘ … ∘ tₙ) | the power set with one dial per element | [1.4.6](../../../1__dials/1_4_6__fractional-powerset-dials/), finding 1 |
| A field of the operation depends on which down-set is reached, not on the path up | "birth order is gauge for the scalar operation" | [4.4.21](../4_4_21__written-edge/), W10 and W11 |
| Where is the next element born? = which down-set does it sit on? | the open question left by the log pages | 4.4.21 "What's open" 1; 4.4.20's causal-set section |
| Rideout–Sorkin growth, the arrow put in by construction, Hawking–Malament | summarised (not read in full) | 4.4.20 and 4.4.21 |

So yes, much of this is the same ground from a new angle. What follows is what the angle adds.

### Step 3: side by side is the operation, one after another is y = mx + b (S1, S2)

![Side by side the counts multiply, which is the operation; one below the other the orders compose as lines y = mx + b and order matters; and the share of real causal sets with no N shape falls fast](figures/ps2_series_parallel_and_the_bound.png)

Weigh each element by a number t and each down-set by the product of its members' weights. Two ways of putting orders
together then behave very differently.

- **Side by side** (A + B, nothing related across): a down-set is just a pair, one from each, so **counts multiply**
  (S1, 40 random cases). For single points of weights k·a and k·b this is (1 + ka)(1 + kb) = 1 + k(a ∘ₖ b): **the operation**
  (S2). For n points it is 1.4.6's total again.
- **One after another** (A wholly below B): a down-set is either a proper down-set of A, or all of A together with a
  down-set of B. Write A as the line **y = mx + b** with m = A's whole weight and b = the weight of its proper down-sets.
  Then stacking A under B is **composing their lines**, and the count is the composite at x = 1 (S1, all 40 cases). A
  chain is the nested map 1 + t₁(1 + t₂(1 + …)), Horner's rule (S2).

These are not the same rule. The operation commutes; composing lines does not. In all 40 random cases, A below B and B below A
counted differently (Lean: a point of weight 1 below a point of weight 2 counts 4, the other way round 5). The operation is the
part of y = mx + b that ignores order: its elements are the lines through one shared point, x = −1/k, which commute. The
lines in general don't.

That one split explains two earlier results it was not built for. [4.4.20](../4_4_20__grown-helix/) found that the operation
cannot tell a log from the same log run backward (H1): it can't, because the operation is the rule for things side by side,
and side by side has no before and after. [4.4.21](../4_4_21__written-edge/) found that the scalar operation's field ignores
birth order and the matrix operation does not (W10): the scalar operation is the side-by-side rule, the matrix operation is not
commutative. Order, the arrow of the log, lives in the stacking, in the full family of lines.

**A bound kept (S3).** Side by side and one after another build only the orders with no **N shape** (four elements with
a < c, b < c, b < d and nothing else between them; Valdes, Tarjan and Lawler 1982). Real causal sets have Ns everywhere.
Scattering points at random in a 1+1 spacetime diamond: 85% of 4-point sets have no N, 42% of 6-point, 28% of 8-point,
5% of 10-point (40 samples each). So the operation and the lines together can count the past of a toy order, not of
spacetime. Counting an N needs the whole lattice, not a formula from two pieces. That is the edge of this tool.

### Step 4: Rideout and Sorkin, read in full

The paper (Rideout and Sorkin, *A classical sequential growth dynamics for causal sets*, Phys. Rev. D 61, 024002, 2000;
arXiv gr-qc/9904062, v3) was read in full from arXiv. What it does, in its own terms:

- **Growth one element at a time.** Each new element is born "either to the future of, or unrelated to, all existing
  elements" (internal temporality). Its past is a **partial stem**: "a finite subset which contains its own past". That
  is a down-set. So the place a new element is born is a choice of one down-set of what exists.
- **No universal now.** The birth labels are "fictitious"; the process is not happening in time but "constituting time".
  **Discrete general covariance**: the chance of growing a given causal set "is independent of the order of birth", that
  is, of the path up the lattice.
- **Bell causality** (their eq. 2): the ratio of chances of two births is unchanged if spectators unrelated to both are
  deleted. Plus a Markov sum rule (the chances of all children add to 1).
- **The general solution** (their eq. 12): the chance that the new element's past is a stem with ϖ elements and m newest
  members is λ(ϖ, m)/λ(n, 0), with λ(ϖ, m) = Σₖ C(ϖ − m, ϖ − k) t_k and couplings t₀ = 1, t_n ≥ 0. It depends only on
  ϖ and m. **Transitive percolation** is t_n = t^n with t = p/(1 − p): each newcomer links to each earlier element with
  chance p, then the transitive closure. Their samples include the "dust universe" (t₀ = 1, the rest 0) and t_n = 1/n!,
  their "candidate of the moment".
- **What they leave open** (their Sec. 7): whether some choice of t_n reproduces general relativity; whether Bell
  causality can be stated gauge-invariantly; and a quantum version (they point to the quantum measure).
- **On determinism**: the dynamics is "classically stochastic"; the paper makes no claim either way about a deeper
  cause.

Check G1 rebuilds their formula and confirms it exactly: from every four-element causal set the children's chances add to
1 (for t_n = t^n and for t_n = 1/n!), and t_n = t^n gives exactly the percolation chances p^m (1 − p)^(n − ϖ) of their
eq. 6, for all 16 four-element causal sets.

**Side by side with our log pages.**

| | Rideout–Sorkin growth | Our log and operation (4.4.19 to 4.4.22) |
|---|---|---|
| What grows | elements, one at a time, always to the future | entries of a log, append only |
| Where a newcomer goes | on a down-set, chosen by chance (eq. 12) | **not decided**: our open question |
| No universal now | general covariance, imposed on the chances | automatic for the scalar operation (4.4.21, W10), because it commutes |
| Arrow | put in by construction (births only to the future) | not forced by the operation (4.4.20); an extra bit, or uneven memory, or branching (4.4.21) |
| Deterministic? | no: classically stochastic | yes: values are fixed once the order is |
| Free numbers | the couplings t₀, t₁, t₂, … (one, p, for percolation) | the dial k |
| Recovers spacetime? | open, by their own account | not addressed |

**Which is more precise?** On the question of where things are born, theirs, plainly: they have a rule and we have none,
so they predict the shape of what grows (for any couplings) and we can't. On the values written once the shape is
given, ours is sharper, since it is deterministic with no couplings, but nothing measured yet tests those values.
Neither recovers a manifold-like spacetime. So as models of growth this is not a contest we win, and it is kept as a
bound: the operation has no birth rule.

**A bound inside their family (G2).** Could a deterministic rule live inside their framework? Look at eq. 12 from an
antichain of n elements: the newcomer above nothing has weight t₀ = 1, the newcomer above exactly k of them has weight
t_k. So growth with no chance in it needs t_k = 0 for every k ≥ 1, which is their dust universe: nothing is ever
related. The chain (everything in a line) needs t → ∞, which is never reached (at t = 10⁶ the chain's chance is still
below 1). Checked on 60 random coupling vectors with zeros: deterministic exactly when t₁ = t₂ = t₃ = 0. So determinism
cannot live in the bare order under their rules. If it is there, it must be hidden.

### Step 5: a deterministic writer under the dice (W1, W2, W3)

![A writer made of lines y = mx + b splits the seed interval at each step, link or no link, with widths p^links (1 − p)^gaps; chaotic sources pass for the dice and regular ones fail](figures/ps3_the_writer_under_the_dice.png)

the reframing is the right test: is their random rule the coarse view of a deterministic one?

**It can be, exactly (W1).** Take one seed, a point x in [0, 1). To decide each link, look at x: if x < p, write a link
and move x to x/p; otherwise write no link and move x to (x − p)/(1 − p). Both moves are lines y = mx + b. The seeds that
write a given string of links form one interval, the image of [0, 1) under the composite of the inverse lines y = px and
y = (1 − p)x + p, so its width is the product of their slopes, p^(links) (1 − p)^(gaps) (Lean: `cyl_slope`). Each
interval splits into its two children exactly at f(p) (Lean: `cyl_split`), so the strings of each length tile [0, 1).
A seed spread evenly over [0, 1) therefore writes each link with chance p, independently: transitive percolation. Check
W1 confirms the resulting chances over all 16 four-element causal sets equal Rideout and Sorkin's eq. 12, exactly.
Because the chances are theirs, general covariance and Bell causality hold for the writer exactly too.

**But it is easy, and that is the catch.** Any random rule can be written this way: every probability law is a
deterministic function of an evenly spread seed (the inverse-transform construction; for coin flips, the binary digits
of the seed). So W1 shows the picture is *consistent* with Rideout and Sorkin, not that it is better. Two facts
make the cost concrete:

- **The seed is spent, never saved (W3).** The n-th element reads n − 1 fresh digits, so n elements use n(n − 1)/2
  digits (at p = 1/2), exactly the entropy of the growth (6 bits for 4 elements). No shorter description of a random
  seed exists. This is [4.4.19](../4_4_19__append-only-log/)'s finding about chaotic streams again: a snapshot of a chaotic
  stream is as big as the replay it saves.
- **The writer must be chaotic (W2).** Feed the same percolation rule from four deterministic sources and compare the
  four-element sets it grows (2,500 each) with the exact chances. The distance is 0.026 for the binary digits of
  √2 − 1 and 0.037 for Arnold's cat map (an element of the operation on 2×2 matrices, as on 4.4.19), the same as real coin flips
  (0.038). It is 0.560 for a rotation x ↦ x + φ (a dial-0 operation step, regular, zero entropy) and 0.875 for the doubling map
  from the seed 1/7 (periodic). Regular streams cannot fake the dice; chaotic ones can.

The √2 result is the interesting one: a *short* rule with a *simple* seed passes every test we ran. But whether the
digits of √2 behave like coin flips forever (whether √2 is normal) is a famous open problem, so this stays a numerical
observation. It is the digits-of-π picture from 4.4.19 (new information fixed by a rule but not known until it is
worked out) in a testable form.

**Bell's theorem is not in the way here.** Rideout and Sorkin's growth is classical, and any classical random model has a
deterministic hidden-seed version (Fine 1982); Bell causality in their paper is a screening condition on classical
chances, not Bell's inequality. Bell's theorem bites only for a *quantum* growth: there a deterministic cause must be
nonlocal. The seed here is one seed for the whole universe, which is the nonlocal kind Bell allows (as in Bohm's
theory), so the picture is not ruled out, but a quantum version is untried.

### Step 6: two small tools for the toolkit (T1, T2)

The maintainer hoped the partial power set would give functions for the toolkit. Two came out, both known math, both small:

- **Which coefficients a two-variable jet may keep (T1).** The jet solver (page 7.2.9, on its own branch, not yet on main)
  works in one variable. In two, a truncated jet keeps some set of coefficients x^i y^j. It stays an algebra closed under
  both rates (∂x and ∂y) exactly when the kept set is a down-set of multi-indices (151 random down-sets pass; all 149
  other sets fail the rates, and 111 of those also lose associativity). This is the monomial-ideal fact behind sparse
  grids and "downward closed" index sets (Gerstner and Griebel 2003; Cohen and DeVore 2015). Tool: `is_downset`.
- **What a stepped PDE cell needs, and what can run at once (T2).** For a wave stencil, the cells one cell depends on
  are its past light cone, a down-set (`downset_closure`; widths 11, 9, 7, 5, 3, 1 back from one cell), and the cells
  that can be computed at once are the antichain layers (`wavefronts`), which here are the time rows. A half-finished
  computation can be restarted exactly when what is done is a down-set: a consistent cut. This is the domain of
  dependence of Courant, Friedrichs and Lewy (1928) in lattice language.

Both live in [`causets.py`](causets.py) with `downsets`, `linear_extensions`, `weighted_count` and the series/parallel
summaries.

### Step 7: how big a seed? (Q1 to Q8, seed_sweep.py, iterative_fit.py)

![Left: the share of seeds that pass all six tests, by seed size and by how many bits are read; the edge follows w = log2(bits read). Middle: the grown causal sets catch only the 8-bit seed. Right: with the seed as switches, passing depends on the pieces and the state, not on how many switches](figures/ps4_how_big_a_seed.png)

Step 5's writer matched Rideout and Sorkin exactly, but its seed was as big as everything it grew. the stance is
weaker and more practical: randomness only has to be good enough to pass every test. That can be tested directly.

**The operation's step is a seeded random-number generator (Q1, Q2).** Run the operation on whole numbers mod 2^w: x ← a ∘ₖ x =
(1 + k·a)·x + a. That is a linear congruential generator, the oldest seeded generator in computing (Lehmer 1949; Knuth,
*The Art of Computer Programming* vol. 2). And every such generator with an odd increment is an operation step, on the dial
k = (m − 1)·a⁻¹ mod 2^w (Lean: `lcg_is_law`); Knuth's own MMIX generator sits on one dial. With k divisible by 4 and a
odd it visits all 2^w states before repeating (Hull and Dobell 1962). The seed is the starting x: w bits. The writer
reads the top bit of each entry. A second writer uses the operation's own squaring, x ← x ∘₁ x, which is (1 + x) squared:
Blum, Blum and Shub's generator in the operation's coordinate, with a 32-bit seed.

**The tests.** Each writer is set against SHA-256 in counter mode, a strong reference (itself deterministic: nothing
we can run is truly random). Two kinds of test:

- **On the causal sets.** 300 sets of 30 elements grown by transitive percolation at p = 1/4, and seven statistics per
  set: number of relations (the ordering fraction), links, interval abundances N₁ to N₃ (pairs with 1, 2, 3 elements
  between them), longest chain, and the Myrheim–Meyer dimension read off the ordering fraction. Each statistic's spread
  is compared with the reference's by a two-sample Kolmogorov–Smirnov test, corrected for seven tries.
- **On the bits themselves.** Six standard tests from the NIST and Knuth batteries: ones and zeros balanced, runs,
  block frequency, the byte histogram, autocorrelation at lags 1 to 16, and collisions among 24-bit words. A writer
  passes when no test rejects at 1 in 1,000 after correcting for six tries.

**Seed as a number (Figure 4, left and middle).** Five seeds for each size from 8 to 64 bits, read for 2^14 to 2^22
bits:

| bits read | fails | passes |
|---|---|---|
| 2^14 and 2^16 | 8 to 14 bits | 16 bits and up |
| 2^18 | 8 to 16 | 18 and up |
| 2^20 (a million) | 8 to 18 | 20 and up |
| 2^22 | 8 to 20 | 22 and up |

The edge is the line w = log₂(bits read): a w-bit writer passes until it has come round once and starts repeating.
(Small seeds fail even before that: 14 bits fails at 2^14. A repeat is the giveaway, so Brennan's 8- and 16-bit seeds
repeat long before a million bits are read, and the collision and byte tests see it.) The reference passed every run.
The grown causal sets are much weaker tests: with 261,000 bits read, the seven statistics catch the 8-bit seed every
time (p below 10⁻³⁷ in Q4). At 10 and 12 bits one seed in three shows a weak signal (p of 0.001 to 0.003), and from 14
bits up nothing, not even the 16-bit seed that the bit tests already reject. A few hundred small causal sets
cannot see a repeat. Squaring by the operation with a 32-bit seed passes both kinds of test, but only with a well-chosen modulus: the
first one tried, 65519 × 65503, falls into short cycles and fails (Q7, kept).

**Seed as switches (Figure 4, right).** Here there is no number seed: the state starts at 0, and s switches spell a
word of pieces of the operation, the piece fired at step t being given by switch t mod s. So the switches choose the rule, not its
starting point. Every one of the 2^s configurations was run, for s = 0 to 6:

- **Two multiplying pieces (two operation steps of the MMIX kind), 64-bit state:** every configuration passes, for every s,
  including s = 0. One switch or six makes no difference.
- **Same pieces, 24-bit state:** all pass except 4 of the 16 four-switch words. **16-bit state:** every one fails.
- **A multiplying piece and a dial-0 piece (x ← x + a, adding without multiplying), 64-bit state:** only the one word
  that never fires the dial-0 piece passes, so the share falls as 1/2^s. Adding without multiplying is the rotation of
  W2, and one such step makes neighbouring bits agree too often.

So the answer to "how few switches" is none. Looking random comes from the rule (every piece multiplies) and from room
in the state (at least log₂ of what is read). The switches choose *which* random-looking universe, and their number is
the number of universes, as Brennan put it: how many different possibilities you want.

**the iterative search (Figure 5).** Score each setting by how far its seven causal-set statistics sit from the
reference's (a χ² over the seven means; two independent random-looking streams score between 2 and 16.5, typically
about 7). Pass 1 scored 33 settings: number seeds of 8 to 64 bits and switch words of 1 to 3 switches, including the
dial-0 pieces and small states. Each later pass scored the neighbours of the four closest (size up or down, the next
seeds, one switch flipped or added).

![Left: the best fit after each pass against the search reference, and the same setting against a held-out reference; right: all 71 settings scored, closest first, with only the 8-bit seeds and the dial-0 word standing out](figures/ps5_iterative_fit.png)

| pass | settings scored | best fit (search reference) | same setting, fresh reference | best setting |
|---|---|---|---|---|
| 1 | 33 | 1.10 | 5.18 | number seed in 24 bits |
| 2 | 53 | 0.57 | 4.94 | four switches (1110), 64-bit state |
| 3 | 71 | 0.57 | 4.94 | the same; no new neighbour left, so it stopped |

The search did its job at the bottom of the list at once: the 8-bit seeds (χ² of 740 to 1,080) and the word that fires
the dial-0 piece (6,300) were thrown out in pass 1. At the top, the "closer" fits are luck. The best setting scores 0.57
against the reference it was chosen on and 4.94 against a fresh one, inside the band of two random-looking streams;
everything except the 8-bit seeds, one 12-bit seed and the dial-0 word sits in that band. Once a writer passes, there
is no closer to get: the next pass only fits the reference's own noise. That is itself the result: among settings that
pass, the causal-set statistics have nothing left to choose with.

**What this does and doesn't show.**

- It is a weaker match than Step 5's. Step 5's writer gives exactly Rideout and Sorkin's probabilities. A short seed
  gives growth that no test *here* can tell apart from them. A stronger test, or a longer read, can catch any short
  seed: a w-bit writer has only 2^w histories, and after 2^w steps it repeats. Cryptographic generators push the
  catching beyond any feasible computer (Blum, Blum and Shub, under a factoring assumption), but the gap never closes
  in principle. In Kolmogorov's terms: a universe grown from a short seed is compressible, a truly random one is not.
- Bell's theorem is still not in the way for this classical growth (Fine 1982). For a quantum growth, a short global
  seed is a hidden variable shared by everything, so either it is read nonlocally (as in Bohm's theory), or it already
  correlates with what experimenters will choose to measure, which is superdeterminism, built in from the start
  ('t Hooft's cellular automaton interpretation, 2016, is the known version). Passing statistical tests does not choose
  between them.
- Brennan's "a function at its heart" fits the switches result: the configuration is the rule, and what makes it
  random-looking is a property of the rule (every piece multiplies) plus room in the state.

## What this means

The partial power set is a real and old idea: the down-sets of an order, which carry the whole order (Birkhoff) and so
the geometry up to scale (Hawking–Malament). Through it, three of our earlier results turn out to be one thing seen from
different sides: 1.4.6's count, 4.4.21's label invariance and 4.4.20's missing arrow are all "the operation is the rule for
what is side by side". Order needs the full family of lines y = mx + b.

On Rideout and Sorkin: Brennan's "one step above" is right in a precise sense. Their dice can be exactly the coarse view of
a deterministic writer made of operation steps, so his deterministic cause is allowed. What it costs is the honest part: the
seed must hold as much information as everything it grows, the writer must be chaotic, and inside their framework
determinism can't live in the order itself. A deterministic cause becomes a *theory* only if it is short: a small rule,
a simple seed, and a rule for where each element is born. That is the open target, and this page doesn't reach it.

Step 7 settles the first two parts cheaply. A single operation step on whole numbers, read for its top bit, grows causal sets
that no test here tells from a strong reference, from a seed of about log₂(bits read) bits: 64 bits covers more growth
than any computer will run. So "random on the surface, deterministic underneath, from a short seed" is consistent with
everything Rideout and Sorkin's growth shows us. The price moved: the exact match needs a seed as big as the growth; the
test-passing match needs only room not to repeat, and gives up exactness, since a long enough read always catches a
short seed. What stays open is the third part, the birth rule.

## What's open

1. **A short deterministic birth rule.** Find a rule built from the operation that decides which down-set each newcomer sits
   on, from the log written so far, and test whether its statistics match some Rideout–Sorkin couplings. W2 says the
   source must be chaotic; G2 says the rule must use more than the bare order (the values in the log, say).
2. **Covariance from a deterministic rule.** W1's writer reads links in birth order; covariance holds for the measure
   over seeds, not seed by seed. Is there a writer whose output for each seed is independent of the labelling?
3. **Counting through an N.** The series/parallel formula stops at the N shape. Is there a rule shaped like the operation (one more
   kind of composition) that covers 2-dimensional orders, the ones 1+1 spacetime makes?
4. **A quantum growth.** Bell's theorem matters only there. Untried. Step 7's short seed would have to be read
   nonlocally, or be superdeterministic; which, if either, the operation favours is open.
5. **A test that sees the seed.** Which causal-set observable, if any, catches a 16- to 32-bit seed with a modest number
   of sets? Step 7's seven statistics can't; a repeat detector on the growth itself might.

## Assumptions

- **Theorems (Lean, topic file; CI compiles it).** `par_count`, `two_points_law` and `antichain_count` take the list
  descriptions of down-sets side by side and one below the other as definitions (standard combinatorics; the brute force
  in checks.py S1 confirms them). `ser_is_comp`, `ser_assoc`, `comp_assoc` and `ser_order` are about those lists.
  `cyl_slope` and `cyl_split` hold in any commutative ring; that an evenly spread seed then gives independent bits needs
  measure theory, which core Lean lacks, so that last step is checked (W1), not proved.
- **Checked numerically only:** Birkhoff on samples (B1, a theorem in the literature), the N-shape share (S3, 40 samples
  per size, so ±0.07 or so), Rideout–Sorkin's formula on all four-element sets (G1), the determinism bound on random
  couplings up to four elements (G2; the argument in Step 4 covers every n), the sources test (W2, 2,500 sets each, so
  the distances carry sampling noise of about 0.04), and both tools (T1, T2).
- **Modelling:** causal sets are finite; spacetime is modelled by points scattered evenly in a 1+1 diamond; the
  deterministic sources are fixed seeds (√2 − 1, cat map from (271828, 314159) on a 1,000,003 grid, rotation by the golden
  ratio, doubling from 1/7).
- The Rideout–Sorkin family used is their generic solution (eq. 12), which assumes t₀ = 1 and, as they note, may miss
  solutions reached only as limits.
- **Step 7.** `law_step_line` and `lcg_is_law` are proved in any commutative ring. Everything else in Step 7 is checked,
  not proved: "no test tells them apart" means only these tests, at these sizes (2^14 to 2^22 bits; 300 sets of 30
  elements; five seeds per size, three for the causal sets), at a rejection level of 1 in 1,000 for the bits and 1 in 100
  for the causal sets, each corrected for its number of tests. The reference is SHA-256 in counter mode, which is itself
  deterministic. The chi-square and Kolmogorov–Smirnov p-values use standard approximations (Wilson–Hilferty; the
  asymptotic Kolmogorov series), conservative for whole-number data. The writer reads only the top bit of each entry;
  the lower bits of a power-of-two LCG are known to be poor and are never used.

## Known vs new

| Claim | Status |
|---|---|
| Down-sets form a distributive lattice; past cones are its join-irreducibles; paths up are linear extensions | **Known**: Birkhoff 1937; Stanley, *Enumerative Combinatorics* 1, ch. 3 |
| Consistent cuts of a distributed computation form the same lattice | **Known**: Lamport 1978; Mattern 1989 |
| Order fixes geometry up to scale; counting fixes the scale | **Known**: Hawking, King and McCarthy 1976; Malament 1977; Bombelli, Lee, Meyer and Sorkin 1987 |
| Down-sets side by side multiply; one below the other, proper down-sets of A or all of A with B's | **Known** combinatorics (order ideals of disjoint unions and ordinal sums) |
| Counting side by side is the operation; stacking is composing lines y = mx + b, and that split accounts for 4.4.20 H1 and 4.4.21 W10 | **Reframing** (the counts are known; the reading through the operation is ours) |
| Series-parallel orders are exactly the N-free ones | **Known**: Valdes, Tarjan and Lawler 1982 |
| Sprinkled 1+1 causal sets almost always contain an N (the numbers) | **New** numbers, expected; unsure whether in print |
| Rideout–Sorkin's eq. 12, percolation as t_n = t^n | **Known**: Rideout and Sorkin 2000 (re-checked here) |
| In their generic family the only deterministic growth is the dust universe | **New**, small, read off their eq. 12; unsure whether stated in print |
| Every random rule is a deterministic function of a uniform seed; chaotic maps code coin flips | **Known**: inverse transform; Bernoulli shifts (Ornstein 1970); cat map Markov partitions (Adler and Weiss 1967) |
| That writer, built from lines y = mx + b, writes their percolation exactly; regular operation steps fail | **Reframing** (the construction is known; the test against their growth and the operation's elements is ours) |
| Normality of √2 | **Known open problem** |
| The operation's step on whole numbers mod 2^w is a linear congruential generator, and every LCG with an odd increment is an operation step | **Known** generator (Lehmer 1949; Knuth vol. 2; Hull and Dobell 1962); the reading as an operation step on a dial is ours (**reframing**) |
| A seed of about log₂(bits read) bits passes standard batteries; repeats give a short seed away | **Known** (Knuth vol. 2; L'Ecuyer and Simard 2007, TestU01; NIST SP 800-22) |
| Grown causal sets catch only an 8-bit seed; switch words pass whatever their number unless one fires the dial-0 piece; an iterative fit can't beat noise once a writer passes | **New** numbers, small and expected; not found in print |
| Short global seeds and Bell: nonlocal or superdeterministic | **Known** (Bell 1964; Fine 1982; 't Hooft 2016) |
| Down-set truncations of multivariate jets; stencil cones and wavefronts | **Known**: monomial ideals, sparse grids (Gerstner and Griebel 2003; Cohen and DeVore 2015); Courant, Friedrichs and Lewy 1928 |

## Sources

- D. P. Rideout and R. D. Sorkin, "A classical sequential growth dynamics for causal sets", Phys. Rev. D 61, 024002
  (2000), arXiv:gr-qc/9904062 (v3, read in full).
- G. Birkhoff, "Rings of sets", Duke Math. J. 3 (1937) 443–454. B. A. Davey and H. A. Priestley, *Introduction to Lattices
  and Order*, 2nd ed. (2002).
- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, ch. 3 (order ideals, J(P), ordinal sums).
- S. W. Hawking, A. R. King and P. J. McCarthy, J. Math. Phys. 17 (1976) 174. D. B. Malament, J. Math. Phys. 18 (1977)
  1399. L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, Phys. Rev. Lett. 59 (1987) 521.
- L. Lamport, "Time, clocks, and the ordering of events in a distributed system", Comm. ACM 21 (1978). F. Mattern,
  "Virtual time and global states of distributed systems" (1989).
- J. Valdes, R. E. Tarjan and E. L. Lawler, "The recognition of series parallel digraphs", SIAM J. Comput. 11 (1982).
- A. Fine, "Hidden variables, joint probability, and the Bell inequalities", Phys. Rev. Lett. 48 (1982) 291.
- D. Ornstein, "Bernoulli shifts with the same entropy are isomorphic", Adv. Math. 4 (1970). R. L. Adler and B. Weiss,
  PNAS 57 (1967) 1573.
- T. Gerstner and M. Griebel, "Dimension-adaptive tensor-product quadrature", Computing 71 (2003). A. Cohen and R. DeVore,
  "Approximation of high-dimensional parametric PDEs", Acta Numerica 24 (2015).
- R. Courant, K. Friedrichs and H. Lewy, Math. Ann. 100 (1928).
- D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*, 3rd ed. (1997), ch. 3. T. E. Hull
  and A. R. Dobell, "Random number generators", SIAM Review 4 (1962). D. H. Lehmer (1949), the linear congruential
  method.
- L. Blum, M. Blum and M. Shub, "A simple unpredictable pseudo-random number generator", SIAM J. Comput. 15 (1986).
- P. L'Ecuyer and R. Simard, "TestU01", ACM Trans. Math. Softw. 33 (2007). A. Rukhin et al., NIST SP 800-22 (2010).
  D. A. Meyer, "The dimension of causal sets" (1988, Myrheim–Meyer dimension).
- G. 't Hooft, *The Cellular Automaton Interpretation of Quantum Mechanics* (2016).
- S. Surya, "The causal set approach to quantum gravity", Living Rev. Relativ. 22 (2019), arXiv:1903.11544 (background).

## Files

- [`causets.py`](causets.py): the small tools (down-sets, closures, birth orders, wavefronts, weighted counts,
  series/parallel summaries, the N test, Rideout–Sorkin's eq. 12).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): B1, S1 to S3, G1,
  G2, W1 to W3, T1, T2.
- [`figures.py`](figures.py) → [`figures/`](figures/): ps1 the partial power set, ps2 series/parallel and the bound, ps3
  the writer under the dice.
- [`seedlib.py`](seedlib.py): the short-seed writers (operation LCG, squaring by the operation, switch words), growth, and the tests.
- [`checks_seed.py`](checks_seed.py) → [`checks_seed_output.txt`](checks_seed_output.txt), [`results_seed.json`](results_seed.json):
  Q1 to Q8.
- [`seed_sweep.py`](seed_sweep.py) → [`seed_sweep.json`](seed_sweep.json), figure ps4; [`iterative_fit.py`](iterative_fit.py)
  → [`iterative_fit.json`](iterative_fit.json), figure ps5 (run by hand).
- [`lean/Lean_4_4_24__DownSetGrowth.lean`](lean/Lean_4_4_24__DownSetGrowth.lean): the series/parallel counts, the
  writer's intervals, and the LCG as an operation step.
- [`SHA256SUMS`](SHA256SUMS).
