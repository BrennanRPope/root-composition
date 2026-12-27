# How far can a crowd of paths get from the clocks?

**Tree [3.3.3.4.33-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3.3.4 Swap the reads

<<<<<<< HEAD
**What this is.** On [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) many paths run through two cells, and their average hand follows the clock net's rule for a while, in trials. (A *path* is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through.) This page proves it, **with a limit on the miss, for one gap between two cells**. One argument covers every number of paths, every turn for each two of them, every strength and every number of ticks. Add paths fast enough while each cell turns faster, and the miss goes to nought. Two things have to be said at once. The limit is **very loose for a clock that swings**: for one full swing it asks for about a million million paths, where a few dozen are enough in the runs. And for a clock that starts upright it is close, so no limit that covers every start can grow much slower. That a clock is made of paths is still assumed, and so are their count and the turn for each two of them. That a crowd follows its average rule, with a bound on the miss, is known mathematics, and so is the physics of two linked cells; what may be ours is the form it takes here (section 5). Nothing is added to the axioms. Parent: [3.3.3.4](../README.md).
=======
**What this is.** On [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) many paths run through two cells, and their average hand follows the clock net's rule for a while, in trials. (A *path* is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through. Its hand adds up with the others' on every page, and it has no one cell until the record is looked at. Pages up to 3.3.3.4.32 call it a strand.) This page proves it, **with a limit on the miss, for one gap between two cells**. One argument covers every number of paths, every turn for each two of them, every strength and every number of ticks. Add paths fast enough while each cell turns faster, and the miss goes to nought. Two things have to be said at once. The limit is **very loose for a clock that swings**: for one full swing it asks for about a million million paths, where a few dozen are enough in the runs. And for a clock that starts upright it is close, so no limit that covers every start can grow much slower (by hand). That a clock is made of paths is still assumed, and so are their count and the turn for each two of them. That a crowd follows its average rule, with a bound on the miss, is known mathematics, and so is the physics of two linked cells; what may be ours is the form it takes here (section 5). Nothing is added to the axioms. Parent: [3.3.3.4](../README.md).
>>>>>>> claude/strands-follow-clocks

![Four faces, at the start and after 2, 4 and 6 ticks: the clock's hand, the average hand of 2000 paths on top of it, and a ring round its tip that grows](figures/sf1_the_ring.png)

## 1. Two misses that feed each other

The paths take a tick in two parts. Each path passes a little of its hand to the other cell, at a right angle. Then each two paths in a cell add one small fixed turn. Beside them stands a clock that ticks by the clock net's rule. Its pull isn't fitted: it is twice what stays, times what comes over, times the turn for each two, times the number of paths.

How far apart can they get? The average hand alone can't say, since many crowds have the same average. So look at every page of the record at once, and follow two lengths:

- **the miss in the hand**: how far the pages are from having the clock's hand;
- **the miss in the pace**: how far the turn that a page's unevenness gives is from the clock's own pace.

> **One tick.** The pull reads the hand, so a miss in the hand becomes a small miss in the pace. The pace turns the hand, so a miss in the pace becomes a miss in the hand. What a tick adds besides is small, and it is worked out.
> (`crowd_near_clock_is_near_after_tick`)

That is all the dynamics there is. The rest is adding up. Two amounts that feed each other are awkward, but weighed in the right way and added they are one amount, and it feeds only itself. At each tick it grows by one share of itself, the *growth*, and by a little that stays the same.

> **Any number of ticks.** So the miss is what a small amount adds up to when it is put together with itself, once for each tick, on the dial of the growth.
> (`misses_stay_within_limit_for_any_number_of_ticks`)

It is the operation of this repo at work on an error: a + b + k·ab, with the growth as k. On dial 0 the misses would only add up. The pull is what moves the dial off nought. How far? The growth's square is the pull's strength times one plus the growth, the slope. For a strength of 0.04 the growth is about a fifth.

**The size of the ring.** Let N paths start evenly (each runs through both cells alike, all with the same hand), let a cell with half of them turn its hand by R in a tick, and let λ be the size of the pull's strength. Take the growth g with g² = λ(1 + g), and write s for λ/2R, b for the weight of what comes over (so b is about s/2). A clock's hand has length one. After T ticks the ring's radius is

> (1 + 2R/g)/√N · (1 + g)ᵀ + c · ((1 + g)ᵀ − 1)/g,
> where c = 2b² + s·u + 2R/N + 4Rb²·u·(1 + g)/g and u = 1/√N + s·T.

This is the line that Lean proves, written out for an even start and a clock with no rounding: Lean counts turns in whole marks, and the line is what its limit comes to as the marks get finer (F3 holds the two against each other). The pictures show the limit taken tick by tick, which is a little smaller. It has two parts:

- **The start:** about R over the root of N. A crowd's hand is only so sharp, and so is its pace.
- **The floor:** what the ticks add. With no end of paths it is still there, and it goes down as one over the square of R.

**Both grow by the factor 1 + g at each tick.** So it takes a fast cell for the floor and more than R² paths for the start. And the longer the run, the more of both: to stay under one fixed miss for T ticks, R² has to grow like T·(1 + g)ᵀ and the number of paths like T·(1 + g)³ᵀ (by hand, read off the line). At strength 0.04 each further tick asks for nearly twice the paths. At strength 0.04 after ten ticks:

| Paths | R = 0.5 | R = 2 | R = 10 |
|---|---|---|---|
| ten thousand | 0.96 | 1.5 | 6.8 |
| a million | 0.58 | 0.17 | 0.68 |
| a hundred million | 0.54 | 0.048 | 0.069 |
| ten thousand million | 0.54 | 0.035 | 0.0081 |

Down a column the ring stops at its floor. Along a row it gets smaller and then larger again. Anything over one says nothing at all.

## 2. The average hand follows the clock

An even crowd, all with one hand, starts as near to a clock at rest as its number allows: the square of its miss is one for each path (`even_crowd_starts_near_clock_at_rest`). From there:

> **The average hand follows the clock net's rule, within the limit.** It holds for one gap, for any number of paths that all start alike in both cells with one hand, any fixed turn for each two, any exchange at a right angle that keeps the total, and any number of ticks.
> (`average_hand_of_crowd_follows_clock_within_limit`)

The length of the hand counts here. A hand that has faded is a miss, however well it points. So the same line says how long a crowd keeps a direction:

> **A crowd near a clock keeps its direction.** Seen along the clock's hand, the average hand is as long as the number of paths, less the miss.
> (`average_hand_along_clock_at_least_number_of_paths_less_miss`)

A clock in Lean counts its pace in whole marks, as fine as you like, and any turn makes such a dial of marks (`marksOfTurn`). Its pace may be off by a rounding, the *slip*, and the limit carries that along.

No run got past the limit: 204 of them, with 20 to 400 paths, four strengths, slow and fast cells and four starts, 40 ticks each (F2).

## 3. Sharp for one start, loose for the other

![Two charts with the same limit: from an upright start 2000 paths stay just under it, from one radian over they soon fall far below it](figures/sf2_two_starts.png)

*Picture, left:* a clock that starts upright, like a pencil on its tip. Two such clocks that differ by a hair get further apart by the factor 1 + g at each tick. That is a clock against a clock, with no paths in it. So **a limit that is to hold for every start can't grow slower than this one** (by hand, and F5). The crowd stays close under it: after 12 ticks its pages are off by 0.98, the limit taken tick by tick is 1.44, and in one line it is 2.78.

*Right:* a clock that swings. There the pull hands back most of what a miss gains, and the argument doesn't use that. It takes every push as a push outward.

![How many paths keep the average hand within a quarter radian: the limit asks for ever more, up to a million million million, and the runs stay near a few dozen](figures/sf3_how_many_paths.png)

*Picture:* the price. For 800 paths and one radian a tick, the run on 3.3.3.4.30, the limit is past the length of the hand after five ticks. The run itself stays within a tenth for sixty (F4). So the limit proves that crowds follow clocks as finely and as long as you like, and it says very little about a crowd you could count.

## 4. What it does for each side

- **For quantum theory:** how long many paths keep a direction. It is a floor under the length of their average hand, for any number of ticks, with the fading counted as a miss.
- **For relativity:** the clock net's rule for one gap is no longer only given. It is what the average hand of many paths does, within a limit, with its pull worked out from the paths. Before this page that was a trial. What is new is the pull's shape and strength. That clocks pull at all is given already, by axiom 3b, and for a clock made of paths it gives some two paths a turn ([3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md)). So the way from the turn to a pull is a consistency check for 3b, not a second reason for it.

It is still listed as a link and not offered as a shared piece ([BOTH-SIDES](../../../../../docs/BOTH-SIDES.md)). The two are one limit read twice, the relativity half speaks of a single gap and not yet of a net of clocks, and that a clock is made of paths is assumed.

## 5. Beside what is known

**This kind of result is known.** The page walks on known ground, and it helps to see where.

- **Two linked cells of many particles sharing one hand** are two linked superconductors (Josephson 1962). Their standard model has many particles on two sites and a cost for each pair on one site (Milburn and others 1997), and its average rule is a pendulum (Smerzi and others 1997). A path here is what one of those particles adds, followed from tick to tick.
- **A proof that such a crowd follows its average rule** goes back to Hepp (1974), for starts that are a mix of counts, and to Spohn (1980), for a sharp count and pulls that stay bounded. Spohn's gives no bound on the miss. Rodnianski and Schlein (2009) do, for any stretch of time: for N particles that start alike, each one's state is off by at most C·e^(Kt)/√N at time t, and by one over N if the start is a mix of counts. For pulls that stay bounded, one over N holds for a sharp count too, with every constant written out (Erdős and Schlein 2009). Pickl (2011) gets there by counting the share of particles that have left the common state, and that share feeds itself, as our two misses do.
- **The word.** In Feynman's sum over paths (1948) a path is one route, and a particle's hand adds up over all of them. A path here can have a hand in both cells at once, so it is such a sum already, and not one of his routes.

So the shape of the limit is theirs: a small start that goes down with the number, times a factor for each stretch of time. Side by side:

| | The known bounds | This page |
|---|---|---|
| Time | flows | goes in whole ticks |
| Start | down to one over N, for the state of one particle | one over the root of N, for the average hand |
| Growth | goes with the size of the pull between two particles: Erdős and Schlein have e^(8Vt) for a pull of size V. Read across, V is 2R (by hand) | goes with the clock's own strength only, and stays put when R grows |
| Numbers | constants C and K in the one, written out in the other | written out, for every N, R, strength and number of ticks |
| Proof | on paper, in calculus | in Lean, in whole steps, no real numbers and no choice |

The third row matters here. The clock net's rule is only near when R is large, so a growth that goes with R would lose the clock: at R = 1 and strength 0.04 theirs, read across, is a factor of millions at each tick, and ours is 1.22. It stays put because the pace is followed as a miss of its own. That is a reading of the bounds as they are stated. It isn't shown that their proofs couldn't be made to do the same.

**A second family of known bounds does have such a growth.** N alike paths in two cells are one spin of size N/2 (the kicked top below), and many paths is its limit of a large spin, with one over N in the place of ħ. For a sharp start that is followed along the classical rule, the miss is bounded through that rule's own stability; near an unstable point the packet spreads through the classical rule's own instability, up to a time that goes as the logarithm of one over ħ (Combescure and Robert 1997). For spins, Fröhlich, Knowles and Lenzmann (2007) prove that the quantum motion goes over to the classical one, for a large spin and for the mean field (an Egorov-type theorem). For kicked tops, Yin and Lucas (2021) bound how fast an operator grows by a rate that stays finite as the spin grows. How a crowd in two kicked cells loses its common hand is studied, without a bound of this kind that we saw, by Khripkov, Cohen and Vardi (2013). These four are cited from their abstracts, and reading ħ as one over N is by hand. In our line, 2R is how steeply the turn goes with the unevenness, and 1 + g is the clock's own growth at its upright point.

**What theirs says about tightening ours.**

- *The start.* Our line bounds the average hand by the pages, and an even crowd's pages start one over the root of N off. The average hand does better in the runs: from one radian, after 20 ticks, its own miss halves each time the crowd doubles, and that of the pages goes down slower (F6). That is their one over N. So there is a root to win, by following the average by itself and the spread only as what bends it.
- *The growth.* The next step in that work follows the spread itself: about the average it moves by a linear rule of its own (Hepp; for the mean field, Lewin, Nam and Schlein 2015). About a clock that swings, that rule is a small swing. So the spread should grow evenly there, and not by a factor at each tick. With whole ticks and a large R that is a lead and not a proof.

What may be ours is then narrow: the whole ticks, the one line for every number at once, the Lean, and that the crowd's tick is the one that [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) works out in this project's words, with the count, the turn for each two and "a clock is made of paths" put in by hand. A short search found none of these for two cells in print. It was a short search.

## 6. Against what was set down

**Yes, and loose.** There is one proved line for every number of paths, rate, strength and number of ticks, and for any start whose misses are given. It does the three things that were asked for (F3 works them out from the line):

1. With R fixed, more paths bring it down to a floor, and the floor is the lower the larger R is.
2. With the number of paths fixed it gets worse when R gets large.
3. It goes to nought, for any number of ticks, when R grows and the paths grow faster than its square.

By the measure that was set down it is loose, and by far: for one swing it asks for more than a thousand million times what the runs need. The four ways to hide a miss: the looseness is in the first paragraph, the clock's strength is worked out from the exchange and the turn, the length of the hand is counted, and the start is any even one, with the general line for any other.

**What it could become**

- **A tighter start, the next step on this page.** The average hand's own miss halves each time the crowd doubles (F6), and the line here only gives it a root of two. To prove the better rate, follow the average by itself, and the spread of the pages only as what bends it (section 5).
- **A limit for clocks that swing.** The clock keeps an energy, nearly, and a small miss about a swinging clock is itself a small swing. A measure of the miss made from that would grow by a little at each swing and not by a fifth at each tick. What makes it more than a rewrite: a page far from the average feels the bend of the sine, so the spread of the pages has to be followed too. That was the second shape of argument set down below, and it hasn't been tried. The known way to follow the spread is in section 5.
- **A net and not a gap.** With more cells each page has a count for each of them, and the pairs of neighbours take the exchange one after another. The two misses would be followed for each gap.
- **Is a clock made of paths?** Still the open sentence under all of this ([3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md)).

## How it was found

The first of the three shapes went through, so the others were not tried. By hand it was a table of two misses, tick by tick, and that already gave numbers. The step to one line came from asking which mixture of the two grows by a share of itself. The answer was a composition power, which the repo already has.

The average hand can't be followed on its own, since what the next tick does goes by all the pages. That is why both misses are lengths over the whole record. And a proof that was done turned out to reach for choice, through a small fact about whole numbers in Lean's own library; the repo has its own proof of that fact, and with it the choice was gone.

The known proofs were read after ours was done, which is how the table in section 5 came about. The numbers for a swinging clock came out huge. The upright start says where that comes from: not from the adding up, but from asking one line to cover both starts.

## Set down before any trial or proof

(As it was set down, but for the word *path*, which was *strand* then.)

The setting is that of 3.3.3.4.30: N paths in two cells. At each tick every path takes the same exchange, at a right angle, and then each two paths in a cell add one fixed turn. R is how far a full cell turns its hand in a tick. The clock is one gap that ticks by the clock net's rule, its strength worked out from the exchange and from R. The miss is how far the average hand is from the clock's hand. The count and the turn for each two paths are put in by hand, and that a clock is made of paths is assumed.

**What the limit has to cover:** every number of paths, every rate R, every strength and every number of ticks, in one line, and any start whose spread is given. No case for small gaps, and none for slow or fast clocks.

**Yes**, if there is a proved limit of that kind and it does three things that the trials showed:

1. with R fixed it goes to a miss that more paths no longer mend, and that is the smaller the larger R is;
2. with the number of paths fixed it gets worse when R gets large;
3. it goes to nought, for any number of ticks, when paths are added fast enough while R grows.

**Partly**, if it holds only for some gaps, rates or numbers of ticks; or if one of its steps isn't proved. Then say which.

**No**, if the paths get away from the clock at some number of ticks however many there are and however R is chosen.

**How sharp?** That is judged apart, and said whatever comes out. Two runs are the yardstick, both at strength 0.04 from a start one radian apart: 800 paths at R = 1 for 60 ticks, where the miss in the trial was 0.06; and one full swing of the clock, 32 ticks. Say how many paths the limit asks for to be under a quarter of a radian in each. If that is more than a thousand times what the trials need, the limit is called loose in the first paragraph.

**Ways to miss that would be easy to hide:** a limit so loose that it says nothing in any run that was made, with that left unsaid; a clock with a strength that was fitted; the length of the average hand left out, so that a hand that has faded counts as one that follows; a start chosen to suit.

**Shapes of argument, the likeliest first:**

1. Follow two lengths at once: how far the crowd's record is from having the clock's hand, and from having the clock's rate. At each tick each can grow only by a share of the other.
2. A kept quantity of the clock (its energy) as the measure of the miss, which might do better over many swings.
3. Page by page, with the count's spread followed on its own.

**For each side**: what it says about how long a crowd of paths keeps a direction, and what it says about the clocks' rule.

## Known vs new

| Piece | Status |
|---|---|
| Two linked cells of many particles share one hand each, swing like a pendulum, and their average hand follows it for a while and fades | known: Josephson 1962; Milburn, Corney, Wright and Walls 1997; Smerzi, Fantoni, Giovanazzi and Shenoy 1997. In steps, a kicked top (Haake, Kuś and Scharf 1987) beside a kicked pendulum, the standard map (Chirikov 1979) |
| Many alike parts follow a mean rule, with a limit that grows by a factor in time and shrinks as parts are added | known: Hepp 1974; Spohn 1980; Rodnianski and Schlein ([0711.3087](https://arxiv.org/abs/0711.3087)); Erdős and Schlein ([0804.3774](https://arxiv.org/abs/0804.3774)); Pickl ([0907.4464](https://arxiv.org/abs/0907.4464)); a review by Napiórkowski ([2101.04594](https://arxiv.org/abs/2101.04594)). For particles in space and going on without steps. What Hepp and Spohn proved is cited here from the later papers |
| For a sharp start near the classical limit, the miss is bounded through the classical rule's own stability. Many alike paths are such a limit, of a large spin | known, for flowing time: Combescure and Robert 1997 (*Asymptotic Analysis* 14, 377–404). That a large spin goes over to the classical rule: Fröhlich, Knowles and Lenzmann ([0709.4561](https://arxiv.org/abs/0709.4561)). A rate that stays finite for kicked tops: Yin and Lucas ([2010.06592](https://arxiv.org/abs/2010.06592)). The kicked two-site model itself: Khripkov, Cohen and Vardi ([1209.4426](https://arxiv.org/abs/1209.4426)). All four from their abstracts |
| About the average the spread moves by a linear rule of its own | known: Hepp 1974; Lewin, Nam and Schlein 2015 (from the review) |
| Following a miss that feeds itself at each step | known, textbook: the discrete Grönwall inequality |
| Near an upright start small gaps grow by a factor at each tick | known, textbook |
| This limit: explicit, in steps, for any number of paths and any rate at once, with the miss as a composition power | maybe ours, as far as a short search shows; the method is the known one |
| A growth that goes with the clock's strength and not with R | known in kind, by the row on large spins. Written out in whole ticks for this crowd: not found in a short search |
| All the Lean, with no square roots, no angles, no real numbers and no choice | ours |

## Assumptions

- That a clock is made of paths is assumed, and it isn't on the axioms page. The count on the page, that every path takes the same exchange, and one fixed turn for each two paths in a cell are put in by hand, as on 3.3.3.4.30.
- Two cells, so one gap. The exchange has a right angle in it, and its two weights are not negative and their squares add up to one. The turn has length one and is a whole number of marks. It may go either way round.
- The average hand is proved for a crowd that starts evenly, all paths with one hand, beside a clock at rest. For another start the general line needs its two misses and its unevenness given.
- The clock may be off by the slip at each tick. The runs and the numbers on this page have slip nought.
- The growth can be any number that isn't negative and whose square is at least the strength times one plus itself. The numbers here use the least one.
- By hand and not in Lean: that no limit for every start can grow slower, and how the sizes go with R and N. F5 and F3 check them.
- Checked and not proved: how loose it is (F4), and that the runs by the count are the crowd of the Lean file (F1, for 7 paths).

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_33__TimePathsFollowClocks.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_33__TimePathsFollowClocks.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_33__TimePathsFollowClocks.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) sf1 to sf3.
