# Can a hidden writer beat Bell's bound with its order unseen? And the edges of no-signalling

**Tree [4.4.26.1-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › 4.4.26 The writer's signatures · also at 3.3 (quantum odds) · follows [4.4.26](../README.md)

> **Names:** "log", "writer" and "trace" are as on [4.4.26](../README.md). "Settings" are the detector angles chosen
> in a Bell test; "writing the future" is this page's phrase for a hidden state that already carries the settings
> chosen later (the literature says measurement dependence, the route of superdeterminism). A "reader" is any part
> of the log that holds a block of cells and computes from them. "Weak value" is Aharonov, Albert and Vaidman's
> term. See [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

![The ways out of Bell's bound, and where each one ends for the operation's writer](figures/hb1_ways_out.png)

**Status: open.** Dec 1, 2026. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **7 of 7 pass** (H4 and H7 exact, by ranks over prime fields with a direct
run of the operation as a cross-check; H1, H2, H5 and H6 floating point; H3 a convex optimisation; about nine seconds).
Numbers in [`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) hb1 to hb5.
Hashes: [`SHA256SUMS`](SHA256SUMS). Claims C58 and C59 in [CLAIMS.md](../../../../../docs/CLAIMS.md). No new Lean:
the Lean behind this page is 4.4.26's (the operation's order is gauge, the matrix law's isn't, and a local writer stays
within Bell's bound).

## The result first

**A hidden writer of the operation's log can't reach quantum odds and stay unseen, and nothing earlier can read the
probability cloud before it settles.**

- **A finite-speed hidden signal shows itself (H1).** If the writer sends one bit from one detector to the other at
  any finite speed, push the detectors apart, or fire them closer together in time, and the correlation falls from
  2√2 to Bell's 2. Experiments see no fall (the influence would have to be faster than about 10⁴ c in the frames
  tested), and Bancal and colleagues proved in 2012 that any finite speed lets four parties signal, so the order
  would show.
- **An infinite-speed hidden signal is not the operation's writer.** It needs a preferred frame kept out of sight (Bohm's
  way); the operation's writes stop at the light cone (C28).
- **Writing the future costs 0.046 bits, and the operation doesn't pay it (H3, H4).** A local writer whose hidden state
  already knows the later settings reaches 2√2 with 0.046 bits of that knowledge. The operation's own log, started
  typically, gives a source's hidden state exactly 0 bits about two far detectors' settings, in all 1576 placements
  tried, even though their past light cones overlap. The hunch that the writer isn't secretly writing the
  future holds for the operation.
- **The quantum way needs no hidden writer (H2).** Readings at two sites commute, so their order is gauge; readings
  at one site don't, so order shows there. That is microcausality, and it gives 2√2 with nothing hidden.
- **No-signalling has no edge to leak through (H5).** It is a theorem: whatever one side does, sharp, weak or any
  quantum operation, the other side's cloud doesn't move (largest change 6×10⁻¹⁶ over 400 random cases).
- **The future does leave a lean in the past, but only in hindsight (H6).** Sort earlier weak readings by a later
  outcome and they lean toward that outcome, even outside the values the system can take (the weak value). Before
  the later choice, the earlier record is the same whatever comes.
- **The operation's log can be read ahead only by simulation, and only so far (H7).** A reader holding 2h+1 cells knows
  the cell in front of it exactly for h writes, then shares exactly 0 bits with it. That is the "fabric leaning":
  real, readable forward, with a sharp horizon, never a leak from later.

**Where this leaves the lead from 4.4.26:** closed for the scalar law's writer. To be quantum, the writer has to
stop commuting inside a site, which is the quantum way itself and not a hidden writer. What is open is whether the
law's matrix form can be that: commuting across the cone, not within it.

## How it came up

On 4.4.26, the only way a deterministic writer matched Bell's odds was one write outside the light cone, and the page
ended on the lead: a writer whose order is hidden is held to Bell's bound, so can it break that bound without its order
ever showing? This page chases that lead, with a hunch: the writer will not be secretly writing things in the future.

A second question tests the edges of the no-signalling rule: perhaps information could still be sent back a short time,
while things are still being worked out as a probability, so that there are some traces of what reality will be, a real
way that the fabric is leaning. Both are in [INTUITIONS.md](../../../../../docs/INTUITIONS.md).

## Step 1: the ways out of Bell's bound

Bell's theorem has three assumptions, so there are three ways out, plus the quantum way that drops hidden variables
altogether.

| way out | what it gives up | known as | test here |
|---|---|---|---|
| a hidden signal between the detectors | locality | Bohm (infinite speed); Toner–Bacon (one bit) | H1 |
| the hidden state knows the settings | measurement independence | superdeterminism ('t Hooft); retrocausality (Price, Wharton) | H3, H4 |
| no hidden values at all | realism | ordinary quantum mechanics | H2 |

## Step 2: a finite-speed writer shows its speed (H1)

![CHSH against detector distance for a writer whose bit travels at speed v](figures/hb2_reach.png)

Toner and Bacon (2003) showed one bit from Alice to Bob is enough to fake the singlet exactly. The bit has to get there.
Give it a speed v and a random timing window: when it arrives, |CHSH| = 2.830; when it can't, 2.004; in between, a
straight mix, within 0.006. The order is hidden for two parties (4.4.26 S7: Bob's odds don't depend on who went first),
but the speed isn't. Salart et al. (2008) and Yin et al. (2013) found no fall at all, which pushes v past about 10⁴ c in
the frames they tested. Bancal et al. (2012) closed the rest: for any finite v, some four-party setup signals. So a
finite-speed writer either shows its frame and speed or lets people signal. We didn't rerun the four-party proof; it is
cited.

## Step 3: writing the future (H3, H4)

![The bits a hidden state must know of the later settings, and what the operation's log gives](figures/hb3_future_cost.png)

**H3, the price.** Let a local writer's hidden state depend on the settings. Up to |CHSH| = 2 it costs nothing; past 2,
the least mutual information between hidden state and settings rises (a rate-distortion problem, solved exactly by
Blahut–Arimoto). Tsirelson's 2√2 needs **0.046 bits**; the algebraic maximum 4 needs 0.415. Small, but it has to be
there. Hall worked out this kind of minimum in 2010 and 2011; ours is the CHSH version on these four settings.

**H4, does the operation pay it?** On slopes, the log's write is m_i(t+1) = m_{i−1}(t) · m_i(t−1)⁻¹ · m_{i+1}(t), in the group
of nonzero numbers mod p. Taking exponents, every cell is a fixed combination of the two starting rows, so the exact
shared information between any two sets of cells follows from ranks. With a typical start (every off-wall start
equally likely), the source's whole local state (a block up to 5 cells wide, two rows deep) shares **exactly 0 bits**
with two detector cells chosen later and outside its cone, over 1576 placements and four primes. Their past cones
overlap, and still nothing passes: a group law spreads uniform noise so evenly that the shared past carries no shared
value. A direct run of the operation mod 7 agrees (0.0012 bits, against a sampling floor of 0.0011). Inside the source's own
reach the same block fixes the cell (log₂ 6 bits), which is ordinary causation.

So writing the future is not something the operation's log does. A superdeterministic writer would have to put those 0.046
bits into the start by hand, correlated with choices made later and far away. This doesn't refute superdeterminism; it
says the operation gives it no help.

## Step 4: the quantum way (H2)

Quantum mechanics has no hidden writer. Its readings at two sites act on different factors (A ⊗ 1 and 1 ⊗ B), so they
commute: the joint odds are the same whichever is read first (difference 0). Readings at one site don't commute:
P(a0 = +1) is 1.00 when a0 is read first and 0.50 when it is read after a1. The singlet reaches 2√2 exactly. This is
the answer to 4.4.26's lead in its own terms: the order that has to show is the order within a site, inside the cone,
and the order across the cone stays gauge. The operation's matrix form already does the first (4.4.26, Lean `TwoByTwoMatrix.circ_not_comm`);
whether it can be built to do both is the open item.

## Step 5: the edges of no-signalling

**H5, the rule itself.** Bob's whole cloud is his reduced state. Whatever Alice does (a sharp reading, a weak one, any
operation with any number of outcomes), averaged over her results, Bob's state is unchanged, because her operations
sum to the identity. Over 400 random states and operations the largest change was 6×10⁻¹⁶; for the singlet, Bob's odds
stay 0.500 at every setting and strength. It is a theorem, so there is no edge where it thins.

![The future's lean in the earlier record: identical before, visible after](figures/hb4_hindsight.png)

**H6, the lean.** This is the closest thing to the leaning-fabric picture. Read a qubit weakly now, then measure it later in a
basis chosen later. Sorted by the later outcome, the earlier readings lean toward it: their mean is the weak value,
which moves with the later choice and can lie far outside ±1 (Aharonov, Albert and Vaidman 1988). So the earlier record
really does hold "traces of what reality will be". But unsorted, the earlier record is identical for every later choice
(largest difference 2×10⁻¹⁶). The traces are only readable once the future has been written and you go back and sort.
That matches the picture's own refinement: things from the future can be seen, but only because they are being
written in that future time.

![How far ahead a local reader of the log sees](figures/hb5_reader_horizon.png)

**H7, the log's version.** The log is deterministic, so a reader can simulate it forward. A block 2h+1 cells wide knows
its centre cell exactly for h writes and then shares exactly 0 bits with it, for h from 0 to 3 and primes 7 and 11. The
fabric does lean, readably, inside the reader's own domain of dependence; past that, cells the reader never saw can
change the outcome, and it knows nothing. That is prediction, not a message from later.

## What this means

The operation's writer is a Bell-local writer: it hides its order because the scalar law commutes, and that same property
holds it to Bell's bound. Its only ways past are a signal that would show its speed or frame, or a start rigged to
know later choices, and the log on its own rigs nothing. Quantum odds come from the other direction: no hidden writer,
and non-commuting readings at a site. For the edges of no-signalling, the answer is a clean negative with one real
positive: the future leaves a lean in the past, but it can be read only in hindsight, and the log's own lookahead is
simulation with a sharp horizon.

## Journey: what we tried and missed

- **H3 first failed on its own check.** Below |CHSH| = 2 the cost should be exactly 0, and the first run read 1.2×10⁻³
  bits there. The cause was a coarse sweep of the trade-off parameter: interpolating between two points straddled the
  kink at 2. A finer sweep brought it to 3×10⁻⁴; the true value is 0.
- **We expected H4 to leak a little.** Mod 7 the exponents live in Z₆, which has zero divisors, and we expected partial
  sharing between overlapping cones. None showed: for squarefree p − 1 the count splits into prime fields, and in each
  the source's block and the far cells are independent.
- **H6's first sweep of later choices was too coarse** to catch the lean far outside ±1, which sits near the later
  choice that almost never happens. The picture uses a fine sweep; the check uses seven choices and still sees 1.6×.
- **Not run:** Bancal's four-party argument (cited), Bohmian mechanics (not the operation's writer), retrocausal models built
  in full (Price, Wharton, the two-state vector formalism). H6 is the two-state vector formalism's central effect, in its
  simplest form.

## What's open

1. Can the operation's matrix form be the quantum way: elements at different sites commuting, elements at one site not, with
   the singlet's odds? That would turn this page's negative into the lead's positive.
2. H4 is for a typical (uniform) start. Which non-uniform starts give the 0.046 bits, and is any of them natural (a
   low-entropy start, say), or must they all know the later settings?
3. H7's horizon is for one cell. Does a reader's lookahead for a region shrink the same way, and what does it say about
   how much of the log any part can simulate?

## Assumptions

- **H1:** the hidden signal is Toner–Bacon's one bit, sent at speed v in the writer's frame, with a uniform timing
  window; without the bit, Bob answers locally from the shared vectors. Monte Carlo, 200,000 runs per point. Bancal's
  result is cited, not rerun.
- **H2:** textbook two-qubit quantum mechanics; floating point.
- **H3:** local deterministic strategies on CHSH's four settings, settings uniform; the minimum is over all
  setting-dependent mixtures (convex, solved by Blahut–Arimoto); floating point. Other measures of measurement
  dependence (Hall's distance) give other numbers.
- **H4 and H7:** the operation off the wall mod p, where the slopes form a cyclic group; a typical start (uniform over
  off-wall values); p − 1 squarefree (p = 3, 7, 11, 23), so exact ranks over prime fields give the shared information
  exactly. A ring large enough that no cone wraps. The direct run uses 120,000 samples.
- **H5 and H6:** standard quantum operations (Kraus operators summing to the identity); a Gaussian pointer for the weak
  reading (ε = 0.05, σ = 1); floating point on a fine grid.

## Known vs new

| claim | status |
|---|---|
| Bell's bound and its three assumptions | known (Bell 1964; CHSH 1969) |
| One bit fakes the singlet (H1's model) | known (Toner and Bacon 2003) |
| Finite-speed hidden influences signal | known (Bancal et al. 2012); experiments: Salart et al. 2008, Yin et al. 2013 |
| The price of measurement dependence | known in kind (Hall 2010, 2011); the CHSH number by Blahut–Arimoto is ours, standard method |
| The operation's log shares 0 bits between a source and far settings from a typical start | new as a statement about the operation; the independence of linear functionals of uniform variables is standard |
| No-signalling for any local operation | known (a theorem; e.g. Ghirardi, Rimini and Weber 1980) |
| Weak values lean toward the post-selection, visible only after sorting | known (Aharonov, Albert and Vaidman 1988; two-state vector formalism) |
| A local reader of the log sees exactly h writes ahead | new as a statement about the operation; domains of dependence are standard |
| Microcausality gives quantum odds with order hidden across sites | known (standard quantum field theory) |

## Sources

- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics 1 (1964) 195.
- J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, Phys. Rev. Lett. 23 (1969) 880.
- B. S. Tsirelson, Lett. Math. Phys. 4 (1980) 93.
- B. F. Toner and D. Bacon, "Communication cost of simulating Bell correlations", Phys. Rev. Lett. 91 (2003) 187904.
- D. Salart, A. Baas, C. Branciard, N. Gisin and H. Zbinden, "Testing the speed of 'spooky action at a distance'",
  Nature 454 (2008) 861.
- J. Yin et al., "Lower bound on the speed of nonlocal correlations without locality and measurement choice
  loopholes", Phys. Rev. Lett. 110 (2013) 260407.
- J.-D. Bancal, S. Pironio, A. Acín, Y.-C. Liang, V. Scarani and N. Gisin, "Quantum non-locality based on finite-speed
  causal influences leads to superluminal signalling", Nature Physics 8 (2012) 867.
- M. J. W. Hall, "Local deterministic model of singlet state correlations based on relaxing measurement independence",
  Phys. Rev. Lett. 105 (2010) 250404; "Relaxed Bell inequalities and Kochen–Specker theorems", Phys. Rev. A 84 (2011)
  022102.
- G. 't Hooft, The Cellular Automaton Interpretation of Quantum Mechanics, Springer (2016).
- H. Price, Time's Arrow and Archimedes' Point, Oxford (1996); K. Wharton and N. Argaman, "Bell's theorem and
  locally mediated reformulations of quantum mechanics", Rev. Mod. Phys. 92 (2020) 021002.
- Y. Aharonov, D. Z. Albert and L. Vaidman, "How the result of a measurement of a component of the spin of a
  spin-1/2 particle can turn out to be 100", Phys. Rev. Lett. 60 (1988) 1351.
- G. C. Ghirardi, A. Rimini and T. Weber, "A general argument against superluminal transmission through the quantum
  mechanical measurement process", Lett. Nuovo Cimento 27 (1980) 293.
- R. E. Blahut, IEEE Trans. Inf. Theory 18 (1972) 460; S. Arimoto, same issue, 14.

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): H1 to H7.
- [`figures.py`](figures.py), [`figures/`](figures/): hb1 the ways out, hb2 the reach curve, hb3 the price of writing
  the future, hb4 the lean in hindsight, hb5 the reader's horizon.
- [`SHA256SUMS`](SHA256SUMS).
