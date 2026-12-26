# Round 21: does the operation's own step pick the odds power? (Nov 29, 2026)

**Tree [3.2.6-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.2 Spin and i

**Not versioned, not proved in Lean, not pushed.** This follows round 20's
small lead (the operation's single complex step forces the Born square by itself).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/sp21_step_power.png`](figures/sp21_step_power.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Yes. The operation's step (1 − x)·keep + x·flip picks the kind of odds by the kind of step. A coin step (x real, from 0 to 1) keeps
plain odds, q = 1. A complex step keeps the square, q = 2, and only when the dial is k = −2. Bend the step part way between the
two and it keeps no total at all. So the dial and the Born power pin each other.**

![sp21](figures/sp21_step_power.png)

*sp21. A: the step's path in the complex plane. The coin step runs along the line from 0 to 1; the complex step runs round the
circle; the ellipses are steps bent part way. B: worst drift of total odds for the complex step over the dial k and the power q;
only the starred cell, k = −2 with q = 2, keeps total odds. C: bending the step from coin (s = 0) to complex (s = 1). Plain odds
are kept only at s = 0 and the square only at s = 1.*

1. **S1, coin step.** With x real in [0, 1] (the operation at k = −2 composing a coin with a flip of chance x), probability vectors keep
   their plain total and nothing else (drift 0.5 at q = 2).
2. **S2, complex step.** With x = (1 − e^{it})/2, amplitudes keep the square and nothing else.
3. **S3, the map.** Over 285 cells of dial k (−4 to 2) and power q (0.5 to 4), only k = −2 with q = 2 keeps total odds. The next
   best cell drifts by 0.07.
4. **S4, the pin.** With q = 2, the complex step keeps total odds only at k = −2. With k = −2, it keeps them only at q = 2.
5. **S5, the bend.** Along x = 1/2 − (cos t + i·s·sin t)/2, plain odds hold only at s = 0 and the square only at s = 1. Every step
   in between loses odds of both kinds.

## Ours vs known

| Item | Status | Who |
|---|---|---|
| Classical odds are kept by stochastic steps (1-norm), quantum odds by unitary steps (2-norm), and no other p-norm allows non-trivial mixing | known | Aaronson 2004; Gleason 1957 |
| (1 − x)I + xX is doubly stochastic for real x in [0, 1] and unitary on the circle x = (1 − e^{it})/2 | known as matrix facts | standard |
| The same law step gives both, picked by whether the step is real or complex, and the complex one needs k = −2 | ours | this round, from rounds 14 and 20 |
| Steps bent part way keep no total | ours as a check; follows from the known result | this round |

## Lead?

**A small one, and now it's a clean picture rather than a loose end.** The operation already holds classical coins (real steps) and,
from round 14, the qubit turn (complex steps). This round shows the same step also chooses which odds are real: plain odds for
coins, the square for turns, nothing for anything between. That puts the Born square inside the axioms as the price of the complex
step at k = −2. It doesn't tie the square to i in any deeper way. The square comes with any complex mixing step, while i's need
for a third flip still comes only from the anticommuting sign (rounds 16 and 17). I'd stop this lead here unless a new question
comes up, because the next step would be re-deriving Aaronson's theorem.
