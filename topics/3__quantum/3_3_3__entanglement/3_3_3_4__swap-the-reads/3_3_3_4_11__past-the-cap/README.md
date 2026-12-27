**Tree [3.3.3.4.11-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Past the cap, the order shows

**What this is.** Why ties stop at 2√2, about 2.83, on the four-question test. A log with a hidden write order could score up to 4 ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md)). Quantum pairs never do. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for arrows of any size.** Let one end be read the quantum way, and let the far end be anything at all. Score past 2√2, and the near end can tell, by asking twice in a row, which question was asked far away or whether one was asked yet. So an order that never shows stops the score at 2√2.

![A quarter circle of radius 2 inside a square of side 2. The axes are the two halves of the score. Quantum theory's pair sits on the circle's edge. Every random case outside the circle shows the order](figures/pc1_circle.png)

The score has two halves, one for each far question. Quantum theory alone lets each half reach 2, the corner of the square. The hidden order ties the halves together: they are the legs of a right triangle that must fit in the circle.

Lean, 212 lines, with no real numbers and no choice: [`Lean_3_3_3_4_11__PastTheCap.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_11__PastTheCap.lean). Checked besides, by a script: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about two seconds).

## The statement in full

`past_the_cap_the_order_shows`. **Given**
- **the near end:** a list of whole-number arrows of any size. A question is a mirror R, a symmetric whole-number table with R² = h², h > 0. Answer s = ±1 turns an arrow v into hv + sRv, and odds are squared lengths. There are two questions, R and R′;
- **the far end:** anything. Its question b is free, its answer is ±1. Written first, it leaves the near end some list of arrows, which may depend on b and on the answer;
- **the order never shows** at the near end: asked R and then R′, it finds the same shares of the four pairs of answers, whether the far end was written first, with either b, or isn't written yet.

**Then,** with s₀ and s₁ the two halves of the score, one for each b: s₀² + s₁² ≤ 4, and (s₀ + s₁)² ≤ 8.

## How it was done

**1. Half a score is a dot of two arrows.** For one far question, s₀ is the dot of the far answers' arrow with the sum of the two mirror images. A dot is at most the box: s₀² ≤ 2 + 2c₀, and s₁² ≤ 2 − 2c₁ (`half_of_the_score`). Here c is how much more often than not the near end's two answers in a row are alike. It comes from the four counts (`alike_is`).

**2. The order joins the halves.** The near end sees one table, whatever happens far away. So c₀ = c₁, and the two bounds add up to 4. *Shape:* what one half gains, the other pays.

**3. From halves to the score.** (s₀ + s₁)² ≤ 2(s₀² + s₁²) ≤ 8. *Shape:* the slanted line in the picture touches the circle at one point, where the halves are equal.

It is one identity for all arrows, lists and mirrors.

## What each theory gives, and what is put in

| | |
|---|---|
| **From quantum theory** | the near arrows and mirrors: each half alone |
| **From relativity** | the far event isn't before or after the near ones, so it can't show there: that joins the halves. Without it the score reaches 4 (P5) |
| **Put in by hand** | mirrors, arrows, and odds as squares at the near end, which 3.3.3.4.8 draws from a hidden order |

**How much the order really does.** For plain pairs with two-valued paths and balanced mirrors, as in the logs so far, the near table can't follow the far question at all (P6). There the cap is quantum theory's alone. The order has work to do when the far question could change *which kind* of arrow arrives. In the case that scores 4, no single near question notices anything; two in a row do (P5).

## What came of it

A ladder for the whole road:

| Score | The write order |
|---|---|
| up to 2 | needs to change no value ([3.3.3.4](../README.md)) |
| from 2 to 2√2 | must change values, and can stay hidden ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md)) |
| past 2√2, with one quantum end | shows |

**What it could become.** A test for any later source of the odds: whatever makes them, if one end is quantum and the order stays hidden, the halves must fit in the circle. It bounds the earlier pages; it doesn't stand under them. *What it would take* to do without the near mirrors: a reason why a question at one place is a mirror at all.

## Set down before the proof

A pair tied by quantum theory scores at most 2√2, about 2.83, on the four-question test. A log with a hidden write order can score up to 4. This page asks what stops the score at 2√2.

**Given**
- a near end that reads the quantum way. What arrives there is a list of whole-number arrows of any size. A question is a mirror R: a symmetric whole-number table with R² = h². An answer s = ±1 turns an arrow v into hv + sRv, and odds are squared lengths;
- a far end that may be *anything*. Its question b is free, and its answer is ±1. If it is written first, it leaves the near end a list of arrows that may depend on b and on the answer;
- the two near questions may also be asked in a row. Then the near end has a table of four counts;
- *the order never shows* in that table: it has the same shares whether the far end was written first, with either question, or hasn't been written yet.

**Then** the score s = s₀ + s₁, split by the far question, obeys s₀² + s₁² ≤ 4, and so s² ≤ 8.

*Pass:* one Lean theorem for arrows of any size and lists of any length, by one identity; no choice, no real numbers; the hidden order used as two write orders, not as an equation between averages. *Miss:* both ends assumed quantum; the cap hidden in a given; the hidden order not needed for the statement as given.

**What each side supplies.** Quantum theory: the near arrows and mirrors, which bound each half by what the near end sees when it asks twice. Relativity: that what it sees can't depend on the far question, which joins the two halves.

**Said beforehand.** Known: the cap (Tsirelson 1980); from one quantum end and no signalling (Barnum and others 2010); the sharper form by halves (Carmi and Cohen 2018). For a plain pair of two-valued paths with balanced mirrors, the near table can't depend on the far question anyway, and there the cap is quantum theory's alone. The hidden order has work to do only if the far question could change which kind of arrow arrives.

## How the bars came out

A pass on every bar. The caution set down beforehand stands: for plain pairs the cap is quantum theory's alone.

## Assumptions

- Whole-number arrows and mirrors, finite lists.
- The near questions are chosen freely, and what the far end leaves doesn't depend on which near question comes next.
- "The order never shows" is asked of the near end's own table only, for R asked before R′.

## Known vs new

| Piece | Status |
|---|---|
| The cap 2√2 | known: Tsirelson 1980; with both ends quantum it is K137 here |
| No signalling alone allows 4 | known: Popescu and Rohrlich 1994 |
| One quantum end and no signalling give the cap | known: Barnum, Beigi, Boixo, Elliott and Wehner 2010 |
| The sharper form by halves | known: Carmi and Cohen 2018, from local uncertainty that can't depend on the far choice |
| The form with two write orders and four near counts, in whole numbers, in core Lean without choice | ours as a statement and a Lean proof |

## Sources

- B. S. Tsirelson, "Quantum generalizations of Bell's inequality", Lett. Math. Phys. 4 (1980) 93–100.
- S. Popescu and D. Rohrlich, "Quantum nonlocality as an axiom", Found. Phys. 24 (1994) 379–385.
- H. Barnum, S. Beigi, S. Boixo, M. B. Elliott and S. Wehner, "Local quantum measurement and no-signaling imply quantum correlations", Phys. Rev. Lett. 104 (2010) 140401, arXiv:0910.3952.
- A. Carmi and E. Cohen, "Relativistic independence bounds nonlocality", Sci. Adv. 5 (2019) eaav8370, arXiv:1806.03607.

Cited from general knowledge, not reread for this page.

## Files

[`mirrors.py`](mirrors.py) (near readings and far ends), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) pc1.
