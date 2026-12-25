**Tree [3.3.3.4.7-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Undone far away, even here

**What this is.** Why each end of an evenly tied pair comes out fifty-fifty. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) puts that in by hand, as an even coin. Here it comes out of a write order nobody can read.

**Dec 25, 2026. Proved, in Lean, for any number of answers.** Trade the names of two answers here, and a turn far away puts everything back as it was. But a far turn can't show here, or the write order would show. So the trade changed nothing, and the two answers came up equally often from the start.

![Three tables of nine numbers. An exchange of the rows A and B gives the second; a turn far away gives the first one back, nine times over](figures/eh1_undone.png)

Lean, 321 lines, with no real numbers and no choice: [`Lean_3_3_3_4_7__EvenHere.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_7__EvenHere.lean). Checked besides, by a script that runs quantum theory's own logs: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

`even_here`. **Given**

- a finite list of runs and two events: a reading here with N possible answers, and one far away that isn't behind it. Whichever is written second may look at the first one's setting and answer. A clock picks, for each two settings, one of the allowed write orders;
- **turns:** whole-number tables whose rows are at right angles and equally long, and whose columns are too. The settings are turns, and so is the table t that ties the pair ("evenly tied"). Settings g here and f there make it g·t·fᵀ;
- a menu of settings holding at least: the exchanges of whatever it holds here; no turn at all, and the turns that undo those exchanges, far away;

and three things about the log:

1. **the order never shows:** at any two settings, all allowed write orders give every yes-or-no question about the two answers the same count;
2. **only the table counts:** settings that make the same table, up to its scale, give the same counts;
3. **names don't matter:** exchanging two rows of the setting here exchanges the two answers' counts.

**Then** N times the count of any answer here is the number of runs, whatever is chosen at both ends.

The reading far away gets the same by looking at the table from its side.

## How it was done

**1. Build the far turn.** Let u = g·t, and let v be u with rows i and j exchanged. The far turn f = uᵀ·v gives v·fᵀ = v·vᵀ·u = q·u: the first table again, q times over, where q is the squared length of a row (`undone_far_away`). It is a true turn because u is. *Shape:* the picture above.

**2. A far turn doesn't show here.** Take the order that writes this end first. The answer here then can't know the far setting. By given 1 the counts here are the same in every allowed order, so in none of them do they follow the far setting.

**3. Put them together.** Exchange here, undo there. By 3 the two counts have traded places. By 2 they are back where they were. By step 2 the far turn did nothing. So the two counts are equal, for any two answers at once, and together they fill the runs (`counts_fill`). *Shape:* a die that looks the same after any two faces trade places.

No step goes through the answers or the sizes one by one.

## Is it empty, and is each given needed?

- **Not empty.** For five ties, with two, three and four answers, one fixed list of runs with quantum theory's counts meets all three givens and comes out even (H1 to H3). Single answers written second do follow the far setting (H4), so there is something to hide.
- **All three are needed.** Drop any one, and counts of three against one pass the other two (H5).
- **The even tie is needed.** For arrows of length 1 and 2, no far turn undoes the exchange (H6), and quantum theory's counts there are one against four.

## What each theory gives, and what is put in

| | |
|---|---|
| **From relativity** | the far reading isn't behind the one here, so either may be written first. Without that, the answer here may simply follow the far setting |
| **From quantum theory** | signed arrows that turn. That is what lets a trade of names here be undone there, at every setting at once |
| **Put in by hand** | the tie t and that it is even; "only the table counts"; "names don't matter"; a start nobody reads |
| **What comes out** | the fifty-fifty, or one in N, at each end |

**What it replaces.** The first reading's answer is read off the start alone. So for one such pair the starts must split evenly, *because* the order is hidden. That is the even coin of 3.3.3.4.3, for one pair and given a tie with a table. That page's log isn't rewritten here.

**The heavy given is 2.** It names no odds, but it says that nothing beyond the table matters to a count. A log could keep more. *What it would take to earn it:* a log that keeps the table and nothing else, so that settings with one table are one and the same entry.

**A lead worth following? Yes.** The same two moves, exchange here and undo there, should give more than evenness. If a long arrow can be split far away into equal short ones, then counting the equal pieces gives the squares. [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md) does that, and there given 3 turns out not to be needed.

## Set down before the proof

**Given** a log of finitely many runs and two events, neither before the other: a reading here with N possible answers, and one far away. Whichever is written second may look at the first one's setting and answer. A setting is a *turn*: a whole-number matrix whose rows, and whose columns, are at right angles and equally long. The pair is tied by a table t that is itself a turn ("evenly tied"),
and the settings g here and f there make it g·t·fᵀ. A clock may pick, for each two settings, which legal order is used. Three things are asked of the log:
1. *the order never shows:* at any two settings, both write orders give every yes-or-no question about the two answers the same count;
2. *only the table counts:* settings that make the same table, up to its scale, give the same counts;
3. *names don't matter:* swapping two rows of the setting here swaps the two answers' counts.

**Then** every answer here has the same count: N times it is the number of runs, whatever is chosen at both ends.

*Pass:* one Lean theorem for any N; the far turn that undoes a swap here is built, not assumed; no choice, no real numbers. *Miss:* evenness hidden in a given; a proof that goes through the answers or the sizes one by one; a given the proof doesn't use.

**What each side supplies.** Relativity: the two readings have no order, so the answer here can't show what was chosen there. Quantum theory: signed arrows that turn, so that any swap here can be undone there.

**Said beforehand.** The idea is known: swapping here and undoing it there (Zurek 2003), with no signalling (Barnum 2003). Givens 2 and 3 name no odds, but 2 is heavy: it says the log keeps nothing but the table that matters to a count. This gives the even coin of a tied pair, not yet the squares.

## How the bars came out

A pass, and slightly stronger than set down: it is enough that the far event isn't behind the one here. A menu was added to the givens, because one finite list of runs can't serve every turn there is.

## Assumptions

- One pair, one reading at each end, and as many answers as you like, but finitely many.
- The clock and the settings don't look at the runs.
- Tables hold whole numbers, so shares are compared up to a table's scale.

## Known vs new

| Piece | Status |
|---|---|
| Swap here, undo there, so the odds are equal | known: Zurek 2003 and 2005 |
| The same from no signalling | known: Barnum 2003 |
| Doubts about how much the givens carry | known: Schlosshauer and Fine 2005 |
| The far turn that undoes an exchange is uᵀ·v | known, a line of matrix algebra |
| One statement for a finite log whose clock may pick either order, any number of answers, whole numbers only, in core Lean without choice | ours as a statement and a Lean proof |

## Sources

- W. H. Zurek, "Environment-assisted invariance, entanglement, and probabilities in quantum physics", Phys. Rev. Lett. 90 (2003) 120404; "Probabilities from entanglement, Born's rule from envariance", Phys. Rev. A 71 (2005) 052105.
- H. Barnum, "No-signalling-based version of Zurek's derivation of quantum probabilities", arXiv:quant-ph/0312150 (2003).
- M. Schlosshauer and A. Fine, "On Zurek's derivation of the Born rule", Found. Phys. 35 (2005) 197–213.

Cited from general knowledge, not reread for this page.

## Files

[`tables.py`](tables.py) (turns and the two-way log), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) eh1.
