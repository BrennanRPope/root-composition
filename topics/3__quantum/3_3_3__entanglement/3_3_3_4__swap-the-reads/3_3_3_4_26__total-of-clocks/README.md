**Tree [3.3.3.4.26-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# The total of the clocks: what a pull never touches

**What this is.** Clocks that pull on each other the way core result 2.11 says ([AXIOMS](../../../../../docs/AXIOMS.md)) never move their own total. This page proves that for any number of clocks and any links, says what does move it, and shows that a crowd of paths adds up to a clock of its own. It then asks whether a clock of the world could be such a total. That last part is a question and not a result. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

![Three coloured clocks weave round a straight black line, their total shared out equally. Below, one clock has a rest, and the black line bends away from its old course](figures/tc1_three_clocks_and_their_total.png)

*Picture:* three clocks pull on each other and weave round their middle. The middle runs straight, whatever they do. Give one of them a rest, a push that doesn't come from the others, and the middle bends.

## 1. The total coasts

Any number of clocks, any links, whole numbers. A pull is a link's strength times the gap.

| | Theorem | What it needs |
|---|---|---|
| **The pulls total nought.** Every rope pulls both its ends, so the whole net stays where it is | `total_pull_zero_if_and_only_if_balanced`: whatever the clocks show, exactly when each clock pulls as hard as it is pulled | the pull reads only gaps |
| **So the total goes on as it went.** Only a rest moves it | `total_moved_only_by_rest` | the same, and each link pulls both its ends alike |
| **The total and the gaps are all there is.** The pull works on the gaps and leaves the total alone | `clock_is_total_and_gaps`, `pull_unchanged_by_common_shift` | nothing |
| **A pull is quiet only where linked clocks agree.** So each cluster has one thing no pull touches, a value shared by all | `no_pull_if_and_only_if_linked_clocks_agree` | links pull together and not apart, both ends alike |

One argument each, with no counting of cases. *Why the last one holds:* weigh every value by its own pull and add up. What comes out is every gap squared, times its strength, with a minus. If all the pulls are nought, so is that total, and then every gap across a link is.

**It answers what claim C139 asked for.** [0.4.4.5.1](../../../../0__trunk/0_4_4__operation-at-levels/0_4_4_5__gain-lose/0_4_4_5_1__pull-by-position/README.md) proves that a connected ring of *four* keeps one shared motion that no pull touches, for any ordered numbers, and checks larger rings by script. Here it is proved for every finite net, in whole numbers.

**The rest is worth a look.** It is the one thing that can move the total. On [4.4.36](../../../../4__gravity/4_4__time-study/4_4_36__content-in-the-tick/README.md), if the size of a place ticks by this rule, content has one slot to enter by: the rest. So content would move what the clocks share, which none of them can move by pulling.

## 2. A crowd of paths is a clock

Now give every path a clock in every cell. Cells pull on each other. Paths may pull on each other too, in each cell as they like.

**Add the paths up, cell by cell. The totals tick by the cells' pull, and nothing the paths do to each other shows** (`total_of_time_paths_ticks_as_one_clock`). It takes two things: the paths' pulls on each other are alike at both ends, and the cells pull every path alike. The second can't be spared. Totals are a clock of their own exactly when every path is pulled alike (`total_is_a_clock_if_and_only_if_time_paths_pulled_alike`).

*In words:* what a crowd does inside itself is hidden from the clock it adds up to. That the paths have to be pulled alike is a little like everything falling alike. That is a likeness, and not a result about gravity.

## 3. An open reading: is a world clock such a total?

[3.3.3.4.25](../3_3_3_4_25__gaps-carry-arrows/README.md) finds that the link from clock readings to a path's arrow holds on a line only if the path's clocks are its own, and not the world's. That is a reading put in there, and not adopted. The two kinds of clock would be joined if this held:

> *What a world clock shows is the total of the paths' clocks in its cell.*

**This is a possible reading. It isn't adopted, and nothing here rests on it.** The theorems say that such a total behaves as a world clock does. They don't say that it is one. No number that could be measured hangs on it yet.

**Why it can't just be read off a path:**
- *A path alone doesn't show its clock.* Turn its arrow right over and the clock reads the opposite, while every square stays the same, and the squares are the odds. (By hand.)
- *How often it is found isn't a clock.* On a ring of three clocks at strength one half, the pull would ask for odds of minus one quarter (check W5).

**One guess didn't fit:** that the gaps *between paths* are the arrows. Those gaps are just what the total never feels, so such arrows could never reach a world clock. The arrows of 3.3.3.4.17 are made from gaps between *cells*, and those survive the adding up.

## 4. Does it serve both sides?

| Side | |
|---|---|
| **Relativity** | yes: a cluster's shared motion is its own, and only a rest moves it |
| **Quantum** | missing. On 3.3.3.4.25 the quiet pull does a job there, as a step in the proof that no recipe from values survives a look. But that is this page's last row and not its main fact, and the total itself has no quantum result yet |

So this isn't offered as a [shared piece](../../../../../docs/BOTH-SIDES.md). *What the quantum side would take:* the reading of section 3, or a result about arrows that needs the total to coast.

## How it was found

**It began as a different claim:** that a world clock shows the *average* of the paths' own clocks. Odds were expected to spoil it, since odds go by squares and squares don't tick by adding. They do spoil it, from three clocks up; on a ring of two it fits by luck (W5). Looking for what the average has that a single clock doesn't led to the total, and to the plain fact that a pull never touches it. That needs no odds and no paths, so it comes first here.

## Future work

- *How such a total could be read.* Compare a path with a part of itself that stays still. Asked whether the two go together or against each other, the difference of the counts would go by the arrow and not by its square. To prove: that such averages tick by the pull, and that a far look nobody tells of never shows in them.
- *Content as a rest on the total,* joined to 4.4.36.
- *The quiet pull* over any ordered numbers, not only whole ones. It would then take in the four-clock proof of 0.4.4.5.1, and one proof could go. That proof is in the mathematics package, and mathematics can't cite physics, so the quiet pull has to move there first. Sections 1 to 3 of the Lean file use no physics axiom and no reading, and belong there.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_26__TotalOfClocks.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_26__TotalOfClocks.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_26__TotalOfClocks.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) tc1.

## Assumptions

- Finitely many clocks, whole numbers. A tick is 2.11's: go on as before, add a rest and the pull.
- A link pulls both its ends alike. On a grid with one strength for each direction this holds; on other nets it is put in.
- For the quiet pull: strengths aren't below nought, which axiom 3c's floor gives.
- Section 2: the cells pull every path alike.

## Known vs new

| Piece | Status |
|---|---|
| Equal and opposite pulls leave the total motion alone | known since Newton |
| Quiet only where linked clocks agree | known: the kernel of a net's Laplacian, one dimension for each cluster (Chung 1997, chapter 1) |
| A total of paths is a clock exactly when all are pulled alike, and hides what they do to each other | ours as a statement; a short step from the first row, and not expected to be new |
| All of it in Lean, for any finite net, in whole numbers and without choice | ours |

## Sources

- F. R. K. Chung, *Spectral Graph Theory*, American Mathematical Society, 1997: the kernel of a net's Laplacian. Cited from general knowledge.
- I. Newton, *Principia*, 1687, corollary 3 to the laws of motion: equal and opposite pulls leave the total motion alone. Cited from general knowledge.
