# The tree: decimal codes and status marks

Every page in the repo has a code that says where it hangs on a tree. The operation is the trunk; pages are leaves on
branches. Brennan asked for this on Nov 30, 2026: "I almost kind of want to use something like a Dewey Decimal System
... so that it's simple to see where you're at with a simple string of letters, numbers, and decimals", with pages as
"leaves on a tree ... here's the branch it's coming off of ... and then here's how far we've explored down this way".
He also wanted the DRAFT label gone: "draft really just means still working on it". The codes went in with v0.5.0.

The registry, one row per page, is [TREE.tsv](TREE.tsv). [INDEX.md](../INDEX.md) shows the same tree with a line on
each page. `python3 tools/tree.py` checks that the registry, the folders, the page headers and the Lean file names agree
(CI runs it).

## A code

```
3 . 3 . 1 - O
│   │   │   └ status mark (moves as the work moves)
│   │   └──── page, numbered in the order the pages were written
│   └──────── branch line
└──────────── main branch (0 is the trunk: the operation itself)
```

- **The number is the address and never changes.** The letter is the state.
- **More parts mean further down that way.** One part is a main branch, two a branch line, three a page, and four or
  more are rounds and follow-ups of that page: `6.1.1.2` is Riemann round 3.
- **Dots separate the parts,** so `6.1.12` is fine and sorts after `6.1.2` (unlike library Dewey numbers).
- **When a branch line is one long study** (why quantum needs i, the time study, chemistry), the study takes the line's
  code and its rounds hang straight off it: why-i is `3.1`, and its rounds are `3.1.1`, `3.1.2`, ...
- **Pages under one parent are numbered in the order they were written** (the first date on the page, then the date
  git first saw it), so reading down the codes retells the journey.

## The status marks (they replace DRAFT)

| Mark | Means | Count now |
|---|---|---|
| **W** working | someone is on it now | 0 |
| **O** open | saved with a named gap; anyone may pick it up | 193 |
| **S** solid | settled: proved in Lean or checked by a framework check, with the geometric underpinning sure | 193 |
| **X** dead end, kept | the road stops here; the page stays because it marks a bound of the operation | 16 |

### The forced-fit flag (F)

Brennan, Dec 1, 2026: "we're just trying to see how things fit, not trying to fit them... Sometimes you just have to
try to fit them and then see where it doesn't fit." So a forced fit is allowed, and it is labelled so it is never
mistaken for a result. A page is a **forced fit** when a parameter, a piece or a form on it was chosen to match a target
(tuned, fitted to data, set to match, or put in by hand to make the model work) instead of derived from the axioms. The
flag sits beside the status mark, not in place of it: a page can be O and a forced fit. A flagged page

- is marked F in the `fit` column of [TREE.tsv](TREE.tsv);
- says `· **forced fit**` in its tree header, right after the code;
- has a `## Forced fit` section with three lines: **Tuned** (what was chosen), **Against** (the target),
  **Where it broke** (where the fit fails, kept per the keep rule).

`python3 tools/tree.py` checks all three. Textbook inputs that known physics also puts in by hand, written up as
background, are not our forced fits. The claims table has the same flag in its `forced-fit` column
([CLAIMS.md](CLAIMS.md)), and the unproven pieces of the operation itself are listed in [AXIOMS.md](AXIOMS.md).

The work runs W → O, S or X, and an S or X can go back to O when a lead reopens. Whether a result is known math or new
is a separate question, answered in each page's "Known vs new" section: a page can be S and wholly known (the gallery,
0.5).

## Where the code shows

- **On the page.** Each page's README opens, under its title, with a line like
  `**Tree [3.3.1-O](../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability · also at 0.5`
  (the link climbs from the page's folder to this file).
- **On the folder,** with underscores for dots and a double underscore before a short name:
  `topics/3__quantum/3_3_1__born-from-operation/`. The README inside keeps the name README.md so GitHub shows it with the
  folder. Folders sort in tree order.
- **On Lean files,** as `Lean_3_3_1__BornFromLaw.lean`: Lean needs a module name to start with a letter, so the code
  follows the word Lean, and the descriptive name keeps the file readable on its own. The shared library's modules carry
  the code of the page they belong to (`FusedAlgebra.Topics.Lean_3_1__WhyI`); the core modules sit on the trunk
  (`Lean_0_1__Base`, `Lean_0_2_1__Rungs`, `Lean_0_1_2__Cube`). Files built with Mathlib (`lean-library-mathlib/`,
  and the topic files that import Mathlib) keep their names for now: they follow Mathlib's naming, and their build is a
  separate, slow job.
- **In text,** codes are written with dots (`3.3.1`); underscores are only for file and folder names.

## A page on two branches

One home, plus "also at": the home is the branch the question came from, and the header and the registry name the other
branches. Vortex temperature is home at `1.9` (Brennan asked for a dial from random to order) and also at 5.3 (fluids)
and 3.3 (Bell). This follows the Universal Decimal Classification's habit of relating two classes with a colon, so it
can be written `1.9 : 5.3` where a short form helps.

## Adding a page

1. Pick the branch line and take the next free number on it (or under the page it grows from). Numbers are never
   reused.
2. Name the folder `<code with underscores>__<short-name>` and open its README with the tree header.
3. Add the row to [TREE.tsv](TREE.tsv) and a line to [INDEX.md](../INDEX.md), then run `python3 tools/tree.py`.
4. A page that turns out to belong elsewhere gets a new code; leave a line in its old folder's place in TREE.tsv's
   history (the changelog) saying where it went.
5. A new branch line takes the next free second number on its main branch. There is no free main branch: a tenth would
   mean redrawing the tree on purpose.

## Branches and branch lines

| Code | Branch or branch line | Folder or pages |
|---|---|---|
| **0** | **Trunk: the operation** | [topics/0__trunk/](../topics/0__trunk/) |
| **0.1** | Statement and axioms | 7 pages |
| **0.2** | The rungs (hyperoperation ladder) | 7 pages |
| **0.3** | Constants out of the operation | 6 pages |
| **0.4** | The landscape of fused laws | 4 pages |
| **0.5** | Known math through the operation (gallery, E2E tests) | 1 page |
| **0.6** | Where the operation appeared before (history) | 1 page |
| **0.7** | The operation as y = mx + b (notation) | 1 page |
| **1** | **Dials** | [topics/1__dials/](../topics/1__dials/) |
| **1.1** | Dial map, catalog, audit | 6 pages |
| **1.2** | Homothety dial k | 4 pages |
| **1.3** | Determinant dial d (plane law) | 5 pages |
| **1.4** | Odds t and corner weights | 6 pages |
| **1.5** | Size r, zoom and fractal dials | 6 pages |
| **1.6** | Order dial q and composition order | 5 pages |
| **1.7** | Height flow | 2 pages |
| **1.8** | Entropy as a dial | 2 pages |
| **1.9** | Random-to-order dial (temperature) | 1 page |
| **2** | **Shapes** | [topics/2__shapes/](../topics/2__shapes/) |
| **2.1** | The cube and other solids | 7 pages |
| **2.2** | Shape knobs and shape dials | 9 pages |
| **2.3** | Coordinates | 2 pages |
| **2.4** | Conics and walls | 2 pages |
| **2.5** | Number-theory geometries | 1 page |
| **3** | **Quantum** | [topics/3__quantum/](../topics/3__quantum/) |
| **3.1** | Why quantum needs i | 18 pages |
| **3.2** | Spin and i | 22 pages |
| **3.3** | Born rule and probability | 2 pages |
| **3.4** | Path sums and the classical limit | 3 pages |
| **3.5** | Noise and tunnelling | 3 pages |
| **4** | **Gravity, spacetime, time** | [topics/4__gravity/](../topics/4__gravity/) |
| **4.1** | Relativity and boosts | 3 pages |
| **4.2** | Curved space and general relativity | 43 pages |
| **4.3** | Newton's G | 1 page |
| **4.4** | The time study | 42 pages |
| **4.5** | Quantum-gravity bridges | 9 pages |
| **4.6** | Exotic spacetimes | 2 pages |
| **5** | **Fields, matter, heat, flow** | [topics/5__fields/](../topics/5__fields/) |
| **5.1** | Forces and their reach | 4 pages |
| **5.2** | Heat and statistical models | 6 pages |
| **5.3** | Fluids and vortices | 2 pages |
| **5.4** | Waves, PDEs and solitons | 2 pages |
| **5.5** | Against the data | 4 pages |
| **6** | **Big open problems** | [topics/6__big-problems/](../topics/6__big-problems/) |
| **6.1** | Riemann hypothesis | 31 pages |
| **6.2** | Navier-Stokes | 10 pages |
| **6.3** | Yang-Mills mass gap | 1 page |
| **6.4** | Three bodies | 4 pages |
| **6.5** | Fermat | 4 pages |
| **6.6** | P vs NP | 1 page |
| **6.7** | All the problems through the lens | 1 page |
| **7** | **Pure-math branches** | [topics/7__pure-math/](../topics/7__pure-math/) |
| **7.1** | Algebra | 6 pages |
| **7.2** | Analysis and probability | 8 pages |
| **7.3** | Topology and knots | 3 pages |
| **7.4** | Numbers and primes | 5 pages |
| **7.5** | Discrete maths and information | 5 pages |
| **8** | **Applied fields** | [topics/8__applied/](../topics/8__applied/) |
| **8.1** | Chemistry | 14 pages |
| **8.2** | Biology | 12 pages |
| **8.3** | Plants and soil | 4 pages |
| **8.4** | Economics and society | 5 pages |
| **8.5** | Engineering and computing | 3 pages |
| **9** | **Tools, maps, reviews** | [topics/9__reviews/](../topics/9__reviews/) |
| **9.1** | Lean library and Mathlib | 6 pages |
| **9.2** | How proofs behave | 5 pages |
| **9.3** | Leads and honesty ledgers | 7 pages |
| **9.4** | Names | 3 pages |
| **9.5** | Maps of the work | 2 pages |

## How the first marks were set

The marks on Nov 30 were sorted in one pass from the old labels, not from a fresh read of every page: a page marked
DRAFT became O, a page listed as finished became S, or X where its verdict was negative (Riemann rounds 3 to 8 and its
physical-model, potential, blow-up and spin–orbit pages, torsion, proof complexity, and the time study's fix-count,
states, G-dial and probability pages), and an unlabeled page became S. So an S from this pass means "not marked as
unfinished before", and a page that doesn't meet S's bar (Lean or a framework check) moves to O when someone reads it.
The word DRAFT was taken out of page titles and opening lines; it still shows in some pages' history ("pushed as a
DRAFT") and on sections inside a page that are still open.

## Assumptions

- Which branch a page sits on is a judgement from its title and opening lines; a few pages could sit elsewhere, which
  is what "also at" is for.
- Page order under a parent uses the first date in the page's opening lines, then git's first-add date, then the name.
- The first marks come from the old labels, as above.

## Known vs new

- **Known:** decimal classification (Dewey, 1876); outline numbering with dots at every level (legal and technical
  documents); the Universal Decimal Classification's colon for relating two classes (Otlet and La Fontaine, 1905).
  Mathematicians also file work by the AMS Mathematics Subject Classification (MSC2020); a page could carry its MSC code
  next to its tree code later.
- **New here:** only the application: this repo's branch map, the four marks, and the rule that a page's number is
  permanent while its mark moves.
