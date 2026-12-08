# Importance: how much a claim matters

The claims table ([CLAIMS.md](CLAIMS.md), source [claims.csv](claims.csv)) already sorts every row by rigor, on the ladder theorem, checked result, position, open. Rigor says how sure we are. It doesn't say how much a row matters. Brennan, Dec 1, 2026: "the rigor is one thing but the actual how important is this we didn't actually get to." He also said it "seems a bit subjective", so the rule is written down here, every score carries a one-line reason, and the script checks that each score follows from its reason. A score is a judgment you can argue with, not a measurement.

## The rule

Two steps: a base score from the README's guiding principle, then one step up for a lead on a famous problem.

**Step 1, base score.** The guiding principle is an idea, not a catalog: a theory is a compression, so what counts is explaining something the operation wasn't built for.

| Base | Name | A result | A bound (where the operation stops) |
|---|---|---|---|
| **0** | foundation | The operation's own algebra: its definition, identity, lift, units, wall, the line picture. Everything rests on it; it explains nothing beyond itself. 0 means "the base", not "unimportant to keep". | – |
| **1** | restates | One known fact written in the operation's notation, or a self-contained fact that reaches nothing outside its page. | A limit of one tool or one example. |
| **2** | unifies | Joins two or more facts known apart into one move of the operation, or ties the operation to another area so that a number or a limit comes out, even when the tie is known or is one step of the lift. | A sharp edge of the operation's reach: an answer to a question a reader would ask of the operation. |
| **3** | core | Says something the operation wasn't built for that isn't one step of the lift (1 + k·a, which turns the operation into multiplication): derives a number, forces a structure, or answers a big question. | Not available: a bound reaches 3 only through step 2. |

The test against one step of the lift matters because every nonzero dial is plain multiplication in other units (claim C03). A reading that only says "this is multiplication by 1 + k·a" is real but small.

**Step 2, the famous-problem step.** Brennan, Dec 1, 2026: "if we found something in a lead on a famous problem, it feels like that would be important." A row that gives a real lead on a famous problem goes up one, to at most 3, whatever its rung. A real lead says something specific that someone working on that problem could test or use, positive or negative. Naming the problem is not enough. The problem goes in the row's `famous` column. The ones in use: time's arrow, why 3+1, gravity and quantum gravity, union-closed sets (Frankl). Navier–Stokes and the other Millennium problems count as soon as a row gives a lead on one.

## How a row is scored

- **Score the sentence as if it holds.** The rung is the rigor; importance doesn't count it a second time. That is why an open row can sit at 3 with "open" beside it.
- **The reason opens with the base**, as `Base 2 (...)` or `Foundation:`, and names the famous problem when the step applies. `tools/claims.py` checks that the score is the base, or the base plus one (capped at 3) when `famous` is set, that a bound's base stops at 2, and that a foundation row takes no step.
- **Hinges.** When open work would move the score, up or down, the `importance-hinges` column says what: a literature check that finds a result in print, a requirement still held rather than derived, a reading that hasn't been used yet.
- **Negative results stay in view.** A bound is scored by what it rules out and can reach the core list. Nothing is hidden or dropped: every row is still in the table, at its score.
- **Disagree in the open.** If a score looks wrong, open a claim-challenge issue with the score you'd give and why.

## What the first pass found (Dec 1, 2026)

44 rows: 6 at 0, 13 at 1, 12 at 2, 13 at 3. The core list at the top of [CLAIMS.md](CLAIMS.md) groups the 13 by problem: time's arrow (C25, C27, C28, C30, C35), why 3+1 (C23, C45, C47), gravity and quantum gravity (C13, C26, C44, C46), union-closed sets (C38).

Three things stood out, and they are worth saying plainly:

1. **No proven or checked row reaches 3 on its own.** The only rows at base 3 are the two open ones, C25 (time's arrow from an append-only log) and C26 (why the Newman–Janis shift works). Every proven or checked row at 3 got there through the famous-problem step. So the operation has not yet been shown to explain something it wasn't built for; that is the next thing to aim at, and C25 and C26 are where.
2. **Most of the core is edges.** 8 of the 13 are bounds: the operation alone gives no arrow of time (C27), picks no signature (C23, C45), needs a metric added for gravity (C13) and adds no length unit (C46). That is how the theory is learning its shape, and it is why bounds are kept.
3. **Some guesses held and some didn't.** The call named time's arrow (C27 to C29), evolving k (C30), the union-closed 0.382 stall and Penrose's spin + ½ as likely core. C27, C28, C30, C38 and C44 are at 3, all through the famous-problem step. C29 is at 2. C44 hinges on a literature check, since the operation's part there is one step of the lift (2j + 1 = 1 + 2·j). The headline C12 (Schwarzschild's deficits as inverses) scores 1: it is the one known fact g_tt·g_rr = −1.

## What the Dec 8, 2026 review changed

Two independent reviews of the whole repo (Dec 8, 2026) found that the famous-problem step had been given too freely. The rows that got it restate known results (Schur's theorem, the spinor facts behind 3 + 1, the reversibility of any group action, the equation already inside the entropy method for union-closed sets, a known Racah coefficient) and give nobody working on those problems something new to test. By this page's own rule (naming the problem is not enough) the step came off twelve rows: C13, C23, C27, C28, C29, C30, C35, C38, C44, C45, C46 and C47. Each dropped one point, and each row's hinge note says what would bring the step back. No row was removed and no rung moved.

That leaves only the two open hypotheses, C25 (time's arrow from an append-only log) and C26 (why the Newman–Janis shift works), at 3. It says the same thing the first pass said in point 1 above, more plainly: no proven or checked row yet shows the operation explaining something it wasn't built for.

## Assumptions

- The score treats each claim's sentence as true; whether it is true is the rung's job.
- "Known", "one step of the lift" and "famous" are judgment calls made from the sources and pages each row cites; the reasons say which call was made.
- The list of famous problems is short on purpose and grows only when a row gives a real lead.

## Known vs new

Scoring claims by how much they explain is ours, a working tool for this repo, not a published method. The reasons cite known results through the sources already in each row of [claims.csv](claims.csv).
