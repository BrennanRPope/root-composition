**Tree [3.3.3.2-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3 entanglement](../README.md)

# Why meetings leave threads, and why reading one end settles both: axiom 4's last two parts from axioms 6 and 7

> Brennan, Dec 2, 2026, answering a list that offered "Axiom 4's other two parts: try to derive them too, like the no-sync part": "All three". Background: earlier that day the no-sync part of axiom 4 was derived from 3D space and the light cone ([3.3.3.1](../3_3_3_1__no-sync-threads/README.md), C95) and he narrowed the flag ("Narrow the flag").

**Result. Both parts follow, but not from axioms 1 to 3 alone. They follow from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, which went in this morning to make complex values fall out (C82), not for entanglement. With axiom 7 a pair of cells has one joint record. Any meeting that is more than two separate turns (or those and a swap) ties that record into a thread, and the ends' own turns can neither open nor close it, so it outlives the meeting until an outside trade takes it over. A reading at one end (axiom 6) that keeps its entry and gives the half-turn chances (C44) is forced to be a projection, and it leaves the far end fully settled while sending nothing; the pair reaches exactly 2√2. With 3.3.3.1, that is all of axiom 4 accounted for by axioms 6 and 7. So axiom 4 no longer needs to be its own patch, though its flag doesn't vanish: it moves onto axioms 6 and 7. On this basis the maintainer retired axiom 4 (Dec 2, 19:36: "Retire it").**

![Four panels. 1: thread strength left behind against how much a meeting swaps, an arch from 0 at no trade up to 1 at half and back to 0 at a full swap; inset, a histogram of 1000 random meetings' mean thread, all between 0.4 and 0.67, with a black bar at 0 for local turns only. 2: thread strength against ticks after the meeting; A to B stays at 1 for 600 ticks while the ends turn on their own, then falls to 0 as A trades with an outsider C, while C to B rises from 0 to 1. 3: worst chance error over 400 records against how far a reading leans off its own line, a V with its only zero at 0, marked as the projection. 4: how settled B is against the pair's thread strength: grey dots on the curve sqrt(1 − thread²) before A is read, a flat green line at 1 after](figures/tf1_threads_from_products.png)

## The journey

**1. What is left to derive.** Axiom 4 has three parts: (a) a meeting can leave a thread whose ends move apart, until a trade with an outsider breaks it; (b) the thread carries no trade or sync; (c) its two ends are one cell, so reading either settles both. Part (b) follows from (a) plus 3D space and one light cone (3.3.3.1). This page asks about (a) and (c).

**2. Rule it out first: axioms 1 to 3 alone (T1, a miss).** If each cell keeps its own record, a meeting can rewrite the pair's two records however it likes, but afterwards each end answers from its own record. Then every pair carries fixed answers and Bell's sum stays within 2 (C71, proved in Lean). 4000 random meetings with random reading rules top out at exactly 2.000. **So neither part can come from axioms 1 to 3: something must make a pair's record more than two records side by side.**

**3. The axioms already have that something.** Axiom 7 (two cells combine as a product) was added this morning, with axiom 6 (a cell's turns multiply its values), as the two readings that make complex values fall out (4.4.29.32, C82). Under axiom 7 a pair of two-level cells has one record, a 2 × 2 table T: rows for A's two values, columns for B's. Two separate frames make an outer product, whose determinant is 0 (`Entanglement.two_frames_det`), so the determinant measures how far the pair is from two separate frames. Twice its size is the thread strength (Wootters' concurrence): 0 for untied cells, 1 for a fully tied pair.

**4. The ends' own turns can't touch the thread (T2).** Under axiom 6, A's turn multiplies A's values, so it acts on the table as A · T, and B's turn as T · Bᵀ. The determinant then multiplies by det A · det B (Lean, `local_det`), and a turn has size-1 determinant. So once the ends part, nothing they do on their own opens or closes a thread (`local_never_opens`, `local_never_closes`). Over 10 000 ticks of random turns at both ends a thread of 0.6673 drifts by 6 × 10⁻¹³, and an untied pair never rises above 10⁻¹⁴. Moving apart is just more local turns, so **the thread outlives the meeting**: the "ends move apart" in part (a) needs no rule of its own.

**5. Meetings make threads (T3).** A meeting is the one place the two cells' values meet, so under axiom 6 applied to the pair it is a joint turn of the whole record. The spin trade (stay a little, swap a little) on up meeting down leaves a thread of exactly |sin 2t|: zero only for no trade and for a full swap (panel 1). Lean, in any commutative ring: the trade p·(stay) + q·(swap) on two separate frames u, v leaves a table of determinant −p·q·(u₀v₁ − u₁v₀)² (`trade_det`), so it ties any two cells that differ as soon as it both keeps and swaps. Every one of 1000 random joint turns leaves threads (mean 0.40 to 0.67 over random untied starts); only local turns, with or without a swap, leave none (below 10⁻¹⁵). That last fact is a known theorem: a two-cell turn leaves every untied pair untied only if it is local, possibly with a swap (Zanardi, Zalka and Faoro 2000). **So "a meeting can leave a thread" is not a choice: almost every meeting does.**

**6. An outsider's trade takes it over (T4).** Tie A to B, then let A trade with an outsider C: the A–B thread falls from 1 to 0 as the C–B thread rises from 0 to 1 (panel 2). This is 3.3.3's E9 again, and the known monogamy of ties (Coffman, Kundu and Wootters 2000). The "broken by an outside trade" clause of part (a) follows too.

**7. What a reading at one end may do (T5).** Under axiom 6 a reading at A acts on the pair's record as M · T: only A's side. Two things are asked of it, both already in the theory:

- *It keeps its entry*: read A again and you get the same answer, as an append-only log suggests (C25). Then M's output lies on the outcome's own line a, so M = |a⟩⟨m| for some row m.
- *Its chances are the half-turn rule* (C44), for every record.

Those two force m to be a, up to a phase: a reading that leans off its own line by any amount gets the chances wrong somewhere (panel 3; worst error 0.094 at a lean of 0.1, zero only at 0). Lean (real case): the chance identity for every record gives m₀² = 1 and m₁ = 0 (`reading_forced`). This is the textbook Lüders rule, here coming out of the two demands rather than put in.

**8. So reading one end settles both (T5).** After A reads a, the record is a ⊗ (row of T picked by a): a product, with B's part fixed. Before the reading B's own record is only as settled as the thread allows: its settledness (Bloch length) is √(1 − thread²), to 5 × 10⁻¹⁵ over 2000 random records, and Lean proves the real case (`settledness_is_thread`: 1 − 4 det²). After the reading it is 1.000000000000 for every record (panel 4). The stronger the thread, the less settled B was on its own, and the reading at A settles it fully: **reading either end settles both, as part (c) says.** It sends nothing: A's choice of setting moves B's average record by at most 10⁻¹⁵ (Lean, real case: `setting_free`). On the fully tied pair the reading gives CHSH = 2.828427 = 2√2, the same as 3.3.3's far account (C72).

**9. A path tried and dropped.** Could a reading at A act on "A's half" of the record alone, leaving B's half untouched? When the thread is nonzero there is no such half: a tied table is not an outer product (`Entanglement.singlet_one_cell`), so there is nothing that is A's own to act on. A soft reading that doesn't keep its entry (M of full rank) leaves B only partly settled, but it breaks the first demand. Neither is a way round.

## What it means

- **Derived, on conditions:** parts (a) and (c) of axiom 4 follow from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, the half-turn chances (C44) and readings that keep their entries. With part (b) from 3.3.3.1, axiom 4 adds nothing that axioms 6 and 7 don't already give.
- **Not new as physics:** that a joint state space built as a product makes entanglement, and that repeatable readings with Born chances are projections, is textbook quantum mechanics (Schrödinger 1935; von Neumann 1932; Lüders 1951). What is new to this repo is that the axioms chosen this morning for complex values already carry entanglement, so the rule added for entanglement on Dec 1 is redundant.
- **Where the flag goes:** with axiom 4 retired, its content rests on axioms 6 and 7, which are flagged. The number of flagged patches drops from four to three; nothing becomes unflagged that wasn't. 3.3.3's rule, chosen to match entanglement, is now a consequence of axioms chosen for a different reason, which is the stronger position. 3.3.3 keeps its forced-fit label, because axioms 6 and 7 are still unproven.
- **One hoped-for route closes:** docs/AXIOMS.md suggested axiom 7 might come from axiom 4's thread. With axiom 4 coming from axiom 7, that route is circular (the axioms page now says so). Axiom 7 needs another source (axiom 6 might come from the lift; axiom 7 has none yet).
- **Done with the maintainer's approval:** asked "Should axiom 4 be retired as its own patch? Its flag would move onto axioms 6 and 7", he answered "Retire it" (Dec 2). Axiom 4 is retired on docs/AXIOMS.md, this result (C98) is listed among the core results checked numerically, and the change is logged in docs/AXIOM-CHANGELOG.md.

## Raw or unproven

Nothing is fitted and no measurement is compared. The 2√2 here is a mathematical value matched to C72's, not to an experiment.

## Assumptions

- Axioms 6 and 7 as on docs/AXIOMS.md at Dec 2, 18:59. Axiom 7 is read as C82 reads it: two complex cells combine as a product, and sync (axiom 3) makes their two quarter turns one, so the pair's record is a vector in C² ⊗ C² (4.4.29.32).
- Cells are two-level (spin ½). A meeting is a joint turn that keeps the total chance 1 (a unitary); records are pure. Mixed records and three or more levels are not checked.
- A reading keeps its entry (reading again gives the same answer). This is motivated by the append-only log (C25, a hypothesis) but is assumed here, not derived.
- Chances follow the half-turn rule, C44's (1 + cos θ)/2, written as |⟨a|ψ⟩|².
- Lean (`Lean_3_3_3_2__ThreadsFromProducts.lean`): `local_det`, `local_never_opens`, `local_never_closes`, `trade_det`, `trade_up_down` hold in any commutative ring; `reading_forced` also needs that only 0 squares to 0; `bloch_before`, `settledness_is_thread` and `setting_free` are the real case. The complex case, the random meetings (T3), the outsider trade (T4) and 2√2 are numerical checks only.
- Numerical checks use a fixed seed; sizes are as printed in `checks_output.txt`.

## Known vs new

- **Known:** entanglement from product state spaces (Schrödinger 1935); the 2 × 2 determinant as the measure of a two-cell tie, concurrence (Hill and Wootters 1997; Wootters 1998); local turns preserve it (standard); only local turns and the swap leave every untied pair untied (Zanardi, Zalka and Faoro 2000); repeatable readings with Born chances are projections (von Neumann 1932; Lüders 1951); no-signalling (Ghirardi, Rimini and Weber 1980); monogamy (Coffman, Kundu and Wootters 2000); Bell's bound for separate records (Bell 1964, C71).
- **Ours (reframing):** within these axioms, axiom 4's thread part and one-cell part are consequences of axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15 (added for complex values) plus C44 and repeatable readings, so with C95 axiom 4 is redundant as a separate patch.
- Row C98 in [CLAIMS.md](../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/checks.py` (about 12 seconds) writes `checks_output.txt`, `results.json` and `curves.npz`; `python3 figures.py` redraws the picture from `curves.npz`. Lean: [`lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_2__ThreadsFromProducts.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_2__ThreadsFromProducts.lean).

## Sources

- E. Schrödinger, Proc. Cambridge Philos. Soc. 31, 555 (1935).
- J. von Neumann, *Mathematische Grundlagen der Quantenmechanik* (Springer, 1932).
- G. Lüders, Ann. Phys. (Leipzig) 8, 322 (1951).
- S. Hill and W. K. Wootters, Phys. Rev. Lett. 78, 5022 (1997); W. K. Wootters, Phys. Rev. Lett. 80, 2245 (1998).
- P. Zanardi, C. Zalka and L. Faoro, Phys. Rev. A 62, 030301 (2000).
- V. Coffman, J. Kundu and W. K. Wootters, Phys. Rev. A 61, 052306 (2000).
- G. C. Ghirardi, A. Rimini and T. Weber, Lett. Nuovo Cimento 27, 293 (1980).
- J. S. Bell, Physics 1, 195 (1964).
