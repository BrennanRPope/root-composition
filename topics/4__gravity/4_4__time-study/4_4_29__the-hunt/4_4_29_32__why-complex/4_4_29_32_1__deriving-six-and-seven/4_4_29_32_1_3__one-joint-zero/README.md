**Tree [4.4.29.32.1.3-O](../../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../../README.md) › [4.4.29.32 why complex](../../README.md) › [4.4.29.32.1 deriving axioms 6 and 7](../README.md)

# One joint zero: does axiom 2 give axiom 7?

> Brennan, Dec 5, 2026, 02:17 UTC, in the main chat: "I just reset my usage and only have 8 hours, so please do your
> best to advance all projects". Earlier, on what the axioms should ask (Dec 3, 21:19): "we wanna have assumptions that
> require less".

**Adopted (Dec 5, 02:51, Brennan: "Swap it"): axiom 7 now rests on these four rules.**

**Result. Yes, given one reading of axiom 1: every record, of any size, is a value in one set with the one
operation on it. If the pair has one zero, so that moving either cell's zero by a value moves the whole joint record by
that value, the joint is fixed by one record and the two cells' placements (Lean, on any sets). For cells of numbers
that is the product a·b. Round 1 left a gap for complex cells: a placement that triples each turn passes everything
but adding. Round 2 closes it: meetings group and keep information, so the placement is the value itself and the joint
is the operation (Lean). Round 3 handles records with more parts: with all records in one set, rounds 1 and 2 apply to
it directly, and keeping information picks the set. Every reading of two complex cells that adds in each cell is a
fixed mix of the four real products (Lean), so the four-product record (C105's) keeps all such readings can tell,
while the one-turn products a·b and a·b̄ each lose pairs (Lean). Round 4 (Dec 8) does the same for any number of
cells: every adding reading of n cells is a fixed mix of the 2^n products, and no product is wasted (Lean). Round 5
(Dec 8) tests the last two readings and finds neither follows: a placement that keeps reals, sizes and i fails
grouping, and one that groups forgets the sign (Lean). Together they are one line, the zero record is a zero for
meetings (Lean). The tick idea was circular and is kept as a miss.**

![Three panels: the product's record, the pair's two zeros, and a tripling placement](figures/one_joint_zero.png)

*Left: the product's record a·b. Moving cell A's zero by a size of 2 doubles the whole record (arrows). Middle: the
side-by-side pair (a, b). Moving A's zero by 2 should double the record if the pair had one zero (rings), but the pair
stretches A's entry only (dots); the lines show the gap. Right: the turns of a complex cell (dots) and where a tripling
placement puts them (squares). It multiplies and keeps sizes, but the place of 1 + i (red) isn't the sum of the places
of 1 and i (purple).*

![Three circles: placing once, tripling and conjugating, each placed once and twice](figures/grouping.png)

*Round 2. The same turns met in two orders. Meeting a with (b then c) places a's turn once (dots); meeting (a with b)
and then c places it twice (rings), when b and c are left untouched. Placing once (left) lands each ring beside its dot
on the same ray. Tripling (middle) and conjugating (right) send them apart, so neither groups.*

![A mixing table and bars for three pairs](figures/records.png)

*Round 3. Left: each one-turn product is a fixed mix of the four real products x₁y₁, x₁y₂, x₂y₁, x₂y₂. Right: three
pairs read by the four products (left of the dashed line) and by the one-turn products (right). The four tell all three
pairs apart; a·b can't tell (i, −i) from (1, 1), and a·b̄ can't tell (i, i) from (1, 1).*

![An 8 by 8 grid of unit records and bars for three rows](figures/many.png)

*Round 4. Left: each row of unit cells (each cell 1 or i) gives one unit record, so the eight products of three cells
span all eight directions. Right: (i, i, −1) and (1, 1, 1) have the same one-turn triple product a·b·c but different
records; flipping two cells, (−i, −i, −1), gives the same record as (i, i, −1).*

![A 2 by 2 table of four placements: the value itself, the size map, the fifth power and the squared size](figures/readings.png)

*Round 5. Rows: does the joint group? Columns: does the placement keep information? Dots are values, squares their
placement once, rings their placement twice. Grouping is each ring sitting on its square; keeping is no two dots
sharing a square. The fifth-power placement (bottom left) keeps every dot apart but its rings slide off; the size map
(top right) groups but sends t and −t to one square. Only the value itself (top left) does both.*

## The question

[Axiom 7](../../../../../../../docs/AXIOMS.md) says two cells combine as a product. It rests on one reading: the joint
is built from a cell's entries and numbers by the operation itself, with no log
([3.3.3.3.1](../../../../../../3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/3_3_3_3_1__algebraic-joint/README.md),
C108, C111). Round 6 ([4.4.29.32.1.2](../4_4_29_32_1_2__no-shared-zero/README.md), C119) drew axiom 6 from axiom 2's
own zero with no such reading. Can the same move carry axiom 7?

## The journey

1. **What separates the product from the pair.** Both keep every value of both cells. The difference shows when one
   cell's zero moves. Double A's value: the product's record a·b doubles as a whole; the pair's record (a, b) changes in
   one entry only (middle panel). The product's record has one zero and one size. The pair keeps two, side by side.
2. **The reading.** Axiom 2 gives each point its own zero, turn and size (round 6). Read a meeting's record as one
   point with one zero: moving a part's zero by a value c moves the joint's zero by c's place in the joint, ρ_A(c).
   Written out, J(c ∘ a, b) = ρ_A(c)·J(a, b), and the same for B.
3. **That fixes the joint** (`joint_from_zero`). Put a = e: J(c, b) = ρ_A(c)·J(e, b), and again for b. So
   J(a, b) = ρ_A(a)·ρ_B(b)·J(e, e): one joint zero, J(e, e), moved by the two placements. It is round 6's proof applied
   once per cell. No grouping, no "built by the operation", no smoothness: any sets with an identity.
4. **Cells of numbers: the product, and it adds** (`numbers_joint`, `numbers_joint_adds`). When a cell's values are
   numbers, c's place in the joint is the number c scaling the record. Then J(a, b) = a·b·J(1, 1), the product, and it
   adds in each cell for free. By brute force on numbers mod 2 and mod 3, every map was tried and exactly these pass
   (checks.py). This is the step axiom 7's floor was there to supply, now with no floor.
5. **Miss: the pair** (`pair_not_one_zero`, `pair_two_zeros`). The pair fails the one-zero reading (J(2, 1) = (2, 1),
   not 2·(1, 1)). It passes a two-zero version, where A's move scales A's entry only. So the reading is exactly what
   separates the product from the side-by-side joint. The product passes it (`product_one_zero`).
6. **Miss: complex cells.** A cell with complex values has two entries, and c's place in the joint is no longer just
   a number scaling. It is some ρ_A that multiplies (round 6 makes it a turn by a value). Does it add? Not forced. The
   placement ρ(z) = |z|·(z/|z|)³ multiplies, keeps every real number, keeps every size and triples each turn
   (`triple_keeps_reals`, `triple_mult`), and doesn't add: ρ(1 + i) = −1 + i, but ρ(1) + ρ(i) = 1 − i
   (`triple_witness`; right panel). In Lean it is written N(z)·ρ(z) = z³ to stay on Gaussian integers. Checked over
   the turn counts n = −5 to 5: every ρ_n multiplies, the odd ones keep the real numbers, and only n = 1 and n = −1
   add (checks.py). Those two are the value itself and its conjugate, and together they give the four products x·y and
   x·ȳ of C105.
7. **So the gap narrows to one turn.** For complex cells, the one-zero reading leaves exactly this: a cell's turn,
   placed in the joint, turns it once (n = ±1), not three times. Saying "c acts on the joint as itself, entry by entry"
   closes it, but that is axiom 7's floor again, now on the placement of a single cell's turns rather than on the
   whole joint.

**Round 2 (Dec 5): checking the tick idea before asking.**

8. **Miss: the tick idea is circular.** The idea was that the pair's tick is its cells' ticks, so a pair with one
   cell idle turns at that cell's rate, which with energy as a turning rate (C70) would rule out tripling. But the
   pair's clock can only be read through the placement. "The pair turns at A's rate" already says A's turn is placed
   once. It restates the gap instead of closing it.
9. **Meetings group.** The operation groups (axiom 1). So should meetings: meeting a with b and then with c should give
   the same record as meeting a with the record of b and c. Take the record to be a value of the same kind as a cell's
   (so it can meet again), with one placement ρ for both slots. Then placing the zero gives the zero (`place_zero`),
   meeting an untouched cell records the placement, J(a, e) = ρ(a) (`meet_zero`), and grouping with b = c = e gives
   ρ(ρ(a)) = ρ(a): **placing twice is placing once** (`grouping_idem`; second figure). Tripling fails this:
   ρ(1 + i) = −1 + i, but ρ(−1 + i) = 1 + i (`triple_not_idem`). So does conjugation (`conj_not_idem`). Over the turn
   counts n = −5 to 5, only n = 1 groups (checks.py).
10. **Keeping information finishes it** (`grouping_keeps_is_op`). If the record keeps a's value (different a, different
   record), ρ(ρ(a)) = ρ(a) gives ρ(a) = a. The placement is the value itself, and the joint is J(a, b) = a ∘ b: the
   operation. That adds wherever the operation does, with no floor, no smoothness and no grain.
11. **Miss: grouping alone isn't enough.** On a grain of 12 turns, the map that keeps each turn's 2-power part (third
   turns go to zero) is idempotent, multiplies, keeps the half turn and the quarter turn, and doesn't add
   (checks.py). It loses information, which step 10 rules out. Without a grain, choice-built maps of the same kind
   exist, and keeping information rules them out too.
12. **Where the model choice bites.** Steps 9 and 10 treat the record as a value of the same kind as a cell's. C105's
   joint of two complex cells has four real entries, a different kind. There the same argument needs one placement
   rule at every level: if a cell's turn is placed n times into a pair and the pair's n times into a triple, grouping
   asks n·n = n, so n = 1. That step is argued, not in Lean.

**Round 3 (Dec 5): records with more parts.**

13. **The level step dissolves.** Round 2 needed the record to be a value of the same kind as a cell's, and records of
   two complex cells have four parts. Instead of asking for one placement rule at every level, put every record, of any
   size, in one set, with a cell's value as a one-cell record and the empty record as the zero. That is axiom 1 read
   on records: one operation for everything. Then rounds 1 and 2 apply to that set as it stands: the joining is the
   set's own operation, and it adds in each cell wherever the operation adds.
14. **Which set? Keeping information picks it.** Several sets fit. If both cells share one quarter turn, the record is
   the complex product a·b; with one turn reversed, a·b̄. Both add in each cell and have one zero, and both lose pairs:
   a·b can't tell (i, −i) from (1, 1) (`shared_loses`), and a·b̄ can't tell (i, i) from (1, 1) (`conj_loses`).
15. **The four products keep it all** (`bilinear_factors`). Every reading of two two-part cells that adds and scales
   in each cell is a fixed mix of the four products x₁y₁, x₁y₂, x₂y₁, x₂y₂, so a record of the four keeps everything
   any such reading can tell. The one-turn products are two such mixes (`shared_is_mix`, `conj_is_mix`; table in the
   third figure), and the four tell apart the pairs they lose (`four_keeps_witnesses`). The four products are the real
   tensor product, C105's record, and a·b and a·b̄ together carry the same as the four (the table is invertible). C105
   reached them from each cell's own turning direction; here keeping information reaches them too. Checked: the
   eight products of three cells span all eight directions, and a·b·c loses (i, i, −1) against (1, 1, 1).
   *Correction (Dec 5, after a review):* "keep it all" overstated this. The four can't tell both cells from both
   flipped, (a, b) against (−a, −b) (`four_flip`), and no reading that scales in each cell can (`adding_flip`). So a
   meeting's record can't keep the pair itself; what the four keep is everything any adding reading can tell, and
   every other such record can be read off them. That is the sense in which they are picked. "Keeping information"
   in step 10 means the placement of each cell keeps its value, a different sense, and the one that holds.
16. **What carries it now.** One reading: every record is a value in one set with the one operation on it (axiom 1
   on records), alongside axiom 2's own zero for a record, meetings grouping and meetings keeping information. Step 15
   is the textbook universal property of the tensor product, proved here for two-part cells over the integers; larger
   cells and three or more cells are checked numerically only.

**Round 4 (Dec 8): records of many cells.** Brennan, 02:22 CT, said "Yes" to proving the three-cell records in Lean,
the last numbers-only piece of axiom 7.

17. **Any number of cells** (`multi_is_mix`, in
   [Lean_4_4_29_32_1_3__ManyCells.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_3__ManyCells.lean)).
   Line n two-part cells up in a row. A reading that adds and scales in each cell, with the other cells held fixed,
   is a fixed mix of the 2^n products, one entry from each cell. The proof peels off the last cell: such a reading is
   that cell's first entry times one reading of the rest plus its second entry times another, and each of those two
   adds and scales in the remaining cells, so the same step repeats down to no cells at all. It holds over any
   number system with + and ×, so on fractions too.
18. **No product is wasted** (`mix_unique`). If a mix reads 0 on every row of cells, every weight in it is 0. So two
   different mixes always give two different readings, and the 2^n products are independent: the numerical "span all
   eight directions" is now `three_span` (the eight rows of unit cells give the eight unit records) and, for any n,
   this theorem.
19. **Three cells, spelled out** (`prods_three`, `three_is_mix`, `triple_loses`). The record is the eight products
   a₁b₁c₁, a₂b₁c₁, …, a₂b₂c₂, every adding reading of three cells is a mix of them, and the one-turn triple product
   a·b·c can't tell (i, i, −1) from (1, 1, 1) while the eight can (fourth figure).
20. **The correction carries over** (`three_flip`, `three_reading_flip`). Flipping the signs of any two of the three
   cells leaves all eight products unchanged, and so every adding reading. As with two cells, the record keeps what
   every adding reading can tell, not the row itself.
21. **What this leaves.** Records of any number of two-part cells are now in Lean. Cells with more parts (quaternion
   cells, four parts) are not; axiom 6 makes a cell's values complex, two parts, so axiom 7 doesn't need them. The two
   readings, meetings group and meetings lose nothing, are still readings.

**Round 5 (Dec 8): are the two readings forced?** Brennan, 07:06 CT: "Test them". The test: does either reading follow
from the operation and the other rules, or is each independent, with a counterexample, as axiom 6's last flag was?

22. **The rules split the joint** (`rules_split`, `split_rules`, in section G of
   [Lean_4_4_29_32_1_3__OneJointZero.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_3__OneJointZero.lean)). Read the
   operation on a cell's values through its slope, so values multiply. Then one zero per record, with each cell's
   re-zero moving the record by that cell's placement ρ, gives exactly this: the joint is J(a, b) = ρ(a)·ρ(b), and ρ
   multiplies and keeps 1. Conversely every such ρ passes those rules. So the two readings are statements about ρ alone.
23. **Grouping is "placing twice is placing once"** (`split_groups_iff`). The joint groups exactly when ρ(ρ(a)) = ρ(a)
   for every a. Losing nothing is ρ being one-to-one. Together they say ρ is the value itself (`split_both_iff`).
24. **Grouping doesn't follow** (`fifth_mult`, `fifth_keeps_reals`, `fifth_keeps_sizes`, `fifth_fixes_i`,
   `fifth_passes_but_not_grouping`). On Gaussian fractions, ρ(z) = z⁵/|z|⁴ multiplies, keeps every real fraction,
   every size, and i itself (i⁵ = i), so it gets past sync, which ruled out conjugation, and past "keeps reals", which
   rules out tripling. It keeps information too: z⁵/|z|⁴ = w⁵/|w|⁴ forces |z| = |w| and z⁵ = w⁵, and the only roots
   of unity among Gaussian fractions are ±1 and ±i, none a fifth root but 1 (checked on 1089 values, argued by that
   fact, not in Lean). It fails grouping: ρ(1 + i) = −1 − i and ρ(−1 − i) = 1 + i. Conjugation (`conj_mult`,
   `conj_keeps`) is a second witness, fully in Lean, but it sends i to −i.
25. **Losing nothing doesn't follow** (`absr_passes_and_groups_but_loses`). On numbers, ρ(t) = |t| multiplies, places
   twice as once, keeps every size, and passes the one-zero rules, so the joint |a|·|b| groups; it forgets the sign.
   On Gaussian fractions the all-or-nothing map (zero to zero, the rest to 1) does the same (`crush_mult`,
   `crush_idem`, `crush_loses`). The two witnesses also show neither reading gives the other.
26. **What they are together: the zero is a zero** (`zero_meets_iff`). On any set where the operation groups and has a
   zero e, the two readings together hold exactly when meeting a value with the untouched cell leaves it as it is,
   J(a, e) = a, the way a ∘ 0 = a. Rounds 1 to 3 used only J(e, e) = e, the record of two zeros is the zero. So the two
   new readings can be traded for one: the joint's zero acts as a zero, which is axiom 2's own zero read on a meeting
   in full rather than in part. That trade is a proposal, not a change; no axiom has changed.

**Round 13 (Dec 18): records are values, read from axiom 1.** Brennan, Dec 18, 12:13 CT, asked which axiom to try
to derive next: "7a, records are values". The axiom review (docs/axiom-review/README.md, item 4) had guessed that
7a is axiom 1 read on meetings. The test: read a meeting of two cells as axiom 1's combined pick of their collections,
and see how much of 7a comes out.

![Three panels: a meeting as a combined pick of 2 and 3 items on dial 2, giving 17; the empty cell leaving B alone with side picks and wiping it out with pairs alone; the seven corners of three cells, the same under either grouping](figures/combine.png)

*Left: cells A (two items) and B (three) meet on dial k = 2. The record lists A's items alone, B's alone (1b), and
each pair in one of two kinds (1c): 2 + 3 + 2·2·3 = 17 = 2 ∘₂ 3. Middle: the empty cell meets B. With the side picks
the record is B again (green); with pairs alone it is empty for every B (red). At k = 1 a record of pairs alone does
have a zero, but it is the one-point cell, not the empty one (grey). Right: three cells give seven corners, a pair
carrying k kinds and the triple k², whichever two meet first.*

27. **The reading.** A meeting of two cells is axiom 1's combined pick of their collections: one item of the first
   alone, one of the second alone, or one of each in one of k kinds (`CategoryTheory.TheseK`, the same type that
   counts the operation on page 7.1.5).
28. **The record is a value of the same kind.** A combined pick of two collections is itself a collection (1a), and its
   count is a ∘ₖ b (`SetsFromOperation.allTheseK_length`, page 7.1.5.1), a value on the same dial. So it can meet a
   third cell, which is what 7a asks.
29. **One zero, the empty cell** (`combine_empty_left`, `combine_empty_right`, `combine_zero_unique`, in section H of
   [Lean_4_4_29_32_1_3__OneJointZero.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_3__OneJointZero.lean)).
   Combining nothing with B gives B back, one to one, on either side. On counts there is no other zero: any z with
   z ∘ₖ b = b for every b is 0, since z = z ∘ₖ 0.
30. **Moving a cell's zero moves the record's** (`combine_groups`, `combine_meets_record_rules`). Regrouping the picks
   of three cells, ((A with B) with C) to (A with (B with C)), is one to one for every k: seven corners each side, and
   a triple's two kinds swap places. On counts this is the record rules of section E with the placement the value
   itself: J(e, e) = e, J(c ∘ a, b) = c ∘ J(a, b), J(a, d ∘ b) = d ∘ J(a, b). So section E's assumed rules hold for
   this reading, and the brackets part of axiom 7b comes free (the review's item 3 said the same from
   `CircleOp.circK_assoc`).
31. **Miss kept: pairs alone lose the zero** (`pairs_only_empty_absorbs`, `pairs_only_no_zero`). A record of the tagged
   pairs only, 1c without 1b, is empty as soon as one cell is: k·0·b = 0, so the empty cell wipes the record out
   instead of leaving it alone. The side picks are what make the empty cell the record's zero. The review's
   proposal said "there are only pairs"; read as a record of pairs only, that reading fails, and this bounds it.
32. **Miss kept, from round 1: the side-by-side pair** (`pair_two_zeros`, section C). Keeping the two cells as a pair
   (a, b), rather than one combined collection, keeps two zeros. So 7a needs the meeting to be one combined pick, not a
   pair of cells.
33. **The complex case** (Brennan, Dec 18, on a call: "Let's do the complex case first"). A complex value is a cell
   of two parts, x = x₁ + x₂ i. Give every item of a cell a part, and meet two such cells by the same combined pick.
   The record's parts are the corners: A's parts alone, B's parts alone, and each pair of parts in one of k kinds,
   the pairs counting x_p·y_q (`partedRecord`, section I of the Lean file).

![A 3 by 3 table: 1, k·y₁, k·y₂ across and 1, k·x₁, k·x₂ down; the corner is nothing picked, the top row B alone, the left column A alone, and the four inner squares the pairs k²·x_p·y_q](figures/combine_parts.png)

   *The record of two complex cells seen through the lift 1 + k·x. The grey square is "nothing picked", orange and
   blue are each cell alone, and purple is the pairs: the four products of axiom 7's record.*

34. **The record is the tensor product of the lifted cells** (`lifted_record_is_tensor`). Through the lift
   1 + k·x (a cell's slope), the record is exactly (1 + k·x) ⊗ (1 + k·y), entry by entry, along the split of the
   dial on sets (page 7.1.5, `optionTheseK`). Its pair corner is the four products x₁y₁, x₁y₂, x₂y₁, x₂y₂, the record
   that rounds 3 and 4 reached from the four rules (C120). Here it comes from axiom 1's pick instead. Round 5 already
   read a cell's values through its slope, so this is the same reading.
35. **One zero and grouping carry over** (`partedRecord_zero_left`, `partedRecord_groups`). The empty cell gives back
   the other cell's parts and nothing else, and three cells' records agree part by part under either grouping. Both
   hold over any commutative semiring, so signed and fraction parts too.
36. **Miss kept: not the same two parts.** The record of two complex cells is not a complex number. The product x·y is
   one fixed mix of the four products, and it loses pairs (`bilinear_factors`, `shared_loses`, round 3). So for
   complex cells, 7a's "same set" holds only as "same kind": the record is a cell with more parts, and the operation
   acts on it as on any cell. The pairs-alone miss (item 31) carries over: without the side parts, the empty cell
   wipes the record out.
37. **What is left assumed.** Everything 7a says follows once a meeting is axiom 1's combined pick, for cells of
   counts and for cells with parts (complex cells included), provided "same set" is read as "same kind". That
   reading is still a statement about meetings, so this is a reduction, not a full derivation: 7a's three parts
   become one line that uses only axiom 1's own pick. It is close to the old floor of 3.3.3.3.1, "built by the
   operation itself", but narrower: it names which build (the combined pick) and shows why the side picks matter.
   Signed parts lean on reading a negative count as an undo (core result 2.12); the identities themselves hold in
   any commutative semiring. 7b's other job (a record turns the way its cells do) and 7c are not touched.
38. **Side picks alone are not a third reading** (`sides_only_is_dial_zero`). Picking one item of either cell and
   never a pair is the combined pick with no kinds: TheseK Empty A B ≅ A ⊕ B, dial 0, where every slope is 1 and
   meeting two shifts adds them. So axiom 1's builds come down to the combined pick (one zero), pairs alone (none) and
   the kept pair (two), and one zero picks the combined pick.
39. **The draft move** (Dec 18, Brennan on a call: "I'm kind of interested to see how if we can move seven A to core
   result as opposed to being an axiom"). Read item 27 as the definition of a meeting, the same ∘ₖ that core result
   2.11's pull is built from, and 7a becomes core result 2.13 (docs/AXIOMS.md), each step with its picture above. What
   stays a reading is that nature's interactions are meetings in this sense, the theory's one-operation reading.
   Merged Dec 18 (Brennan, on a call: "I want to merge 7A into main"); claims row C146.

### Round 14: a record turns the way its cells do (axiom 7b, Dec 18)

Brennan, Dec 18, typed: "7b next". The axiom review (item 3) found that 7b does two jobs: brackets don't matter, and a
record turns the same way its cells do, the one thing conjugation breaks (section E). With a meeting defined as the
combined pick (core result 2.13), try both.

![Three panels: A and its pair corner A·y₁; A turned by i, and the pair corner turned the same quarter turn; B turned by i, and a conjugating placement that records conj(iB), turned the other way](figures/turns.png)

*Left: the record's corners that hold A's parts are A scaled by B's parts. Middle: turn A by i, and every one of
those corners turns by the same quarter turn. Right: a placement that conjugates B records the turn of B as −i.*

40. **Brackets don't matter** (`combine_groups`, `partedRecord_groups`, round 13). (A ∘ₖ B) ∘ₖ C and A ∘ₖ (B ∘ₖ C)
   have the same seven corners, part by part. *Picture:* the cube of round 13, the same whichever two meet first.
41. **A record turns the way its cells do** (`record_turns_with_cell`, section J of the Lean file). For a two-part
   cell turned by a + b·i, (x₁, x₂) ↦ (a·x₁ − b·x₂, b·x₁ + a·x₂), the record of the turned cell is the record of the
   unturned cells with the same turn applied to every corner holding that cell's parts:
   record(u·A, B) = (u ⊗ 1)·record(A, B). *Picture:* middle panel, rotate A and its corners rotate with it. The reason
   is one line: picking an item doesn't change it, so the record holds A's parts as they are.
42. **In round 5's terms the placement is the value itself.** Section G turns the record rules into J(a, b) = ρ(a)·ρ(b),
   with grouping the line ρ∘ρ = ρ (`rules_split`, `split_groups_iff`). The combined pick places each part as itself,
   ρ = id (section H, `combine_meets_record_rules`), so ρ∘ρ = ρ holds. *Picture:* placing a placed value changes
   nothing.
43. **Miss kept: a conjugating placement turns backwards** (`conj_placement_turns_backwards`; round 2's
   `conj_not_idem`). A record a·b̄ turns by −i when B turns by i: at the corner (real part of A, other part of B) the
   honest record reads 1 and the conjugating one −1, for A = B = 1. *Picture:* right panel. Conjugation changes the
   items it places, so it is not one of axiom 1's picks; the same holds for the fifth power z⁵/|z|⁴ and the tripling
   placement of rounds 2 and 5, which pass other rules but fail grouping.
44. **Found on the way: the record keeps each cell** (`partedRecord_keeps_left`, `partedRecord_keeps_right`). The side
   corners hold the cells themselves, so different cells leave different records. That is axiom 7c for the combined
   pick. Not folded into the axioms: 7c was not the ask.
45. **What is left.** 7b follows from 2.13's meeting with nothing new assumed, so it can be core result 2.14
   (docs/AXIOMS.md; merged Dec 18, Brennan: "Yes please merge 2.14 to main"). Its turning content now sits in what "pick" means:
   an item is picked as it is.

### Round 15: meetings lose nothing (axiom 7c, Dec 18)

Brennan, Dec 18, typed: "Try 7c". Axiom 7c says different values leave different marks in a meeting's record. Round 14
found the record keeps each cell (item 44); try the rest with a meeting defined as the combined pick (core result 2.13).

![Three panels: the corners of the record for cells 1, 1 and for both flipped, where the pair corner reads 1 both times but the side corners read 1 and −1; the pick's placement, the line ρ(a) = a, against the size map |a|, which sends −1 and 1 to the same mark; the count a ∘₁ b as lines in a for b = 1, 0, −0.5, −1, with slope 1 + b, flat at b = −1](figures/keeps.png)

*Left: the record of cells 1, 1 and of both flipped. The pair corner can't tell them apart; the side corners can.
Middle: the pick places a value as itself, one to one; the size map folds −1 onto 1. Right: the count, one number, is
a line in a with slope 1 + k·b, flat where k·b = −1.*

46. **The record keeps both cells** (`record_keeps_both`, section K of the Lean file). If two meetings leave the same
   record, they met the same two cells: record(x, y) = record(x′, y′) gives x = x′ and y = y′. *Picture:* the side
   corners are the cells as they are, so read them off. One line of proof, for any cells with parts on any commutative
   semiring, and global: no case is split off.
47. **The side corners see the flip** (`record_tells_flip`). Round 3's correction (`four_flip`, `adding_flip`) found that
   the four products a·b, the pair corner alone, give both cells and both flipped the same record, and that no reading
   which scales in each cell can do better. The pick's record is not such a reading: its side corners are linear in
   one cell, not in both, so for cells 1, 1 and −1, −1 the pair corner reads 1 both times and the side corner reads 1
   and −1. *Picture:* left panel. Through the lift, 1 + k·x and 1 − k·x differ, so the tensor of the lifted cells
   (`lifted_record_is_tensor`) keeps the pair that the bare tensor loses.
48. **In round 5's terms, the operation's zero gives it** (`combine_loses_nothing`). Section G says losing nothing is
   the placement being one to one, and `zero_meets_iff` says grouping and losing nothing together are one line, meeting
   the zero leaves a value alone. The pick's placement is the value itself (`combine_meets_record_rules`), and
   a ∘ₖ 0 = a (`circK_zero`), so both follow. *Picture:* middle panel, the line ρ(a) = a, which never sends two values
   to one mark.
49. **Miss kept: the size map groups and loses the sign** (`absr_passes_and_groups_but_loses`, round 5). Placing a
   value as its size passes every other rule and groups, but −1 and 1 leave the same mark. *Picture:* middle panel,
   dashed. It changes the items it places, so it is not one of axiom 1's picks.
50. **Bound kept: the count can lose a cell** (`count_absorbs_at_minus_inverse`, `count_loses_at_absorbing`). The
   record's count, a ∘ₖ b, is one number, and it forgets a where k·b = −1: there a ∘ₖ b = b for every a, the lift
   1 + k·b being 0. On dial 1, meeting −1 leaves −1 whether the other cell was 0 or 1. *Picture:* right panel, each b
   gives a line in a with slope 1 + k·b, flat at b = −1. 7c is about the record, which keeps the cells; reading the
   record as one number is a reading, and it can lose them.
51. **What is left.** 7c follows from 2.13's meeting with nothing new assumed, so it can be core result 2.15
   (docs/AXIOMS.md, draft on a branch, merge on Brennan's word). With 7a, 7b and 7c all core results, axiom 7 would
   have no part left: what stays a reading is 2.13's, that nature's interactions are meetings in this sense.

## What it means

Axiom 7's floor ("built by the operation itself") can be swapped for things already near the axioms: axiom 1's one
operation acting on every record, axiom 2's own zero applied to a meeting's record (one zero for the pair), the
operation's grouping applied to meetings, and a meeting keeping information (the theme of the whole project). Together
they give the joint as the operation, and the four-product record as the one every other adding record can be read from (not one that keeps the pair: flipping both cells gives the same record). Axiom 7 stays
flagged; no axiom has changed. Round 15 (Dec 18): the combined pick's record, with its side corners, does keep the pair; it is the bare
four-product record that can't.

Round 13 (Dec 18) reads 7a itself from axiom 1: if a meeting is axiom 1's combined pick of the cells' collections,
the record is a value of the same kind with the empty cell as its one zero, and it groups. For complex cells, seen
through the lift, the record is the tensor product of the cells, so the four-product record comes from axiom 1's
pick; it is a cell with more parts, not a complex number, so "same set" means same kind. A record of pairs alone
fails (its zero is gone), so the side picks carry 7a's zero. The reading that a meeting is that pick is what remains.

Round 5 bounds that swap. The two readings are independent of the rest and of each other, so neither can be dropped
as it stands; but together they are the single line J(a, e) = a, the meeting's zero acting as a zero, which is closer
to axiom 2 than either reading alone.

## Assumptions

- Section A: any sets with right identities. The reading: the pair's record has one zero, and moving a cell's zero by
  c moves it by c's place in the joint (ρ_A(c)).
- Section B: integers as the numbers, a two-entry joint record; the brute force mod 2 and 3 is checked only.
- Section D: Gaussian integers in Lean, with ρ written through N(z)·ρ(z) = z³; the survey of n = −5 to 5 and the
  figure are checked numerically only.
- Section E (round 2): any set with a right identity; the record is a value of the same kind as a cell's, one placement
  serves both slots, the joint of two zeros is the zero, meetings group, and the placement keeps information. The
  level-by-level step (n·n = n) for records with more entries is argued only; the n survey and the grain-12 escape are
  checked numerically only.
- Section F (round 3): two-part cells over the integers in Lean. Reading: every record is a value in one set with the
  one operation on it, a cell's value being a one-cell record. "Keeps the most information" is taken as keeping every
  difference that some reading which adds in each cell can see. Three cells and the spans are checked numerically.
- Round 4: two-part cells over any commutative ring in Lean (`Lean.Grind.CommRing`, which covers whole numbers and
  fractions). "Adds and scales in each cell" is required of each cell with the others held fixed. Cells with more
  than two parts are not covered. Check 6 runs the same statements on exact fractions for three and four cells.
- Round 5: the operation read through slopes, so a cell's values multiply (a commutative set with 1 for the general
  theorems; Gaussian fractions and whole numbers for the witnesses; Lean's 1/0 = 0 gives ρ(0) = 0). `zero_meets_iff`
  holds on any set whose operation groups and has a right zero. That z⁵/|z|⁴ keeps information is checked on 1089
  Gaussian fractions and argued from the roots of unity in Q(i), not in Lean; "passes sync" means only that it fixes i.

- Round 13: finite collections (lists or finite types) and counts in any commutative semiring for the count theorems.
  The reading: a meeting of two cells is axiom 1's combined pick of their collections. Cells with parts (complex
  values as two parts) use any commutative semiring for the counts; signed counts are read as undos (2.12), and
  "same set" is read as "same kind" (a cell with more parts). Choice-free.
- Rounds 14 and 15: the same reading. Round 14's turn is on two-part cells over any commutative ring; round 15's
  `record_keeps_both` is on any cells with parts over any commutative semiring, the absorbing value on any commutative
  ring, and the flip and the dial-1 example on whole numbers. Choice-free.

## Known vs new

- Known: a bilinear map out of two one-dimensional spaces is a·b times a fixed vector, and the tensor product is the
  home of bilinear maps (its universal property). The continuous characters of the circle are z ↦ z^n (Pontryagin
  duality), and z ↦ z³/|z|² is the standard non-additive multiplicative map of the complex numbers. The equivariance
  argument is round 6's (Cayley).
- Ours (reframing): reading the pair's record as one point with one zero (axiom 2), the Lean proof that it fixes the
  joint by the two placements and gives the product for number cells with no floor, and the bound that complex cells
  still need the turn placement to add, with the tripling placement as the witness; round 2's Lean proof that grouping and
  keeping information make the placement the value itself, and the grain-12 escape showing grouping alone isn't enough.
- Known for round 2: an idempotent injective map is the identity (standard); the idempotent endomorphisms of the circle's
  roots of unity are the projections onto prime-power parts (standard, via the profinite integers).
- Known for round 3: the tensor product's universal property (every bilinear map factors through it), and that the
  tensor product of commutative algebras is their coproduct; C ⊗_R C ≅ C × C. Ours: reaching C105's four-product record
  from keeping information, with the one-turn products as named losers.
- Known for round 4: the tensor product of n free modules of rank 2 is free of rank 2^n, with the products of basis
  vectors as basis, and multilinear maps factor through it (textbook multilinear algebra). Ours: the core-Lean proof
  for axiom 7's records, with no library, and the flip correction for three cells.
- Known for round 5: an idempotent one-to-one map is the identity; the multiplicative maps z ↦ z^n/|z|^(n−1) and the
  roots of unity of Q(i) (±1, ±i) are standard; the identity law for a binary operation is standard. Ours: splitting
  the one-zero rules into ρ(a)·ρ(b), the two independence witnesses for axiom 7's readings (the fifth power chosen to
  fix i), and `zero_meets_iff`, trading the two readings for the meeting's zero acting as a zero.

- Known for round 13: A + B + K×A×B is a symmetric monoidal product on finite sets with the empty set as unit (for
  k = 1 it is the coproduct-plus-product, `These` in Haskell); the product A×B alone has the one-point set as unit
  and the empty set as zero (absorbing). Ours (reframing): reading axiom 7a as this monoidal structure applied to
  meetings, with the tagged associator for every k, and the pairs-only record as the named miss. Known: the free
  module on a product of sets is the tensor product of the free modules (the symmetric monoidal structure on sets
  goes to the tensor product). Ours (reframing): the lifted combined-pick record as the tensor of lifted cells, giving
  axiom 7's four-product record from axiom 1's pick.
- Known for rounds 14 and 15: the tensor product is natural in each factor (a linear map on one factor acts as that map
  tensor the identity); the inclusions of a coproduct into it are one to one; in the monoid (R, ∘ₖ) the value −1/k is
  absorbing, the lift of 1 + k·x sending it to 0. Ours (reframing): reading 7b's turning and 7c's losing nothing as
  properties of axiom 1's pick, the side corners as what tells a pair from its flip, and the count's absorbing value as
  the bound between the record and its one-number reading.

## Checks

`python3 tools/run_checks.py` runs [checks.py](checks.py); saved output in [checks_output.txt](checks_output.txt).
Figures: [figure.py](figure.py), [figure_grouping.py](figure_grouping.py), [figure_records.py](figure_records.py),
[figure_many.py](figure_many.py), [figure_readings.py](figure_readings.py), [figure_combine.py](figure_combine.py), [figure_combine_parts.py](figure_combine_parts.py), [figure_turns.py](figure_turns.py), [figure_keeps.py](figure_keeps.py). Lean:
[Lean_4_4_29_32_1_3__OneJointZero.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_3__OneJointZero.lean),
[Lean_4_4_29_32_1_3__ManyCells.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_3__ManyCells.lean).

## Sources

- L. Pontryagin, *Topological Groups* (1939), for the characters of the circle.
- Any algebra text on tensor products (e.g. S. Lang, *Algebra*, ch. XVI).
- 3.3.3.3.1 (C108, C111), 4.4.29.32.1.2 (C119) and C105 in this repo.
