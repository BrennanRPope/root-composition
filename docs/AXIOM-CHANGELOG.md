# Axiom change log: every change to the axioms and the core results

A running list, newest first, of each change to the axioms or the core results: what changed, why, what it fixed and
what it broke or put at risk. Like commit messages, but for the theory's rules (Brennan, Dec 2, 2026: "now that versions
aren't every single change... I feel like we do need the finer granularity of a change log"; on the call, "I change the
rules and I kind of forget what rules I had... how they fixed certain things, and then I broke other things").

[AXIOMS.md](AXIOMS.md) says what the axioms and core results are now; this page says how they got there.
[CHANGELOG.md](../CHANGELOG.md) groups changes by release; axiom changes no longer raise the version by themselves. Since Dec 15, 2026 (Brennan: "Yes, work that way"): axiom changes go to main when they are ready, with no version change, and a release comes only when there is a result worth announcing, on Brennan's word.

**Adding an entry.** Every change to the axioms or the core results (added, widened, flagged, unflagged, retired,
swapped, renamed) gets an entry here in the same push as the change to AXIOMS.md, on top of the list. Fill in each line;
write "none known yet" rather than leaving one out. Times are UTC. Anything not confirmed from the repo is marked
*unconfirmed*. Results tested and not added are not entries: they live in AXIOMS.md sections 4 to 6.

---

### 2026-12-18 · reworded: core results 2.9 and 2.10 cite what axiom 7 became

- **What changed:** wording only. 2.9's heading and text, 2.10's heading and its entanglement corollary, and section 4's
  space-dimensions line said "flagged axiom 7" or "axioms 7a to 7c"; they now cite core results 2.11 and 2.13 to 2.15,
  noting that these were axioms 6 and 7 until Dec 18, 2026. No result, proof or status changed.
- **Why:** axiom 7 had no part left after 2.15 (entry below), so "flagged axiom 7" was stale. A README review found it;
  the cleanup falls under Brennan's standing rule (Dec 17, 2026: "anytime we see an inconsistency or an opportunity
  for centralization, I want to take it").
- **What it fixed:** the core results no longer cite an axiom that is gone.
- **What it broke or put at risk:** none known yet. Section 4's history bullet on the flagged readings and 2.10's dated
  history keep their old words, as history.
- **Pages and claims affected:** docs/AXIOMS.md (2.9, 2.10, section 4); no claims rows.
- **Commit:** this push (README rework branch), Dec 18, 2026.

### 2026-12-18 · moved: axiom 7c to the core results (2.15)

- **What changed:** axiom 7c, "meetings lose nothing", becomes core result 2.15, "Meetings lose nothing". With a meeting
  as core result 2.13 defines it (axiom 1's combined pick), the record keeps both cells (`record_keeps_both`, new),
  tells a pair from its flip (`record_tells_flip`, new), and in round 5's rules the operation's own zero gives a
  placement that loses nothing (`combine_loses_nothing`, new, from `zero_meets_iff`). The number 7c stays empty; axiom 7
  has no part left.
- **Why:** Brennan, Dec 18, 2026, 19:14 UTC, typed: "Try 7c", after 7b moved to 2.14. Round 14 had found the record
  keeps each cell (`partedRecord_keeps_left`, `partedRecord_keeps_right`), which is 7c for the pick.
- **What it fixed:** one fewer flagged axiom; with 2.13 to 2.15, everything axiom 7 said follows from one definition, a
  meeting is axiom 1's combined pick. It also answers round 3's Dec 5 correction (`four_flip`): the bare four-product
  record can't tell a pair from both flipped, but the pick's record can, through its side corners.
- **What it broke or put at risk:** 2.13 to 2.15 all rest on 2.13's reading of a meeting, so they stand or fall
  together, and that reading (nature's interactions are meetings in this sense) is now the one assumption where axiom 7
  was. 2.10's product now rests on 2b and 2.13 to 2.15. Bound kept: the record's count, one number, loses a cell at the
  absorbing value k·b = −1 (`count_absorbs_at_minus_inverse`, `count_loses_at_absorbing`), so results that read 7c on
  counts rather than records should be checked, *unconfirmed* whether any does. Claims row C148 added the same day
  (Brennan, typed: "Yes").
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7c bullet and the independence bullet, the opening
  summary, the assumptions line, section 4's flagged-readings line, new section 2.15); round 15 on page 4.4.29.32.1.3;
  K565, P0790, C148; claims that cite axiom 7c (C120 and its dependents) now mean 2.15.
- **Commit:** merged to main Dec 18, 2026, 19:20 UTC (Brennan, typed: "Yes" to "Should I merge core result 2.15 to main?").

### 2026-12-18 · moved: axiom 7b to the core results (2.14)

- **What changed:** axiom 7b, "meetings group", becomes core result 2.14, "Meetings group and turn with their cells".
  With a meeting as core result 2.13 defines it (axiom 1's combined pick), both of 7b's jobs are proved in Lean:
  brackets don't matter (`combine_groups`, `partedRecord_groups`) and a record turns the way its cells do
  (`record_turns_with_cell`, new). The number 7b stays empty; axiom 7 is now 7c alone.
- **Why:** Brennan, Dec 18, 2026, 18:53 UTC, typed: "7b next", after 7a moved to 2.13. The axiom review of Dec 18
  (item 3) had found 7b doing two jobs, brackets and turning.
- **What it fixed:** one fewer flagged axiom; 7b's turning content now sits in what "pick" means (an item is picked as
  it is), and conjugation, the fifth power and the tripling placement are ruled out because none of them is a pick.
- **What it broke or put at risk:** 2.14 rests on 2.13's definition of a meeting, so it stands or falls with that
  reading. 2.10's product now rests on 2b, 2.13, 2.14 and 7c. Found on the way, not folded in: the record keeps each
  cell (`partedRecord_keeps_left`, `partedRecord_keeps_right`), which is 7c for the combined pick; moving 7c waits on
  Brennan. Claims row C147 added the same day (Brennan, typed: "Yes").
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7b bullet, the opening summary, the assumptions line, new
  section 2.14); round 14 on page 4.4.29.32.1.3; K564, P0789, C147; claims that cite axiom 7b (C120 and its dependents) now
  mean 2.14.
- **Commit:** merged to main Dec 18, 2026, 19:00 UTC (Brennan, typed: "Excellent! Yes please merge 2.14 to main").

### 2026-12-18 · moved: axiom 7a to the core results (2.13)

- **What changed:** axiom 7a, "records are values", becomes core result 2.13, "Records are values: a meeting is the
  operation". A meeting of two cells is now defined as the operation acting on them, axiom 1's combined pick of their
  collections (1b side picks and 1c pair picks in k kinds), and everything 7a said is proved from that definition in
  Lean: the record has the operation's count, the empty cell is its one zero, and three meetings group. The number 7a
  stays empty; axiom 7 is now the chain 7b and 7c. One word changed: for cells with parts (complex cells) the record is
  "of the same kind" (a cell with more parts), not "in the same set". New Lean: `OneJointZero.sides_only_is_dial_zero`
  (side picks alone are the combined pick on dial 0); the rest was round 13, already on main.
- **Why:** Brennan, Dec 18, 2026, 18:13 UTC: "7a, records are values" (test deriving it); on a call, "Let's do the
  complex case first"; then "Go ahead and draft it"; and at 18:33 UTC, "I'm kind of interested to see how if we can
  move seven A to core result as opposed to being an axiom". His rules on axioms: as little assumed as possible, single
  purpose and composable.
- **What it fixed:** one fewer axiom, and the one assumption round 13 left ("a meeting is axiom 1's combined pick")
  becomes the definition of a meeting, the same ∘ₖ that 2.11's pull is built from, so meetings and pulls use one
  operation. The choice of build is not free: among axiom 1's builds tried, the combined pick is the one with one zero
  (pairs alone have none, the kept pair has two, sides alone are its dial 0 case).
- **What it broke or put at risk:** "same set" became "same kind" for complex cells: the record of two complex cells
  is not a complex number (round 3's `bilinear_factors`, `shared_loses`); results that read 7a as "in the same set"
  for complex values should be checked, *unconfirmed* whether any does beyond 2.10, which uses the four-product record
  and is unaffected. That nature's interactions are meetings in this sense stays a reading (the theory's one-operation
  reading), not a theorem. Signed parts lean on the undo (2.12). Claims row C146 added in a follow-up push the same day
  (Brennan, on a call, "Yes." to adding it).
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7a bullet, the opening summary, the assumptions line,
  new section 2.13); round 13 on page 4.4.29.32.1.3; docs/axiom-review/README.md (7a row); K563, P0787, P0788; claims
  that cite "axioms 7a to 7c" (C120 and its dependents) now mean 2.13 with 7b and 7c.
- **Commit:** merged to main as 91717f68 (Brennan, on a call: "I want to merge 7A into main"); claims row C146 after.

### 2026-12-18 · added: the undo as core result 2.12

- **What changed:** new core result 2.12, "The undo: the operation run backwards" (C145). An element that carries an
  undo has exactly one, on both sides; removing a known part is deterministic on every dial (the difference
  a ⊖ₖ b = a ∘ₖ b⁻); the wall has none; on whole numbers only 0 has an undo, yet the known-part answer
  (a − b)/(1 + k·b) is unique when it exists. No axiom changed, and nothing is renumbered.
- **Why:** Brennan, Dec 18, 2026, 17:52 UTC, in the main chat: "Make it a core result", to "Should I add the undo
  to the core results in the axioms page?". He had the undo in his first version of the theory and "had trouble
  figuring out the best way to do it" (Dec 18 call). Framed as built from ∘ₖ and its zero alone, so the theory is
  still one operation.
- **What it fixed:** the undo was written at least eight ways across the repo (the dial-1 circle inverse and
  subtraction with Lean's 1/0 = 0, a field on page 0.1.1, the grown helix's and motion's undos, the move
  `shrink_undo`, the whole-number undo of sets). It is now one result for every dial and number system, carried as a
  field, in core Lean, free of choice and of real numbers, with the dial-1 forms as its k = 1 case.
- **What it broke or put at risk:** none known yet. The older copies are grouped in the proof index, not deleted
  (deletes wait for Brennan's yes). Splitting a value with no part known still needs a choice everywhere except whole
  numbers on dials 0 to 2; that bound is kept, not fixed.
- **Pages and claims affected:** docs/AXIOMS.md (section 2's story note, new 2.12, the "what holds them up" table),
  C145 in docs/claims.csv, page 0.1.8.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-18 · moved: axiom 6 to the core results (2.11)

- **What changed:** axiom 6, "a pull is a meeting", is no longer an axiom. It becomes core result 2.11, "A pull is a
  meeting with the neighbours", proved from own zero (2b), locality read on records (3a) and counting by members (1b).
  Its number stays empty, as axiom 5's did; no other axiom is renumbered. C121's wording now names those three axioms
  in place of axiom 6.
- **Why:** Brennan, Dec 18, 2026, 17:06 UTC, on a call: "I think so at this point", to "Should axiom 6 move from the
  axioms to the core results?"; then, 17:11 UTC, on the draft's wording: "make sure it's formalized". Drafted on a
  branch as a formal statement (setting, hypotheses by axiom, an equation for every dial) with a plain gloss, for his
  yes; the one theorem stating it, `OwnZeroTick.pull_is_meeting_local_on`, was added in core Lean, free of choice. Merged on his word, 17:15 UTC: "Merge it" (typed in the task thread), with "Yes. The formal
  2.11 should replace Axiom 6 on main" said on the call.
- **What it fixed:** axiom 6 was the last physics axiom shown to follow from the others (rounds 8 to 12 of page
  4.4.29.32.1.4, all in core Lean and free of choice), so keeping it as an axiom assumed something already proved.
  Round 12 checked it on every dial k by one argument.
- **What it broke or put at risk:** the result now holds only as long as 3a's reading on records (the empty slot) and
  the reading that totals count a dial's steps, not its values, hold; on dial k ≠ 0, counting values makes the meeting
  signal (`dialMeet_noSignal_iff`). That steps are the right count is read from round 6's evenly spaced reading, not
  yet a theorem. Older pages that cite "axiom 6" now mean core result 2.11; *unconfirmed* whether any page treats axiom
  6 as an assumption it may drop.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's axiom 6 note, the assumptions line, 2.9, 2.10's
  corollary, new 2.11), C121 in docs/claims.csv, docs/PHYSICS-WITHOUT-TUNING.md, page 4.4.29.32.1.4.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-18 · widened reading: axiom 3a covers the empty slot

- **What changed:** axiom 3a (locality) is now read on records: what a point reads is its own record, so neither the
  frame a far cell was read in nor the far cell's values that share nothing with this point are inputs, and an empty
  slot reads nothing. The axiom's wording is unchanged; a note under it says so. Axiom 6's "What it rests on" now says
  no signalling is not a separate assumption.
- **Why:** Brennan, Dec 18, 2026, 15:28 UTC, in the task thread: "Read it into 3a", to "Should locality (axiom 3a)
  also cover "an empty slot reads nothing"?" (the other choices were naming it on its own, or not yet).
- **What it fixed:** rounds 10 and 11 of the own-zero-tick page derive no signalling for the pull and for the form of
  a reading from locality read on records and counting by members (axiom 1b), all but the empty slot, which steering
  can't see (a constant reading passes every steering and fails rule 2). With this reading nothing in axiom 6's proof
  assumes no signalling separately, so axiom 6 rests on 2b, 3a and 1b.
- **What it broke or put at risk:** none known yet. Locality now says a little more out loud (the far cell's size is
  not an input here); *unconfirmed* whether any page counts far values that share nothing with a point. Dial k is
  untested.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 3a note, axiom 6's "What it rests on"), page 4.4.29.32.1.4
  (round 11), docs/PHYSICS-WITHOUT-TUNING.md, docs/LEADS.md, docs/axiom-review/README.md. No claim row changed.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-18 · split: axiom 3 into 3a, locality, and 3b, agreement

- **What changed:** axiom 3 is now two parts. **3a, locality:** an update at a point reads only that point and its
  neighbours, and changes no other point. **3b, agreement:** each update moves a point's zero toward its neighbours'
  (the old wording, now saying only the direction). Axiom 6's entry now names 3a where it said "locality (the wall)".
  Nothing is added or loosened: the old axiom 3 already said an update moves toward the neighbours, so it read only
  them. No claim row changed; pages citing "axiom 3" mean the chain 3a to 3b.
- **Why:** Brennan, Dec 18, 2026, 14:56 UTC, spoken: "Yes.", to "I suggest starting with locality as its own piece,
  since axioms 3 and 6 both lean on it. Should I start there?", then "I just really feel like the concepts should be
  split up in those axioms, and so we can make them as simple as possible." It is the first step the axiom review of
  the same day proposed ([axiom-review](axiom-review/README.md)).
- **What it fixed:** axiom 3 did three jobs; it now does one per part (settling to exact agreement stays section 5's
  open question, not part of the axiom). Axiom 6's proof leaned on locality without an axiom naming it, and its page
  called it "the wall", which it is not (the wall is how fast effects travel; locality is what one update may touch).
- **What it broke or put at risk:** none known yet. Locality that also forbids changing a far point is a sharper
  statement than the old axiom 3 made out loud; *unconfirmed* whether any page relied on an update writing to a
  non-neighbour (none found in the axiom page or the own-zero-tick page).
- **Pages and claims affected:** docs/AXIOMS.md (axioms 2 and 3 heading, 3a, 3b, axiom 6's entry, the one-job table),
  docs/PHYSICS-WITHOUT-TUNING.md (one-job table), page 4.4.29.32.1.4 (rounds 7 and 9, Assumptions K), the Lean file's
  comments (`OwnZeroTick`), docs/axiom-review/README.md. No claim row changed.
- **Commit:** this push (the commit that adds this entry; on branch claude/project-thread-grdfdh until Brennan says
  to merge).

---

### 2026-12-18 · unflagged: axiom 6 (a pull is a meeting)

- **What changed:** axiom 6 is no longer flagged. Its last flagged piece, that the pull is built from meetings with the
  neighbours, is now proved in core Lean, whole numbers, free of choice: own zero and no signalling on the pair make
  the pull the frame's rest plus a meeting (`OwnZeroTick.pull_is_meeting`), and no signalling on the pair follows from
  no signalling through one shared record of the two neighbours and a far cell
  (`OwnZeroTick.steeredPairNoSignal_iff_pairNoSignal`, `pull_is_meeting_steered`). It stays listed as an axiom, since no
  signalling is not among the axioms. Claim C121 is reworded to say the meeting reading follows once no far reading may
  signal, and names the new Lean theorems.
- **Why:** Brennan, Dec 18, 2026, 14:48 UTC, spoken: "Yes, it should come off.", to "the last piece of axiom 6 is now
  proved, so the flag can come off. Should I take it off?" The proofs were his asks earlier that day ("Start on it",
  "Build that step first").
- **What it fixed:** axiom 6 no longer leans on a reading chosen so the known lattice wave comes out; the cubic pull and
  sine sync that passed every other rule are ruled out by a stated principle (`crossPull_steered_signals`).
- **What it broke or put at risk:** it rests on three starting points that are not axioms here: locality (a far reading
  touches only the far cell), axiom 2's own zero, and no signalling as a principle (not through C98). On dial k the
  argument is untested. Older rows and pages (C104, C144, some topic pages) still say "flagged axiom 6" and were kept
  as written; dated history keeps its wording.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 6's entry, axiom 3's text, the assumptions line, the flagged
  history), docs/claims.csv (C121), docs/PHYSICS-WITHOUT-TUNING.md, docs/LEADS.md, page 4.4.29.32.1.4 (header and round
  9), pages 0.4.4.5 and 0.4.4.5.1. Supporting claim K556 (proof index P0772) was added with the proof earlier that day.
- **Commit:** this push (the commit that adds this entry).

---

### 2026-12-18 · narrowed: axiom 6's flag (the three reading rules are proved)

- **What changed:** axiom 6 stays an axiom and stays flagged. The three reading rules its straight-line proof used come
  off the flag, now proved in core Lean, whole numbers, free of choice: each member of a collection is pulled by its
  own reading (`OwnZeroTick.sidePicks_member_by_member`, from totals adding over side picks, axiom 1b); a far reading
  along u leaves Φu (`far_update_is_contraction`, from records adding up and a far reading touching only the far
  cell); the displacement is an expected value (`readingNoSignal_iff_expectedValue`, from no signalling for the reading,
  through the parallelogram law). Still flagged: that the pull is built from meetings with the neighbours. No axiom was
  added or dropped, and no claim row changed.
- **Why:** Brennan, Dec 18, 2026, 05:48 UTC: "Take them off", to whether the three proved reading rules should come off
  axiom 6's flag. The proofs were his ask earlier that day ("Start it", to "Should I start deriving the three reading
  rules that axiom 6's proof still assumes?").
- **What it fixed:** the flag no longer lists assumptions that are now results; what stays flagged is the one reading
  that isn't derived.
- **What it broke or put at risk:** the rules rest on three smaller starting points that are not derived here: a
  reading here sees only the cell's mix (Σ v vᵀ), a far reading touches only the far cell (locality on unlinked
  records), and no signalling as a principle (still not through C98). None of these is a new axiom; they are named in
  the page's Assumptions section J. Dated history keeps its wording.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 6's entry, the flagged-readings history), docs/PHYSICS-WITHOUT-TUNING.md,
  docs/LEADS.md, page 4.4.29.32.1.4 (header and round 7). Supporting claims K553 and K554 (proof index P0769, P0770)
  were added on Dec 18 with the proofs; C121 is unchanged.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-18 · narrowed: axiom 6's flag (the straight-line pull is proved)

- **What changed:** axiom 6, *a pull is a meeting*, stays an axiom and stays flagged, but its flag is narrower. The
  pull's straight-line part is now listed as proved: a pull that lets no far reading send a signal is a straight line
  in the displacement, and linear with no pull at rest (`OwnZeroTick.noSignal_iff`, `noSignal_linear`), and one shared
  record of two cells, read far away in two frames, already forces it (`steeredNoSignal_iff_noSignal`). Still flagged:
  that the pull is built from meetings with the neighbours, and three standard reading rules the proof takes as given
  (a far reading along u leaves Φu; the displacement is an expected value; each member of a collection is pulled by its
  own reading). No axiom was added or dropped, and no claim row changed.
- **Why:** Brennan, Dec 17, 2026, 21:53 CT (Dec 18, 03:53 UTC), to "Should I narrow axiom 6's flag, so its
  straight-line pull is listed as proved?": "Narrow the flag". The proof was his ask on a call the same day ("Yes.", to
  "Should the proof that could clear axiom 6's flag get started?"), under his rule that physics axioms carry as little
  as they can (Dec 17: "Let's fix the physics models so they don't use axioms chosen so known physics comes out").
- **What it fixed:** the old flag said a cubic pull and sine sync pass every other rule, and that the flag would come
  off if agreement were shown linear in the differences. No signalling now rules both out, through a plain principle
  (nothing outruns the wall; Gisin 1990, Polchinski 1991) rather than a reading chosen to make the pull linear.
- **What it broke or put at risk:** the proof leans on three reading rules that are standard in quantum theory but not
  derived here, so the straight-line part is proved only with them; they are now listed under axiom 6's flag. The
  no-signal principle is taken as a principle, not from C98 (a far reading sends nothing), since C98 leans on axiom 6
  itself; a later page that used C98 for this step would be circular. Pages that say axiom 6's flag covers the pull's
  linearity, in dated history, keep their wording.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 6's entry, axiom 3's note, the flagged-readings history),
  docs/PHYSICS-WITHOUT-TUNING.md (ledger row and eighth step), docs/LEADS.md, page 4.4.29.32.1.4 (header and round 6).
  C121's row is unchanged: it says the meeting reading doesn't follow from the other axioms, which stays true.
- **Commit:** 1998ad99.

### 2026-12-17 · reworded: axioms 1b and 1c (one term each) and 2a (without "finitely many")

- **What changed:** wording only; no axiom was added, dropped or reflagged, and no result changed. Axiom 1b,
  *combining* ("two collections combine by picking one from the first, one from the second, or one from each"), is
  now 1b, *side picks*: a combined pick takes one from the first collection or one from the second. Axiom 1c, *kinds
  of pairing* ("a one-from-each pick comes in one of k kinds (k a whole number; k = 0 is no pairing at all)"), is now
  1c, *pair picks*: a combined pick may also take one from each, in one of k kinds. Axiom 2a lost "there are finitely
  many points"; it now reads "each point is linked to some others, its neighbours", and the points are finite because
  they are a collection (1a). The old wordings are kept on AXIOMS.md.
- **Why:** the math one-job-each audit found that 1b named the one-from-each pick that 1c then had to qualify (the
  k = 0 clause, a careful clause, his sign to split), and that 2a's "finitely many" repeated 1a. Brennan, Dec 17,
  2026, on the proposal: "Make both".
- **What it fixed:** each part of axiom 1 now gives one term of a + b + k·a·b (1b alone is plain adding, 1c the cross
  term), matching the Lean count (`SetsFromOperation.TheseK`: two side constructors and one tagged pair), and k = 0
  needs no clause. Finiteness is stated once, in 1a.
- **What it broke or put at risk:** none known yet. The count theorems (`allTheseK_length`, `allTheseK_complete`,
  `allTheseK_nodup`) are unchanged. Pages that quoted "finitely many points" from 2a (the ruler check, C80, and the
  smooth-soup knots, C110, both read as grid limits) keep their meaning, since finiteness now comes from 1a; the
  smooth-soup page and the grid file's note were updated. Pages that say "1b combining" or "1c kinds of pairing" in
  dated history keep those names.
- **Pages and claims affected:** docs/AXIOMS.md (sections 1 and 2, the one-job-each table and the proposal, now
  marked made), its two pictures (axiom2_frames.png, one_job_each_math.png), page 7.1.5.1 and its Lean note, page
  4.4.29.37, the note in `Lean_4_4_29_30__SlideFairGrid.lean`. No claim row changes.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-17 · split: core result 2.3 (number systems, C115) is derived; its physics reading is C144

- **What changed:** no axiom was added, dropped or reflagged. Core result 2.3 (C115, "the problem's moves pick the
  number system") was split in two. The math result keeps its id and is now labelled derived from axiom 1's three
  parts: its claim row depends on C02 and C07 only, and the join's four maps are witnesses. The physics reading, the
  join's −1 slice as a cell's mass turn (with the +1 slices as speed flips and their square-zero sum as a light ray),
  is a new position row, C144, *Number systems in physics*, listed in AXIOMS.md as a corollary under 2.3. Its five
  physics supports moved there from C115: flagged axiom 6, the hand-written join of 4.4.20.1, C10, C33 and C114. In
  Lean, `LeaningHelix.Zigzag.space_wave` moved (same name and statement) to the new file
  `Lean_4_4_20_1__MassReading.lean`, which imports 0.4.4.1 and proves it in three named steps (`speed_twice`,
  `speed_mass_anticommute` and the math result's `NumberJobs.complex_in_join`), so the physics side depends on the
  math side.
- **Why:** Brennan, Dec 17, 2026, on the math one-job-each audit: "What would be your suggestion? It seems we may need
  to split apart some things to avoid the party derived label", then "Split it"; then "Can we make sure we are
  depending on the math side in the physics work?" and, on the name, "I'll leave the name of the physics side up to
  you".
- **What it fixed:** 2.3 no longer carries "partly derived" only because a math proof and a physics reading shared one
  entry; its count of supports drops from 8 listed to the 3 the proof uses. The −m² in the wave rule is now visibly the
  math result's −1 in Lean.
- **What it broke or put at risk:** none known yet. C144 is a position, so no theorem row may use it; C121 and C122
  still list C115, which they use only for its math (the two-part value rule), so they were left as they are
  (*unconfirmed* that no wording on their pages leans on the reading). Anything that cited "2.3 is partly derived" now
  reads the old label.
- **Pages and claims affected:** C115, C144 (new); AXIOMS.md (2.3 and the one-job-each section, figure
  `axioms/one_job_each_math.png`); pages 0.4.4.1 and 4.4.20.1; lean-library `Lean_4_4_20_1__LeaningHelix.lean` and the
  new `Lean_4_4_20_1__MassReading.lean`.
- **Commit:** the commit that adds this entry, on main.

---

### 2026-12-17 · cited: core result C121 now uses C119's proof for its rest step

- **What changed:** no axiom or core result was added, dropped or reflagged. C121's rest step,
  `OwnZeroTick.tick_from_rest`, had exactly the same Lean statement as C119's `NoSharedZero.rezero_is_mult`, so its
  proof was removed and C121 now cites `NoSharedZero.rezero_is_mult` (claims.csv, AXIOMS.md, page
  4.4.29.32.1.4 and the Reality Check entry). The own-zero tick file imports the no-shared-zero file for it.
- **Why:** Brennan, Dec 14, 2026: "I don't want to have two different ways to prove the same thing"; Dec 17: "Fix
  everything" (the new linters' identical-statement warnings), then "Keep pushing on all open threads". This was the
  last of the 136 flagged groups.
- **What it fixed:** the identical-statement linter reports no groups; one proof per fact holds across the core library.
- **What it broke or put at risk:** none known yet. C121 now depends on the file behind C119, which it already leaned on
  in words ("round 6's theorem again, one level up"). The old name is gone, not aliased.
- **Pages and claims affected:** C121 (C119 unchanged); AXIOMS.md; page 4.4.29.32.1.4.
- **Commit:** the commit that adds this entry, on main.

---

### 2026-12-16 · narrowed in wording: core result C03 holds wherever k can be divided by

- **What changed:** wording only; no axiom or core result was added, dropped or reflagged. C03 (section 2.1, "one
  curved dial and one flat one, up to scale") now says the rescaling k·(a ∘ₖ b) = (k·a) ∘₁ (k·b) makes every nonzero
  dial the same up to units *wherever k can be divided by*, and that over whole numbers it can't be undone: there
  splitting into unsplittable pieces is unique only on dials 0, 1 and 2 (new page 7.4.5, Lean
  `WholeNumberDial.every_irreducible_is_prime_on_dial_iff_le_two`, added to C03's Lean column). The same condition
  was added to README's scope line and its "Said plainly" paragraph.
- **Why:** Brennan, Dec 16, 2026: "Start on item 1", the first recommendation of the generalist review that morning
  (a whole-number dial page and Lean file); the review's point was that the old sentence holds only where k is
  invertible. The C03 and README wording came with that item in the coordinator's brief.
- **What it fixed:** C03 no longer reads as true over the whole numbers, where it isn't (dial 4 has Hilbert's
  441 = 9·49 = 21·21 and dial 1 has unique factorisation).
- **What it broke or put at risk:** none known yet. The Lean behind C03 is unchanged; the new file adds theorems and
  changes none. Pages that say "every dial is the same up to units" without the condition may still exist
  (not swept).
- **Pages and claims affected:** C03; README.md; AXIOMS.md 2.1; new page 7.4.5.
- **Commit:** on branch `claude/project-thread-kztt7d` (the commit that adds page 7.4.5).

---

### 2026-12-16 · corrected: core result 2.10 is partly derived, not derived

- **What changed:** wording only; no axiom or core result was added, dropped or reflagged. Core result 2.10 (two cells
  combine as the tensor product, C120) now reads "partly derived: it follows from axioms 2b and 7a to 7c, two of which
  (7b, 7c) are flagged readings". The Dec 15 entry below had made it "derived from the axioms, two of which (7b, 7c)
  are flagged readings", which contradicts the definition the README uses (derived means no flagged axiom or unproven
  piece in the chain). Also reworded: the half-turn lines in sections 2 and 3 (when a value's lift squares to −1, two
  steps give −1 and four give 1, the sign pattern of a spin-½ half turn; reading it as spin is our interpretation) and
  the Penrose spin-network line (the lift supplies the 2j+1 weights; the coefficients are the standard Racah ones).
- **Why:** Brennan, Dec 15 to 16, 2026: "I just wanna make sure we're not over claiming anything", then "Fix all 51"
  (the Dec 15 review's overclaim list, items 2, 8 and 33).
- **What it fixed:** one definition of "derived" across the README and AXIOMS.md.
- **What it broke or put at risk:** none known yet. The Lean is unchanged.
- **Pages and claims affected:** docs/AXIOMS.md sections 2.10 and 3; README.md; C120's row already states the
  axioms it rests on.
- **Commit:** this push.

### 2026-12-15 14:25 · corrected: wording left out of date by the axiom 6 and 7 split

- **What changed:** wording only; no axiom or core result was added, dropped or reflagged. (1) Two cells combine as a
  product (C120, core result 2.10) holds in Lean for any number of cells since Dec 8 (`ManyCells.multi_is_mix`); the
  split's "three or more cells, not yet in Lean" and 2.10's "for two cells" and "partly derived" were out of date, and
  2.10 now reads as derived from axioms 2b and 7a to 7c. (2) The tick result (C121) is from 2b, **2c** and 6: its proof
  moves a frame's rest, which is its state of motion (`OwnZeroTick.tick_from_rest`); the split had said 2b and 6. (3)
  "Pages that cite axiom 6 keep their meaning" was false: before Dec 15 "axiom 6" meant turns are multiplications (now
  C119 and C121), since Dec 15 it means only "a pull is a meeting". AXIOMS.md now says so, and the claim sentences of
  C82, C104, C112, C119, C120 and C121 name the old rule as "old axiom 6" or "old axiom 7". (4) AXIOMS.md section 4's
  entry for axioms 6 and 7 now names the three flagged readings (6, 7b, 7c). The picture axiom67_parts.png shows 2c on
  the tick and 2b and 7a under "meeting nothing changes nothing".
- **Why:** Brennan, Dec 15, on a call: "is there anything that we've done so far that is not correct now that we have
  the axioms written the way we do?"; a read-only check found these five, and he said "You can just put those fixes
  right on main."
- **What it fixed:** the axiom list no longer understates what is proved (any number of cells) or under-credits the
  tick (2c), and older pages' "axiom 6" can't be read as proving that a pull is a meeting.
- **What it broke or put at risk:** none known. About 30 older pages still say "axiom 6" in the old sense; they are
  dated and kept as written, with AXIOMS.md's note saying how to read them.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's axioms 6 and 7, 2.10, section 4), docs/claims.csv (C82,
  C104, C112, C119, C120, C121), docs/axioms/axiom67_parts.py and .png.
- **Commit:** this push (no version change).

### 2026-12-15 13:40 · split (accepted 13:41): axioms 6 and 7 become four single-purpose parts

- **What changed:** axiom 6 keeps only the reading it was still flagged for: **6, a pull is a meeting** (the pull on a
  cell is that cell meeting its neighbours). Axiom 7 becomes a chain of three: **7a, records are values** (a meeting's
  record is a value the operation acts on, in the same set as a cell's), **7b, meetings group** and **7c, meetings
  lose nothing** (different values leave different marks). What the old wording stated but is proved moves out of the
  axioms to the core results it already was: turns are multiplications (C119, from 2b), a frame's tick is one of them
  (C121, from 2b and 6), two cells combine as a product (C120, from 2b and 7a to 7c), values have fraction parts
  (axiom 1's counts). *Status: accepted and on main, with no version change (his Dec 15 release rule); v0.13.0 waits
  for a result worth announcing ("I don't want to release 13 until we have done something important").*
- **Why:** Brennan, Dec 14, 2026, on a call: "for all axioms, I want them to be single responsibility and
  composable"; for axiom 7, "if we ... have to loosen axiom seven ... we probably need to split it up into smaller,
  more simple axioms." Dec 15: "We should draft axioms 6 and 7". The draft first merged 7b and 7c into one line,
  meeting nothing changes nothing (J(a, e) = a, `OneJointZero.zero_meets_iff`). Asked which to keep, he answered:
  "Think of axioms and single responsibility functions. We don't want to duplicate. Each should be single
  responsibility and composable." Grouping and losing nothing are independent (Lean), so each is one job, and the one
  line does both and only means them given 7a's one-zero rules; it stays as their corollary.
- **Fixed:** the axioms now state only what is assumed: four short parts in place of two long entries that each mixed
  a proved rule with an unproved one, and each result can cite only the parts it uses.
- **Broke or put at risk:** none known yet. Each result the old wording gave still follows from the named parts
  (C82, C98, C113, C119, C120, C121). Three or more cells in a product stay checked by numbers only, not Lean, as
  before. No Lean change.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axioms 6 and 7, the opening "Words" list, Assumptions);
  docs/axioms/axiom67_parts.png and .py; CLAUDE.md (axiom 7 as a chain). No claim rows changed.
- **Commit:** 8cb1faf0 and later commits on branch claude/project-thread-0srs42, merged to main Dec 15, 2026.

---

### 2026-12-14 21:50 · split (accepted Dec 15, 13:03): axioms 2 and 3 become four single-purpose parts

- **What changed:** axiom 2, local frames, is split into a chain of three parts: 2a points and neighbours (there are
  finitely many points, each linked to its neighbours), 2b own zero (each point reads against its own zero, a turn and a
  size together, with no shared zero) and 2c own motion (a point's zero covers its state of motion, so no point can tell
  it is moving). Axiom 3, agreement, keeps its one job, worded on updates: each update moves a point's zero toward its
  neighbours'. 2a is new in words; "finitely many" is new. *Status: accepted. Brennan reviewed it on a branch and
  said "Merge it" (Dec 15, 2026, 13:03), released as v0.12.0.*
- **Why:** Brennan, Dec 14, 2026, on a call: "for all axioms, I want them to be single responsibility and composable",
  and "what we need to do is break them up into multiple simpler axioms".
- **Fixed:** results can name exactly the part they rest on: axiom 6's turns (C119) use only 2b, the speed ruler (C122)
  only 2c. The points and their neighbours, which every sync result used, are now stated.
- **Broke or put at risk:** "finitely many points" rules out an infinite set of points as a starting assumption; results
  on smooth or infinite space read as limits of finite ones (as fractions already are for real numbers, C123). *Checked
  Dec 14, 2026* (Brennan: "Check it first"), on the pages that cite axioms 2 and 3 and the physics pages on space,
  without changing any page: two results take a continuum of points as given. **C80** (4.4.29.30, the ruler check:
  sync fair to sliding points smoothly gives Einstein's equation by Lovelock's theorem) needs a smooth 4D manifold;
  under 2a it becomes a limit statement that waits on an open problem in discrete gravity (does a finite net's sync
  cost converge to a relabelling-fair one?), which C81 (4.4.29.31) already names as its one unproven piece. **C110**
  (4.4.29.37, knots in a smooth soup, already a forced fit) defines the soup as a field with no grid and uses Derrick's
  scaling, which exists only on a continuum; on a grid the grain itself holds a knot's size. Its numbers come from a
  finite grid, so it restates as a grid-spacing-to-zero limit with a check that the knot size converges. Restatable
  with little work, since finite grids already back them: the 1/r pull and tides (4.4.29.18), the light and Mercury
  numbers in C69 (4.4.29.21), Saint-Venant on 4.4.29.20, Schur's theorem in C13 (4.2.2, needs a discrete curvature
  version), C95's "any share of syncing threads" (the break scale grows as the share falls), the critical point in
  C84 and C90 (the agreement length is capped at the net's size), and Lean on ℤ-indexed rows (`LeaningHelix`,
  `OwnZeroTick.magic_step`), which are local rules that hold on a large enough ring. Already finite or already a
  limit: the particle, knock-out, wave and mass results on periodic nets (C75, C78, C99, C100, C101, C103, C86, C89,
  C91, C93, C113, C70) and the Dirac steps (C132, C133), which 2a supports. "Fails for infinite cells" in C108 means
  infinite-dimensional cell records, not infinitely many points; 2a keeps the joint of all cells finite. One caveat:
  4.4.29.14's kept turns use a held edge; on a closed finite net the total winding is zero.
  The form of the pull and exact agreement stay open, as before. No Lean change. **Kept, Dec 15, 2026 07:28**
  (Brennan, typed, after the check: "Keep finitely many"): 2a keeps "finitely many points"; C80 and C110 now carry
  that reading in their importance-hinges notes.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axioms 2 and 3, the opening "Words" list, Assumptions);
  docs/axioms/axiom2_frames.png and .py; CLAUDE.md (his rule); claims C80 and C110 (importance-hinges notes only, no
  label or score change).
- **Commit:** 0c055f8b, 47bc7796 and 22c9f59e (branch), merged to main in the v0.12.0 push on Dec 15, 2026.

---

### 2026-12-14 21:10 · split (accepted 21:15): axiom 1 becomes three single-purpose parts on counts

- **What changed:** axiom 1, the operation, is split into a chain of three parts: 1a collections (things come in finite
  collections, counted by whole numbers), 1b combining (pick one from the first, one from the second, or one from
  each) and 1c kinds of pairing (a one-from-each pick comes in one of k kinds). a ∘ₖ b = a + b + k·ab and the lift are
  now results of counting, not assumptions. "The operation" stays the name of the whole chain, so citations of axiom 1
  keep their meaning. Signed numbers, fractions, fractional and negative dials and the other levels are built, not
  assumed in axiom 1. Reviewed on branch claude/project-thread-0srs42 and accepted: Brennan, Dec 14,
  2026, 21:15 (typed), "Merge it", after "this all looks good" on the call. A minor version, v0.11.0.
- **Why:** Brennan, Dec 14, 2026, on a call: "what I want in the axioms in general is to have as little assumed as
  possible and I'd like them to be based on our finite ... work ... as opposed to anything that requires continuous
  numbers"; "I want single purpose axioms just like single purpose functions ... that can be composed with other
  axioms"; a chain "that's often used, and you can easily see the links of that chain ... I think it's okay"; then
  "The axioms one should be broken up into its understandable, simple three components", and "I want to review it"; on review, "this all looks good", then "Merge it".
- **Fixed:** axiom 1 no longer assumes adding and multiplying on every level of number at once; it assumes only finite
  collections and picks. The count was already proved in core Lean on lists (`SetsFromOperation.allTheseK_length`,
  `allTheseK_complete`, `allTheseK_nodup`, `unitsIso`, `product_is_dial_gap`).
- **Broke or put at risk:** the bridge from counts to fractions (`circK_natCast_int`, `circK_intCast_rat`,
  `fraction_dial_is_count`) is built in core Lean (Brennan's Mac, Dec 14, 2026, commit ef1a37c2). Negative dials
  rest on unions in a universe, which are in the Mathlib build, not core Lean. A complex dial (k = i, C61) is not a
  count; it comes in through the built levels (C115), as complex values do. Nothing else known yet.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axiom 1, the opening "Words" list, Assumptions, Levels);
  docs/axioms/axiom1_picks.png and .py; topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation (Lean
  section 6); CLAUDE.md (his rule for axioms). No claim rows changed.
- **Commit:** edfd3a7e (draft), ef1a37c2 (Lean build), merged to main in the v0.11.0 push.

---

### 2026-12-13 07:10 · reworded: which positive Δ gives the split plane (2.3)

- **What changed:** core result 2.3 (C115) now says that a move u² = p·u + q gives the split plane only when Δ = p² + 4q
  is the square of a non-zero fraction; a positive Δ that is not a square gives a field with no wall (ℚ(√Δ)), and over
  the reals the two merge into the split plane, its wall reached only as a limit. Nothing added, widened, flagged,
  unflagged, retired or swapped.
- **Why:** Brennan, Dec 13, 2026: "Reword it", on the proposal from the number recipe page (0.4.4.3), which reached main
  the same night. Since Dec 8 (C123) axioms 6 and 7 read over fractions, and over fractions "Δ positive" alone does not
  give zero divisors.
- **Fixed:** 2.3 is now exact on fractions: two non-zero values multiply to zero exactly when Δ is a square
  (`NumberRecipe.wall_iff`); u² = 2 has none (`root2_no_wall`), and Pell values miss its cone by 1/y² (`pell_gap`); C127.
- **Broke or put at risk:** none known yet. No proof or label moved. Pages that read "positive Δ means a light wall" on
  real values still hold there; on fractions they need "a square Δ".
- **Pages and claims affected:** docs/AXIOMS.md 2.3; topics/0__trunk/0_4_4__operation-at-levels/0_4_4_3__number-recipe
  (page note, proposal_2_3.md marked adopted). Claims C115 (already said "split: perfect squares"), C127. No claim rows
  changed.
- **Commit:** this push.

---

### 2026-12-08 21:55 · wording only: order is a choice

- **What changed:** no axiom or core result was added, widened, flagged, unflagged, retired or swapped. Heading 2.2 now
  opens with one framing line: one centre, order doesn't matter; different centres, order matters; both are settings of
  the same operation. The README gained a short Scope section saying the same.
- **Why:** Brennan, Dec 8, 2026, on a call: "order is a choice"; on the change, "If that helps the review process see
  that those are connected"; and "I just wanna make sure the scope is clearly represented in the repo."
- **Fixed:** both reviews read the Lee–Yang result as unrelated to the operation; the framing shows where it sits (the
  one-centre setting) without claiming the operation proves it.
- **Broke or put at risk:** none known yet. No proof, check or label moved.
- **Pages and claims affected:** README.md, docs/AXIOMS.md 2.2, topics/2__shapes/2_2_5__shape-dial-survey (N3),
  docs/INTUITIONS.md. No claim rows changed.
- **Commit:** this push.

---

### 2026-12-08 21:40 · wording only: what the core results rest on, said plainly

- **What changed:** no axiom or core result was added, widened, flagged, unflagged, retired or swapped. Three core
  result descriptions were reworded so each says only what the repo backs: 2.8 (space stretches as much as clocks slow)
  now says the relabelling-fair cost is general relativity's own defining assumption, so its numbers are expected;
  2.9 and axiom 7's note in section 1 (values are complex) say Lean proves the ingredients and the step from the axioms
  is argued on the page; 2.10's entanglement corollary and section 5's entanglement entry say axiom 7 is the tensor
  product, ordinary quantum theory's source of entanglement. Section 2's opening says what "Lean" means for a core result.
- **Why:** Brennan, Dec 8, 2026, on a call, of three independent reviews of the repo: "I do need to take these as
  things that are reviewed as findings and we need to fix them. So let's work on that. That's the top priority now."
- **Fixed:** overclaims the reviews named: "nothing tuned" for light bending and Mercury, "the axioms pick complex
  values" read as one Lean theorem, and entanglement read as explained rather than sorted.
- **Broke or put at risk:** none known yet. No proof, check or label moved.
- **Pages and claims affected:** AXIOMS.md sections 1, 2, 2.8, 2.9, 2.10, 5; C69, C80, C82, C98 (claim sentences reworded
  the same way); README.
- **Commit:** this push on branch `claude/project-thread-8m5idg` (hash *unconfirmed* at the time of writing).

---

### 2026-12-08 08:40 · biquaternions and vectors join the number-systems core result

- **What changed:** core result 2.3 (C115) widened: the built join holds the biquaternions (the quaternions with
  space's central quarter turn) and vectors (two vectors multiply to their dot product plus their wedge), both proved
  in Lean from the join. Two new bounds sit under it in Limits: doubling and where it stops (C124) and the operation's
  Jordan form ending at the Albert algebra (C125). The levels line in section 2 now says why octonions keep only
  grouping two at a time. No axiom changed.
- **Why:** Brennan, Dec 8, 2026, in the main chat: "Also, what about biquaternions and vectors?", then "Add both",
  answering whether to add biquaternions to the number-systems core result and prove vectors in Lean. The doubling
  work came from "Octonions should fit" and "Try the doubling"; the Jordan test from "Add the Jordan test"; the
  sedenion test from "I'm really interested in seeing how sedenions might help our theory".
- **Fixed:** vectors had no number-system entry and their product (C23) was only checked; it is now proved. C116 now
  has its reason: a doubled level groups only if the level below commutes, and quaternions don't.
- **Broke or put at risk:** none known yet. The join is still partly derived (flagged axiom 6's reading and a
  hand-written join), so the biquaternions and vectors are partly derived too. Octonions are still not cell values:
  that would need axiom 7 to ask only meetings of two to group, which waits for Brennan's yes.
- **Pages and claims:** AXIOMS.md (section 2 levels line, 2.3, Limits), 0.4.4.1, 0.4.4.2 (new); C115 (widened),
  C124 and C125 (new).
- **Commit:** 4f2f25d (on main with merge 6eee6db).

### 2026-12-08 07:53 · axioms 6 and 7 move from real numbers to fractions

- **What changed:** axiom 6's values are now complex numbers with fraction parts, and axiom 7's product is the tensor
  product taken over fractions, not over the real numbers. Statements about real numbers, smooth turns and
  exponentials are read as limits of fraction ones, with the gap bounded. The assumptions line and the list of levels
  say the same. Both flags stay where they were (axiom 6 for its tick, axiom 7 for its last two rules and three or
  more cells). Section 2.10 (C108) gets a note that its one smoothness step is no longer needed.
- **Why:** Brennan, Dec 8, 2026, 07:53, in the main chat: "Switch them", answering "Should axioms 6 and 7 switch to
  fractions?", after "Let's correct the smoothness assumption next" (06:57) and his words of Dec 4: "I think space is
  grainy underneath, so we definitely don't wanna assume that it's smooth".
- **Fixed:** no axiom assumes a continuum. The Lean library already used only whole numbers and fractions, so the
  axioms now match what is proved. Relativity holds exactly on fractions: turns and changes of moving frame close, and
  exact ones come within 2/N of every speed (C123, Lean).
- **Broke or put at risk:** C72's "exactly 2√2" becomes a limit: fraction settings close on 2√2 and never reach it
  (its Lean `half_turn_reaches` stays true but needs a fraction with 2s² = 1, which doesn't exist). An eighth of a
  turn and half light speed are never exact. Exponentials and Fourier integrals (C40, C61, C69, C70, C80, C109) become
  limits of exact finite products and sums, not redone in Lean. C108's round-4 step "no tear at the wall" drops out
  (it was already replaced on Dec 3 and Dec 5). Whether the universe is finite at the bottom is not settled by this:
  a fixed finite grid, unlike fractions, loses exact changes of frame (0.9, check 6).
- **Pages and claims:** AXIOMS.md (axioms 6 and 7, the assumptions line, the levels list, section 2.10), 0.9,
  3.3.3; C72, C108, C123 (new).
- **Commit:** 8d5c9a59.

### 2026-12-07 21:17 · core result 2.9 (complex values, C82) moves from checked to Lean

- **What changed:** the rung exclusions behind core result 2.9 are now proved in Lean with fraction parts
  (`WhyComplex.rungs_picked`): a real cell has no quarter turn, two quaternion cells can't share one, two complex cells
  can, and two real cells hide a joint record no local read sees. C82 moves to a theorem row. The wording of the result
  and of every axiom is unchanged; no flag moved.
- **Why:** Brennan, Dec 7, 2026, on a call: "I'd like to do both ... let's just go ahead and go with any recommended
  work next".
- **Fixed:** core result 2.9 no longer rests only on numerical checks for its exclusions.
- **Broke or put at risk:** none known yet. The 16-of-16 count for complex cells and sync's single turn are still
  checked only, and the result still rests on flagged axioms 6 and 7. (Entry added Dec 8 in the pre-release check; the
  change itself shipped without one.)
- **Pages and claims:** AXIOMS.md (heading 2.9, section 1 note), 4.4.29.32; C82.
- **Commit:** c33b85c3.

### 2026-12-06 06:20 · axiom 2 widened: a frame's own zero covers its motion; the speed ruler becomes a core result

- **What changed:** axiom 2's own zero now covers a frame's state of motion, as it already covered its zero of turn
  and its unit of size (C119) and its rest (C121): a frame's clock and ruler readings of a step are one two-part value,
  and a change to a moving frame is a turn that can't tell which frame it starts from. The speed ruler (C122) is now a
  core result under heading 2.6, and C122 moves from a position to a theorem row. No flag was added.
- **Why:** Brennan, Dec 6, 2026, 06:20, in the main chat: "Yes, widen axiom 2", answering "Should axiom 2 cover a
  frame's motion?" after the speed ruler was proved from that one reading (his "Start it", Dec 6).
- **Fixed:** the ruler of heading 2.6 ("read the lift as the Doppler factor squared") was a choice and is now a
  theorem: speed is ruler part over clock part, speeds chain as (v + w + p·v·w)/(1 + q·v·w), the walls are speeds every
  frame shares, the old ruler is the ratio of the walls' stretches, and with no time direction (C27) a moving clock runs
  at r² = 1 − v²/c². Only c is observed. Reality Check's L1 and L5 count as derived, the first targets met (2 of 69).
- **Broke or put at risk:** it is the relativity principle taken as part of axiom 2, not derived from the other
  axioms; anything that finds a preferred frame would break it. It covers one line only: boosts in different
  directions (L3) and boosted histories (L2) are not built. Speed is defined as ruler part over clock part, and p = 0
  is a clock-setting convention. *Originally from* Ignatowski (1910) and Lévy-Leblond (1976).
- **Pages and claims:** AXIOMS.md (axiom 2 entry, assumptions line, heading 2.6, section 5 question removed),
  docs/axioms pictures, 4.1.5 (status S), lean-library/RootCompositionRealityCheck.lean (L1, L5 met); C122.
- **Commit:** 14faeaf0.

### 2026-12-05 03:10 · axiom 6's tick part rests on "a pull is a meeting"

- **What changed:** the tick part of axiom 6 (a frame's tick is one of its turns), its one flagged part, no longer
  rests on "a frame's last two entries are one two-part value". It rests on one reading: a pull on a cell is that cell
  meeting its neighbours. The rule is unchanged and the flag stays, now on that reading.
- **Why:** Brennan, Dec 5, 2026, 03:06, in this thread: "Both", answering "Is it 1, 2 or both?" where 2 was "Add the
  pull reading: "a pull is a meeting with the neighbours" would become axiom 6's assumption." The coordinator had
  advised holding off, since it is one more reading; Brennan chose to add it.
- **Fixed:** axiom 2's own zero on a frame's last two entries and its rest gives the no-pull tick as the dual turn on
  (step, now), so the two-part value is supplied; a pull that is a meeting is a whole-number mix of the steps to the
  neighbours, so linear, and each wave's tick is a turn (C121, Lean `OwnZeroTick`). Ties axiom 6's last gap to axiom 7.
- **Broke or put at risk:** it is a new reading, not derived. A cubic pull keeps own zero, losing nothing and the
  light-speed wall, and is ruled out only by this reading. Built pulls come in whole strengths only, so slower waves
  are unexplained (averaging over grains untested). A review (Fable, Dec 5) found the Lean lemmas here mostly restate
  their hypotheses: the weight sits in the readings.
- **Pages and claims:** AXIOMS.md (axiom 6 entry, assumptions line, section 4), docs/axioms picture (axiom 6's box),
  4.4.29.32.1.4; C121.
- **Commit:** 84cc24d3.

### 2026-12-05 03:08 · axiom 7's "lose nothing" corrected

- **What changed:** in axiom 7's note, "meetings lose nothing" now means each cell's placement keeps its value. The
  four-product record is picked because every adding record can be read off it, not because it keeps the pair.
- **Why:** Brennan, Dec 5, 2026, 03:06: "Both", answering "Is it 1, 2 or both?" where 1 was "Correct axiom 7's note:
  "lose nothing" would mean each placement keeps everything." A review (Fable, Dec 5, commit 27522a9) found the word
  used in two senses and that four a b = four (−a) (−b).
- **Fixed:** the note no longer claims something false. No record that adds in each cell can tell (a, b) from
  (−a, −b) (`OneJointZero.four_flip`, `adding_flip`, Lean), so the pair itself can't be kept; the placement sense is the
  one round 2 used and the one that holds.
- **Broke or put at risk:** none known yet; the derivation is unchanged in substance. The flag stays as it was.
- **Pages and claims:** AXIOMS.md (axiom 7 entry, assumptions line, section 4), docs/axioms picture (axiom 7's box),
  4.4.29.32.1.3; C120.
- **Commit:** 84cc24d3.

### 2026-12-05 02:55 · axiom 7 now rests on four rules

- **What changed:** axiom 7's note (two cells combine as a product) no longer rests on "the joint is built from a
  cell's entries and numbers by the operation itself". It rests on four rules: every record is a value the operation
  acts on, in one set; each record has one zero; meetings group; meetings lose nothing. The rule itself is unchanged.
  The flag stays, for the last two rules and for records of three or more cells.
- **Why:** Brennan, Dec 5, 2026, 02:51, in the main chat: "Swap it", to "So the swap now takes axiom 7 from "built by
  the operation itself" to four rules: every record is a value under the operation, each record has one zero, meetings
  group, and meetings lose nothing. Should I make that swap, with a change log entry?" Behind it, his Dec 3 wish: "we
  wanna have assumptions that require less".
- **Fixed:** one zero per record gives the product for cells of numbers with no floor; grouping and losing nothing make
  the placement the value itself, so the joint is the operation, ruling out the tripling z³/|z|² and conjugation; with
  every record in one set, losing nothing picks the four-product record (C120, Lean `OneJointZero`, 23 theorems). The
  old reading's needs (no log, the flat dial besides a curved one, failing for infinite cells) no longer carry the
  axiom; the first two rules are axioms 1 and 2 read on records.
- **Broke or put at risk:** "meetings group" and "meetings lose nothing" are new readings, not derived; if a meeting's
  record could keep two zeros or lose information, the derivation falls. Records of three or more cells are checked
  by numbers only. C108 and C111 (the old route) are kept as history; section 2.10 still cites them.
- **Pages and claims:** AXIOMS.md (axiom 7 entry, assumptions line, section 2.10, section 4), docs/axioms picture
  (axiom 7's box), 4.4.29.32.1.3, LEADS, INDEX; C120, C108, C111.
- **Commit:** c127707a.

### 2026-12-05 02:40 · two corollaries placed under Sets: the overlap dial and measured infinite unions

- **Why:** Brennan, via the main chat (Dec 4, 8:17 PM CT): "please do your best to advance all projects"; the
  coordinator asked this thread to close set theory's two open gaps (freely overlapping unions, infinite sets) and
  place any result as a corollary under the Sets heading. He had already left core-versus-corollary placement to
  Claude (Dec 4, 21:31, by voice: "I'm actually fine with you just managing it").
- **Fixed:** every union of two finite sets is the operation at its overlap dial k = −|A ∩ B|/(ab)
  (`SetsFromOperation.card_union_overlap`), with disjoint at 0, nested at −1/b (the bigger set is the wall) and
  Fréchet's window (`overlapDial_disjoint`, `overlapDial_nested`, `overlap_window`); infinite sets, measured instead
  of counted, unite at the universe's dial −1/N (`measure_union_indep`). Both in the Mathlib build.
- **Broke or put at risk:** none known yet. Kept as bounds: one dial cannot chain three freely overlapping sets
  (`three_way_miss`), and counted infinite sets still lose the dial (`op_infinite`). No axiom and no core result
  changed; C117 and C118 stand as they were.
- **Pages and claims:** AXIOMS.md (section 2.4, two corollary bullets), 7.1.5.1 (rounds 8 and 9, picture 10 to 12).
  No claim rows.
- **Commit:** the push that adds this entry.

### 2026-12-05 02:25 · axiom 6 now rests on axiom 2's own zero

- **What changed:** axiom 6's note no longer rests on two readings (a turn is built by the operation, axiom 7's reading;
  a turn can be undone by a built turn). It rests on axiom 2: each point keeps its own zero, its turn and its size
  both, so a turn's rule can't tell where a cell's zero sits, and such a turn is a multiplication by one fixed value.
  The rule itself is unchanged. The flag stays, for the tick part only.
- **Why:** Brennan, Dec 5, 2026, 02:18, in the main chat: "1. yes", to "Axiom 6: let its note rest on axiom 2's "own
  zero"? It's an axiom change, so it waits on you." Behind it, his Dec 3 wish: "we wanna have assumptions that require
  less", and Dec 4: "space is grainy underneath, so we definitely don't wanna assume that it's smooth".
- **Fixed:** two assumptions drop and nothing new is added; the step is proved on any set, grainy or finite, with no
  smoothness, no wrap-round rule and no "built by the operation" (C119, Lean `NoSharedZero`), and undoing comes out
  as a consequence. Axiom 6 no longer leans on axiom 7's reading.
- **Broke or put at risk:** it now needs axiom 2's own zero to cover a value's size, read as a frame's own rulers
  setting a cell's own unit; if a zero could move only by a turn, size-dependent (Kerr-type) turns and conjugation
  would be allowed. The tick part (a frame's tick is one of axiom 6's turns, folded in Dec 4) still rests on reading a
  frame's last two entries as one two-part value, so the flag stays. C112's route is kept as history.
- **Pages and claims:** AXIOMS.md (axiom 6 entry, assumptions line, section 4 rounds), docs/axioms picture (axiom 6's
  box), 4.4.29.32.1.2, LEADS, INDEX; C119, C112.
- **Commit:** f129f644.

### 2026-12-04 22:50 · axiom 5 folded into axiom 6

- **What changed:** axiom 5 (the log reads its last x entries) is no longer its own axiom. Axiom 6 (turns at a cell
  are multiplications by its values) is widened to count a frame's tick as one of its turns. Axiom 6 stays flagged.
  Axiom 5's old text is kept on AXIOMS.md under "Before the fold".
- **Why:** Brennan, Dec 4, 2026, 22:42: "Fold it in", answering "Should I fold axiom 5 into axiom 6 by counting a
  frame's tick as one of axiom 6's turns? That changes the axioms, and I'd add a changelog entry."
- **Fixed:** one fewer flagged patch. With the tick read as an axiom-6 turn, x = 2 follows (two entries are exactly
  the ticks that are two-part turns, C115's moves; three- and four-entry ticks are not), and axiom 2's own clocks (no
  shared clock, so no built-in rate) give steady free runs, which force the Verlet step with μ = 1 and no time
  direction for any rule on the operation (C113, rounds 4 and 5, Lean `TwoEntries.FromOperation` and
  `TwoEntries.TwoPart`).
- **Broke or put at risk:** axiom 6's flag now carries the clock too, so undoing that flag has to cover ticks. "No
  shared clock" is now read as covering rates, not only zeros. A frame's ticks run in the plane the pull picks (dual,
  complex or split), so not every tick is complex, though a cell's values are. The operation alone does not force the
  fold: a three-entry rule built by the operation is fair, keeps steady runs and has no time direction yet lets a free
  frame speed up (`speedup_runs_faster`), so the fold rests on reading the tick as a turn. Lossy runs (μ < 1) stay
  forced fits.
- **Pages and claims:** AXIOMS.md (words, axiom 5 and 6 entries, assumptions line, open questions), docs/axioms
  picture (the axiom-5 box removed, axiom 6's box says ticks included), 6.2.9.3.1.1 two entries; C113.
- **Commit:** 6f675d06.

### 2026-12-04 21:40 · core results sorted into headings and corollaries; one story in section 2

- **What changed:** section 2 of AXIOMS.md now tells the core results as one story, lowest first: ten headings (2.1 the
  lift C01/C02; 2.2 lines and order C05/C06; 2.3 number systems C115; 2.4 sets C117; 2.5 Fourier C109; 2.6 speeds and
  light C10/C114; 2.7 the log C28/C29; 2.8 frames, γ = 1 C69; 2.9 complex values C82/C47; 2.10 tensor product
  C108/C111), each with its corollaries as sub-bullets. Moved under a heading as corollaries: C03, C04, C33, C61, C48,
  strains (4.4.29.16) under 2.1; C88, C96 under 2.2; C23, the quaternion half turn (0.4.4), C44 under 2.3; C118 under
  2.4; C27, C60 under 2.7; C70 and the sync, tidal, slack-pull, frame-dragging, link-turn and kept-turn rows under 2.8;
  C98 under 2.10. Section 3 (checked numerically only) merged into section 2; each item now says Lean or checked.
  Added as a corollary under 2.4: unions inside a universe are negative dials (no claim id yet; Lean in the Mathlib
  build), from the set-operations thread.
- **Why:** Brennan, Dec 4, 2026, 21:31 (call): he wanted a plan for what goes in the core results without
  overcrowding them; "Corollaries. That sounds pretty good", grouped under "things ... that they lean on ... and then
  having like sub bullets". Then: "I'm actually fine with you just managing it ... What I'm wanting to do is just tell a
  good story." The sort and the order are ours, on that word.
- **Fixed:** the core list had grown to about 30 rows in two tables split by evidence, not by what rests on what. It
  now reads from the operation up, with ten load-bearing steps and the rest hung under the step they use.
- **Broke or put at risk:** nothing left the theory and every claim id is kept; C88, C96, C70 and C118, each added as
  its own core result on Brennan's word, are now corollaries (their dates and quotes kept). Pages that cited "AXIOMS.md
  section 3" now cite 2.8, 2.9 or 2.10; any page that still says "section 3" for a checked core result is stale.
  Unions in a universe rest on independent (product-shaped) sets only; freely overlapping unions stay a miss.
- **Pages and claims:** AXIOMS.md (sections 2 and 3, words, pictures' caption, how-to-use), docs/axioms pictures
  (headings drawn bold or thick), README core section, CLAUDE.md words line, 4.4.29.32. No claims.csv row changed.
- **Commit:** the push that adds this entry.

### 2026-12-04 21:19 · core result added: power sets compose by the operation at dial 1 (C118)

- **Why:** asked whether "power sets compose by the operation at dial 1" should join the core results, Brennan:
  "Yes let's!" (21:19). The next set item after the product (C117), asked one at a time.
- **Fixed:** set theory's power set now comes from axiom 1 at the product's dial: subsets of A ⊔ B are pairs of subsets
  (`SetsFromOperation.powIso`), so 2^(a+b) − 1 = (2^a − 1) ∘₁ (2^b − 1) (`SetsFromOperation.nonempty_subsets`), and n
  single items compose to 2^n − 1 (`ones_compose`, `Combinatorics.nonempty_subsets_lift`). Derived from axiom 1 alone,
  in core Lean; the Mathlib build has the cardinal form for any sizes (`SetsFromOperation.card_pow_sum`).
- **Broke or put at risk:** none known yet. It counts subsets; Cantor's theorem (a set is always smaller than its power
  set) is not derived. Unions in a universe, division and the Russell's-paradox page (7.1.5.1.1) are still not core;
  each waits on his yes.
- **Pages and claims:** AXIOMS.md (section 2, new row), C118 (new, uses C117, C02), 7.1.5.1, 7.5.1, README core
  section, docs/axioms pictures.
- **Commit:** the push that adds this entry.

### 2026-12-04 19:59 · core result added: the Cartesian product is the operation's cross term (C117)

- **Why:** asked whether "the Cartesian product is dial 1 minus dial 0" should join the core results, Brennan: "yes"
  (19:59). Earlier that day he called set theory "extremely central to mathematics" and asked for sets to fall out of
  the theory.
- **Fixed:** set theory's product now comes from axiom 1: picking from A, from B or from both counts (1+a)(1+b) − 1 =
  a ∘₁ b, so |A × B| is the gap between dial 1 and dial 0 (`SetsFromOperation.product_is_dial_gap`), and dial k is k
  labelled kinds of "both", a change of units on sets (`allTheseK_length`, `allTheseK_nodup`, `unitsIso`). Derived
  from axiom 1 alone, in core Lean.
- **Broke or put at risk:** none known yet. It does not cover unions of freely overlapping sets (their size is not a
  function of the sizes) or infinite sets (a ∘ₖ b = max(a, b), the dial drops out); both are kept as bounds on 7.1.5.1.
  Power sets, unions in a universe, division and the Russell's-paradox page (7.1.5.1.1) are not core; each waits on
  his yes.
- **Pages and claims:** AXIOMS.md (section 2, new row), C117 (new, uses C02, C03), 7.1.5.1, README core section,
  docs/axioms pictures.
- **Commit:** the push that adds this entry.

### 2026-12-04 19:57 · axiom 6's note: grainy steps, smooth average (pointer only)

- **Why:** on a call Brennan said "I think space is grainy underneath, so we definitely don't wanna assume that it's
  smooth" and "What we might say is that the average is smooth all the way down" (the probability idea); asked whether
  to add the pointer to axiom 6's note, he said "Yes" (19:57).
- **Fixed:** says plainly that axiom 6 assumes no smooth space, and where smoothness can live: on the built light-speed
  writer, the average over random ticks in time is exactly the smooth rule at every grain size (4.4.20.1 finding 18).
- **Broke or put at risk:** nothing in the rule itself; axiom 6 stays flagged on the undo reading. The smooth average
  is checked numerically in 1+1, not in Lean; it needs ticks independent in time and the average taken over
  amplitudes (borrowed from quantum, unproven); fixed grids and fixed space grains reach it only as a limit, and each
  single placement's probabilities stay lumpy.
- **Pages and claims:** AXIOMS.md (axiom 6's note), 4.4.20.1 finding 18, INTUITIONS.md. No claim row changes.
- **Commit:** the push that adds this entry.

---

### 2026-12-04 16:04 · core result widened: the Grassmann numbers join C115

- **Why:** asked whether the Grassmann numbers, proved in Lean inside the four-part join, should join core results,
  Brennan: "Add Grassmann" (16:04).
- **Fixed:** the number-system core result now covers anticommuting quantities: two rays in the join, th1 = s1 + mt and
  th2 = s2 + s1s2s3·mt, each square to zero, anticommute, and multiply to something non-zero
  (`NumberJobs.grassmann_in_join`, Lean). Their job is matter that can't share a state (Pauli exclusion).
- **Broke or put at risk:** like the rest of the join it is only partly derived: it rests on flagged axiom 6's reading
  (the undo applied to every value) and on finding 16's join written by hand. Two generators only; more Grassmann
  generators need a bigger join, not built. That they describe real fermions is a reading, not shown here.
- **Pages and claims:** AXIOMS.md (section 2, C115's row), C115 (sources note), 0.4.4.1, LEADS.md.
- **Commit:** the push that adds this entry.

---

### 2026-12-04 15:30 · core result added: the problem's moves pick the number system (C115)

- **Why:** on a call, Brennan asked what each number system is good for and whether to switch between them; picking one
  "should be very fundamental to this framework ... part of the main workflow"; "I think numbering systems should be
  very much ... right at the most fundamental core results." Asked whether to make the change: "Mm, I think they should
  because I mean, they are pretty core. Number systems are extremely core." (15:30)
- **Fixed:** which number system to use is now a rule, not a taste: a move with u² = p·u + q puts the operation in the
  complex, dual or split plane by the sign of p² + 4q (Lean, `NumberJobs.move_*`), and the built four-part join of
  4.4.20.1 holds split, complex, dual and the quaternions as slices along one move each (Lean, `NumberJobs.*_in_join`),
  so "switching systems" is looking along another move in one home. It answers the open question left by C114: circular
  turns and a hyperbolic lean are two moves in the same join (the mass turn and a speed flip).
- **Broke or put at risk:** the join's part is only partly derived: it rests on flagged axiom 6's reading (the undo
  applied to every value) and on finding 16's join written by hand, not derived from the tensor product. The octonions
  have no grouped home (C116, Limits), so the workflow stops before them. Tropical, p-adic and surreal numbers do jobs
  in our pages but stay unproven; p-adic values wrap round, which axiom 6 rules out. The Grassmann pair proved in the
  same file was not added at first; it joined at 16:04 (entry above).
- **Pages and claims:** AXIOMS.md (section 2 and Limits; section 1 untouched), C115 (new, uses C02, C07, C10, C33,
  C114), C116 (new, a bound), 0.4.4.1 (new page), README core section, CONTRIBUTING.md workflow step.
- **Commit:** the push that adds this entry.

---

### 2026-12-04 05:01 · core result added: the wall is light speed (C114)

- **Why:** asked whether "the wall is light speed" should go into the core results, Brennan: "Add to core" (05:01). It
  came from checking his leaning-helix hunch (03:46: particles "rotating, but not always perpendicular to the flow of
  time") and his "Check the wall" (04:52).
- **Fixed:** the operation's wall now has a reading on the main path: with the lift read as the Doppler factor squared,
  speed is light exactly at the wall, the moving clock stops there and nowhere before, and the lean is hyperbolic
  (`LeaningHelix.Wall.*`, Lean). It also shows that on real values the operation can't keep a circle, so axiom 6's
  circular turns need axiom 7's complex values.
- **Broke or put at risk:** rests on one reading, "lift = Doppler factor squared", a choice of ruler (any smooth one
  gives the same wall, up to units). The wall is light going one way only; the other way sits at infinity. Past the
  wall speeds pass light, which nothing observed does. c's value is not fixed (units). Open: why a particle needs both
  circular turns and a hyperbolic lean.
- **Pages and claims:** AXIOMS.md (section 2), C114 (new, uses C04, C10), 4.4.20.1, docs/axioms/axioms_map.py and
  axioms_tree.py and their pictures.
- **Commit:** the push that adds this entry.

---

### 2026-12-04 03:19 · reading weakened, still flagged: axiom 6 now rests on "a turn can be undone"

- **Why:** shown that finite order asks more than axiom 6 needs, Brennan: "let's go ahead and go with the weaker
  assumption... we wanna have assumptions that require less" (03:19, on a call).
- **Fixed:** finite order (Tⁿ = id) didn't follow from axiom 2's clock: a clock that ticks by a step that isn't a whole
  fraction of a turn never comes home. Undoing is enough: any turn that a built turn undoes is a multiplication
  (`TurnsBuilt.Clock.undone_turn_is_mult`, C112, Lean), and no time direction (C35, proved) asks that every step can be
  undone, the same source as axiom 5's two entries.
- **Broke or put at risk:** the flag stays: undoing, and that the undoing turn is itself built by the operation (axiom
  7's reading), are choices. Values that wrap round still escape (mod p). Commuting values only, one dial per cell.
- **Pages and claims:** AXIOMS.md (axiom 6 note), docs/axioms/axioms_map.py and its picture, 4.4.29.32.1.1 (C112).
- **Commit:** the push that adds this entry.

---

### 2026-12-03 23:57 · reading swapped, still flagged: axiom 5 now rests on "every motion is set by the pull"

- **Why:** asked whether axiom 5's note should rest on "every motion of a frame is set by the pull" instead of "the
  update reads as few past entries as it can", Brennan: "Swap it" (23:57). Earlier the same evening, on axiom 6's
  wording: "Please use the plainest and most precise way to say it since it is a core axiom" (22:17).
- **Fixed:** "fewest entries" was a bare choice of number. The new reading says why two: with no time direction, three
  entries always allow a motion the pull doesn't set, a value that stays put or flips each tick (C113, Lean), and more
  entries add more such motions (standard linear algebra); two entries with μ = 1 have none.
- **Broke or put at risk:** the flag stays: the reading is a choice. Windows past three rest on linear algebra, not
  Lean, and only linear rules are covered. Lossy runs (μ < 1), including the small loss that got particles moving
  (6.2.9.3.1) and the annealing runs (C78), still carry a time direction; a lossless update never settles.
- **Pages and claims:** AXIOMS.md (axiom 5 note), docs/axioms/axioms_map.py and its picture, 6.2.9.3.1.1 (C113).
- **Commit:** the push that adds this entry.

---

### 2026-12-03 22:18 · reading swapped, still flagged: axiom 6 now rests on "a turn has finite order"

- **Why:** asked whether axiom 6's note should rest on a clock's turn coming home instead of "uses the value once",
  Brennan: "Please use the plainest and most precise way to say it since it is a core axiom" (22:17), then "Swap it"
  (22:18) to the wording "A turn has finite order: repeating it some number of times returns every value to itself
  (Tⁿ = id). Values don't wrap round."
- **Fixed:** "uses the value once" was a bare choice. Now it is derived: on one dial, a turn built by the operation is
  C·(1 + v)^d on the slope, and Tⁿ = id forces d = 1 (C112, Lean). Finite order is what a clock's turn already does
  (axiom 2), so the note leans on something the axioms already have.
- **Broke or put at risk:** the flag stays: finite order and axiom 7's reading are choices, and axiom 6 still stands or
  falls with axiom 7's reading. The Lean proof covers commuting values (integers); where order matters (quaternions,
  matrices) only round 1's "used once" version is proved. Values that wrap round escape (mod p, m ↦ m^p is the
  identity). A turn of infinite order (a boost, which never comes home) is not covered by this reading.
- **Pages and claims:** AXIOMS.md (axiom 6 note), docs/axioms/axioms_map.py and its picture, 4.4.29.32.1.1 (C112).
- **Commit:** the push that adds this entry.

---

### 2026-12-03 22:05 · readings added, still flagged: axiom 5 rests on "fewest entries", axiom 6 on "value used once"

- **Why:** asked whether axioms 5 and 6 should rest on their new readings, as axiom 7 now does, Brennan: "Yes, reword
  them" (22:05).
- **Fixed:** axiom 5's window and memory dial were picked because results needed them. Now, with no time direction
  (C35), one entry can't hold a sync pull and two entries force μ = 1 (C113, Lean), so "the update reads as few past
  entries as it can" gives x = 2 and μ = 1. Axiom 6 had no reason beyond the derivation of complex values needing it.
  Now, axiom 7's reading (built by the operation itself) plus "a turn uses the value once" gives multiplication by
  values on both sides, on any ring (C112, Lean), and rules out the split rung's quarter swap.
- **Broke or put at risk:** neither flag comes off: "fewest entries" and "used once" are choices. Axiom 5's reading puts
  every lossy run (μ < 1) on the wrong side of no time direction, including the small loss that got particles moving
  (6.2.9.3.1) and the annealing runs (C78); and a lossless update never settles, against the derivation's reading of
  axiom 3 as settling to exact agreement (AXIOMS.md, axiom 7). Axiom 6's reading leans on axiom 7's, so the two now
  stand or fall together. The cube v ∘ (v ∘ v) shows "built by the operation" alone isn't enough.
- **Pages and claims:** AXIOMS.md (axioms 5 and 6 notes), docs/axioms/axioms_map.py and its picture, 4.4.29.32.1.1
  (C112), 6.2.9.3.1.1 (C113).
- **Commit:** the push that adds this entry.

---

### 2026-12-03 21:23 · reading swapped, still flagged: axiom 7 now rests on "built by the operation itself"

- **Why:** asked whether axiom 7's note should rest on "the joint is built from a cell's entries and numbers by the
  operation itself" instead of "no tear at the wall", Brennan: "So, axiom 7, as far as that note goes, I have no idea.
  Just pick pick one, and I will be happy with it" (21:23). The pick was the new reading. It came out of his own
  question at 21:06: "isn't that something we can show adding and multiplying is something we can show as a value of k".
- **Fixed:** "no tear at the wall" is shown independent of the operation (a Lean placement multiplies, keeps numbers and
  every value, tears and doesn't add), so it could never be derived from axiom 1. The new reading is axiom 1 read
  literally: dial 0 adds and dial 1 multiplies after a shift, so "built by the operation" is "built by adding and
  multiplying" (Lean, both ways), and from it a copy that multiplies and keeps numbers adds, at any degree and cell
  size (Lean). That replaces round 4's cited representation theory, checked only for 2 × 2 cells.
- **Broke or put at risk:** the flag stays: reading axiom 1 as the only way anything is made is a choice, not derived.
  It needs the flat dial 0 besides a curved one (one curved dial can't add), which sits awkwardly with local k's
  "a dial is only units" (units can't reach dial 0); values that never wrap round (mod 5 a polynomial impostor
  survives); and no log (a log lets the tear back in). It still fails for infinite cells.
- **Pages and claims:** docs/AXIOMS.md (axiom 7's note, the tensor product row, section 5), its picture, 3.3.3.3,
  3.3.3.3.1, C108 (claim text), C111.
- **Commit:** this push.

### 2026-12-03 21:19 · added: a Limits section next to the core results; local k (C107) goes there, two pictures

- **Why:** asked whether "we need a bounds section", the answer offered was a limits section next to the core results,
  shown as an outer ring around them, with the local k results there and kept out of the core results; Brennan: "M'kay.
  Sounds good." (21:19). On the picture: "you could see which things depended on other things. From just how it goes
  up. The up the tree." (21:20), then "Maybe we just look at the 2 pictures together, and maybe we have 'em both...
  one would show one thing and one would show the other" (21:21).
- **Fixed:** results that mark what the axioms themselves can't do now sit in one place next to the core results,
  apart from the models that were tried on top of the axioms and failed (section 6). The section holds C107 (a dial
  chosen cell by cell is only units: no curvature, no change to motion; a clock-rate dial moving with the sync pull is
  flagged axiom 5's write; read as a price it is C101's sized cells), proved in Lean
  ([4.4.29.38](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_38__local-k/README.md)), and the five bounds
  on the operation that section 6 used to open with (C13, C20, C31, C35, C67), moved, not changed. The README and
  AXIOMS.md show the same lists two ways side by side: the ring from above (limits as the grey outer ring) and a new
  side-view tree drawn from claims.csv's depends column (`docs/axioms/axioms_tree.py`).
- **Broke or put at risk:** nothing in the axioms or the core results changed. The section has no number, so section
  numbers other pages cite stay put. The tree draws only rows with a claim id and only links between drawn rows; eight
  core rows named by page instead of a claim id are on the ring but not on the tree.
- **Pages and claims:** docs/AXIOMS.md (Limits section, section 6 heading, pictures, how to use), README.md,
  docs/axioms/axioms_map.py and .png, docs/axioms/axioms_tree.py and .png, 4.4.29.38, C107, C13, C20, C31, C35, C67.
- **Commit:** this push.

### 2026-12-03 20:52 · added, derived: the Fourier transform joins the core theorems (C109)

- **Why:** Brennan, asked whether the proven Fourier part goes into the core results, marked to match what it rests on:
  "I think so. I mean, I feel like the Fourier transform is pretty central to a lot of mathematics" (20:52), then
  "Yeah, I think if it's something that's central to mathematics, then I want it to be in the core results" (20:52).
- **Fixed:** the theory's own Fourier transform now sits on the core path. Waves χ(a) = φ(1 + k·a) turn the operation
  into multiplication, and the transform turns the operation's convolution into a product of transforms; sliding keeps
  the weighting da/(1 + k·a); mod a prime the elements off the wall form one cycle. Proved in Lean from axiom 1 alone
  (through the lift, C02), so it is listed among the core theorems (section 2), labelled derived, with a credit note:
  originally from Fourier analysis on groups (Weil 1940) and the Mellin transform (Mellin 1896)
  ([7.2.11](../topics/7__pure-math/7_2_11__fourier-from-the-operation/README.md)).
- **Broke or put at risk:** none known yet. Limits kept on the row: the Lean proofs cover weighted points (finite sums);
  the integral form, the Mellin reading on the log ruler and ordinary Fourier at k = 0 are checked numerically only;
  the cycle is checked for 7 and 13, not every prime. Reading the mod-p form as quantum amplitudes is not included and
  stays unproven (flagged axioms 6 and 7).
- **Pages and claims:** docs/AXIOMS.md (section 2 row, picture), 7.2.11, C109.
- **Commit:** this push.

### 2026-12-03 20:40 · added, partly derived: the tensor product joins the core results (C108)

- **Why:** Brennan, on a call: "I feel strongly that we should include" the tensor product (20:40), then, asked whether
  to list it in the core results marked partly derived until the wall gap closes: "That feels like something we need to
  have as part of our core results" (20:40).
- **Fixed:** the path from the axioms to how two systems combine, and so to entanglement (C98), now has its own core
  result: for finite cells the product is forced by the operation given one reading, a cell's copy in the joint has no
  tear at the wall ([3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md), rounds 1 to 4).
  Listed under results checked numerically only (section 3), since the forcing step is checked, not proved in Lean.
- **Broke or put at risk:** it is partly derived. It rests on axiom 7's "no tear at the wall" reading, which is not
  derived, and the axioms alone leave a map that doesn't halve; the step from smoothness to adding is cited and checked
  for 2 × 2 complex cells only; it fails for infinite cells. Axiom 7 stays flagged; a separate pure-math thread is
  trying to derive the reading.
- **Pages and claims:** docs/AXIOMS.md (section 3 row, picture), 3.3.3.3, C108.
- **Commit:** this push.

### 2026-12-03 20:13 · narrowed, flag stays: axiom 7 now rests on smoothness at the wall, not on the dial (C108)

- **Why:** Brennan, "Ah, I want to start deriving the halving rule" (19:49), then, asked whether round 4 goes on main:
  "In general, I want all, almost all of the work we do to go on main, so I'll just say yes" (20:13). The note on axiom
  7's line was updated to the reading round 4 found; wording only, no axiom added or removed.
- **Fixed:** the reading axiom 7 rests on is now geometric. Rounds 3 and 4 showed the dial reading comes down to halving,
  and halving is the same as adding (Lean, both ways). Round 4 found that a cell's copy passing smoothly through the
  wall, with numbers staying numbers, forces adding by known representation theory
  ([3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md), steps 21 to 27).
- **Broke or put at risk:** nothing became unflagged. The axioms alone don't force halving: a map that keeps numbers and
  every value still fails it, tearing at the wall. Smoothness at the wall is a reading, not derived; the step from it
  to adding is cited and checked for 2 × 2 complex cells, not in Lean; larger cells untested.
- **Pages and claims:** docs/AXIOMS.md (axiom 7's note, section 4 line), 3.3.3.3, C108.
- **Commit:** this push (merge of claude/project-thread-sdvlr5 into main).

### 2026-12-03 17:32 · narrowed, flag stays: axiom 7 now rests on one reading, the joint doesn't depend on the dial (C108)

- **Why:** Brennan, on the tensor product: "I feel like that was a promising one. I wanna go ahead and, um, make sure
  we make that work" (17:08, on a call). Shown round 2 and asked whether axiom 7's line should say it now rests on that
  one reading, with a change log entry: "Add the note" (17:32).
- **Fixed:** axiom 7 has a proposed source again (since C98 it had none). For finite cells the product is forced by
  four demands; round 2 derives one of them, no order between cells, from local frames (B can't see A's re-zeros, which
  needs clock and rulers together, axioms 2 and 6), and pins the other, linearity, to exactly one reading: a cell's place
  in the joint doesn't depend on the dial (a map that carries the flat dial adds; one that adds and multiplies carries
  every dial). The wall staying a wall rules out the side-by-side joint, and sync (C82) picks the complex half
  ([3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md), checked, algebra in Lean).
- **Broke or put at risk:** nothing became unflagged: the dial reading is not derived, and keeping the dial on both
  sides is not enough (a map that keeps every value and the wall still fails to add). The no-order derivation itself
  uses linearity. Finite cells only: in infinite dimensions the step fails (Tsirelson's problem, MIP* = RE). The complex
  half leans on sync's exact agreement, as C82 does. The new theorems are not core results.
- **Affects:** AXIOMS sections 1 (axiom 7's note) and 4 (axiom 7's "might come from"); C108, C105, C82, C98;
  3.3.3.3; [4.4.29.32.1](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/README.md).
- **Commit:** this push (see `git log -- docs/AXIOM-CHANGELOG.md`).

### 2026-12-02 19:36 · retired: axiom 4, long threads, because it follows from axioms 6 and 7 (C98)

- **Why:** Brennan, asked to try deriving axiom 4's two still-flagged parts: "All three" (19:19). Shown the result and
  asked "Should axiom 4 be retired as its own patch? Its flag would move onto axioms 6 and 7": "Retire it" (19:36).
- **Fixed:** one fewer patch: flagged patches go from four to three (axioms 5, 6, 7). Axiom 4 was chosen to match
  entanglement; all three of its parts are now results. Its no-sync part came from 3D space and one light cone (C95,
  18:35). Its thread part (meetings leave threads that the ends' own turns can't open or close) and its one-cell part
  (a reading that keeps its entry settles the far end and sends nothing; the pair reaches exactly 2√2) follow from
  flagged axioms 6 and 7, chosen this morning for complex values, not for entanglement
  ([3.3.3.2](../topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md), checked, algebra in
  Lean). C98 joins the core results checked numerically. The number 4 stays empty; axioms 5 to 7 keep theirs.
- **Broke or put at risk:** entanglement now stands or falls with axioms 6 and 7, which are still flagged, so nothing
  became unflagged; 3.3.3 keeps its forced-fit label for that reason. The one-cell part also uses the half-turn chances
  (C44) and the assumption that a reading keeps its entry, which the log erasing nothing (C25, open) motivates but
  doesn't prove. The hoped-for route "axiom 7 from axiom 4's thread" is now circular, so axiom 7 has no proposed source.
- **Affects:** AXIOMS sections 1 (axiom 4 retired, the patch count), 3 (C98 row), 4 (axiom 4 entry, axiom 7's
  "might come from"), 5 (entanglement); the axioms map; C98 (now core), C95, C72, C71;
  [3.3.3](../topics/3__quantum/3_3_3__entanglement/README.md), [3.3.3.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_1__no-sync-threads/README.md),
  3.3.3.2.
- **Commit:** this push (see `git log -- docs/AXIOM-CHANGELOG.md`).

### 2026-12-02 18:56 · added: core theorem "one wall forces the operation" (C96), beside C88; C88 reworded

- **Why:** Brennan, on the stronger proof: "Order is still necessary for some operations", then "Keep both and just be
  clear that the [theory] doesn't end at order free. It's a nice and known slice, but it's not everything", and "Quantum mechanics
  relies on order mattering."
- **Fixed:** the order-free slice no longer rests on assuming order doesn't matter: over any field, chaining two
  one-number elements plus at most one wall forces slope 1 + k·a, and order-freeness follows (Lean,
  `OneWall.one_wall_forces_slope`, `one_wall_commutes`). C88 and section 2 now say plainly that order-free is a known
  slice, not the whole theory.
- **Broke or put at risk:** nothing known yet. C96 covers only families where each element is one number; full
  straight-line maps, mixed dials and matrices compose in an order that matters and stay central.
- **Affects:** AXIOMS section 2; C88 (reworded), C96 (new, uses C88, C05); [6.1.1.30.1.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/6_1_1_30_1_1__one-wall/README.md).
- **Commit:** this push (see `git log -- docs/AXIOM-CHANGELOG.md`).

### 2026-12-02 18:35 · narrowed flag: axiom 4's no-sync part is derived (C95)

- **Why:** Brennan, asked "Should I try to derive axiom 4's no-sync rule from space staying 3D?": "Look for it" (18:18);
  then, shown the result and asked whether the no-sync part should count as derived with the other two parts still
  flagged: "Narrow the flag" (18:35).
- **Fixed:** the part of axiom 4 saying a long thread carries no trade or sync is no longer assumed. Given threads that
  outlive their meeting, two rule-it-out tests leave no room for partial sync: any share of syncing threads ends 3D at
  large scales (small-world crossover), and any sync strength sends ahead of the light cone, in proportion to the
  strength ([3.3.3.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_1__no-sync-threads/README.md)).
- **Broke or put at risk:** none known yet. The derivation leans on the light cone (C47, through the flagged axioms 6 and
  7 via C82) and on space being 3D at large scales; the 3D step also assumes thread lengths spread widely (falling off
  slower than length⁻⁶), the light-cone step does not. Checked numerically only, not in Lean. Axiom 4 stays flagged for
  the thread itself and its one-cell reading.
- **Affects:** AXIOMS sections 1, 4, 5 and 6; C95 (uses C73, C82, C93); 3.3.3, 3.3.3.1. Next release is a minor version
  (v0.8.0), not cut: waits on Brennan's word.
- **Commit:** `e8e7e0a`.

### 2026-12-02 14:39 · added: core theorem "the order-free slice of straight-line maps is the operation" (C88)

- **Why:** Brennan, asked whether the new Lean proof goes into the core results: "Add it". Then, "Order does matter
  though", and to the wording "the order-free part of the straight-line maps is a + b + k·ab": "Add it that way". Also:
  "I'm not wanting to only study systems where order matters."
- **Fixed:** the operation is no longer only chosen: among straight-line maps y = m·x + a it is forced, as the
  order-free slice, all holding −1/k fixed (Lean, `straight_comm_forces_slope`, `straight_comm_is_operation`).
- **Broke or put at risk:** nothing known yet. The result assumes order doesn't matter; it narrows nothing, and systems
  where order matters stay fully in the theory. A version without that assumption (only that chaining two elements
  gives another element's line) is being proved next and may replace this entry, on Brennan's word.
- **Affects:** AXIOMS section 2; C88 (uses C05); [6.1.1.30.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/README.md).
- **Commit:** `fc0a867`.

### 2026-12-02 05:48 · swapped: axiom 6 "values are complex" → flagged axioms 6 and 7; complex values become a core result (C82)

- **Why:** Brennan: "remove the axiom of use complex numbers because it doesn't really read like an axiom, and then put
  in place of that axiom the 2 things we found that would make it fall right out."
- **New axioms:** 6, turns at a cell are multiplications by its values; 7, two cells combine as a product. Both flagged
  (patches, borrowed until derived).
- **Fixed:** complex values are no longer assumed. With axioms 1 to 3 the two readings rule out real, quaternion and
  octonion values, and from complex values come the 1 + 3 dimensions (C47) and quantum's complex amplitudes (C61).
- **Broke or put at risk:** two flagged patches where there was one. C82 is checked numerically only, not in Lean. The
  derivation reads axiom 3's "tend to agree" as settling to exact agreement, which is untested (AXIOMS section 5).
- **Affects:** AXIOMS sections 1, 3, 4; C82, C47, C61; [4.4.29.32](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md).
- **Commit:** `34e7f28`.

### 2026-12-02 05:24 · swapped: axiom 2's bare count of three rulers → flagged axiom 6, values are complex

- **Why:** Brennan: "What about holding complex numbers as an flagged axiom?", then "Make the swap". (Time from
  AXIOMS.md; commit at 05:27.)
- **Fixed:** the number of dimensions stopped being a bare count: complex values give the 1 + 3 (0.4.4; C47), and the
  same axiom carries quantum's complex amplitudes (C61). One assumption now did two jobs.
- **Broke or put at risk:** four dimensions now rested on a flagged patch. Replaced 24 minutes later (entry above).
- **Affects:** AXIOMS sections 1 and 4; C47, C61; 4.4.29.31's list of Lovelock's assumptions (C81).
- **Commit:** `edc588f`.

### 2026-12-02 04:28 · retired: the exponential clock and rulers (C74), kept as a miss

- **Why:** Brennan: "Yes" to "Should I retire the exponential patch?"
- **What it was:** a flagged borrowed piece listed with the core results (entry of Dec 1 23:48), not an axiom.
- **Fixed:** removed a piece that failed GW250114's ringing once spin was counted (about 15% low, fading a third too fast
  at any mass and spin; C79). Frame sync kept fair to relabelling at every order gives general relativity's rulers and a
  horizon with nothing added (C80).
- **Broke or put at risk:** lost its distinctive predictions (no horizon, a shadow 4.6% wider, no echoes). Pages that
  rest on it become results about a retired patch: 4.4.29.23's strong-field part, 4.4.29.26, 4.4.29.28's throat part,
  C77. C80 itself is not a core result yet; that waits on Brennan.
- **Affects:** AXIOMS sections 3, 4, 6; C74, C77, C79, C80;
  [4.4.29.29](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_29__spin-check/README.md),
  [4.4.29.30](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md).
- **Commit:** `7d915f0`.

### 2026-12-02 01:05 · added, flagged: axiom 5, the log reads its last x entries

- **Why:** Brennan: "Yes please add the read the last x entries as flagged axiom."
- **Fixed:** with x = 2 (momentum), frame sync rings at light speed as Hulse–Taylor and GW170817 need (4.4.29.23),
  prices reach Newton's 1/r behind a light-speed front (4.4.29.25), and released particles meet from 18 cells instead
  of 11 (C78).
- **Broke or put at risk:** not enough alone: particles still freeze once motion fades (C78). Larger x is open and may
  bring runaway modes (Ostrogradsky 1850; Dahlquist 1956). One more patch to derive.
- **Affects:** AXIOMS sections 1, 4, 5; C75, C78;
  [6.2.9.3.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/README.md).
- **Commit:** `894ce4c`.

### 2026-12-01 23:48 · added, flagged: the exponential clock and rulers, listed with the core results (C74)

- **Why:** Brennan: "Flag." (also: "It fits so well. Because curvature just falls right out of it").
- **Fixed:** rulers composing like clocks at every order gave the whole jet (the exponential metric) with nothing tuned
  past the lift, and derived 4.4.29.20's rate × length = 1 rule instead of adding it.
- **Broke or put at risk:** committed the theory to no horizon, a shadow 4.6% wider and neutron stars about 1% redder.
  The throat's ringdown came out about 4% low (4.4.29.26), then about 15% low with spin (C79). Retired Dec 2 04:28.
- **Affects:** AXIOMS sections 3, 4, 5; C74;
  [4.4.29.23](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_23__whole-jet/README.md) (forced fit).
- **Commit:** `150cb01`.

### 2026-12-01 23:33 · added: core result, the price of energy at a place is its clock rate (C70)

- **Why:** Brennan: "Add it to core results."
- **Fixed:** the measured gravitational redshift (Pound and Rebka, GPS) follows from local prices; neighbour-only
  prices agree as temperature × clock rate (Tolman). The price theorems are in Lean.
- **Broke or put at risk:** uses the borrowed coupling of energy to clocks.
- **Affects:** AXIOMS sections 2 and 3; C70;
  [4.4.29.25](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md).
- **Commit:** `cbd67bf`.

### 2026-12-01 23:18 · added, flagged: axiom 4, long threads (entanglement)

- **Why:** Brennan: "that particular axiom sounds like a patch", then "Let's add it, but flag it."
- **Fixed:** without it the axioms stop at Bell's 2 (C71, Lean); with it a pair reaches exactly 2√2 and sends no
  message (C72), and the gravity results stand (C73).
- **Broke or put at risk:** chosen to match entanglement, so every use is a forced fit. A version where long threads
  sync or trade would change the field around a mass by up to 31%, so threads must carry nothing (ruled out, C73).
- **Affects:** AXIOMS sections 1, 4, 5, 6; C71 to C73;
  [3.3.3](../topics/3__quantum/3_3_3__entanglement/README.md).
- **Commit:** `b8be64c` (pushed 23:23).

### 2026-12-01 22:05 · widened: axiom 2, each point's clock becomes a whole frame; core result, space stretches as clocks slow (C69)

- **Why:** asked "Should each point's clock become a whole frame?", Brennan: "Make it a frame".
- **Fixed:** clocks alone left space flat, so light bent half as much as measured (4.4.29.18, 4.4.29.20). With frames
  synced at the cheapest fair cost, space stretches as much as clocks slow (γ = 1): light bends 1.751″ at the Sun's
  edge and Mercury turns 42.98″ a century, nothing tuned, without the rate × length patch.
- **Broke or put at risk:** the derivation assumes the sync doesn't charge for sliding points around. That is a working
  assumption, not part of the axiom; in four dimensions it is still borrowed (C81, 4.4.29.31).
- **Affects:** AXIOMS sections 1, 2, 3, 5; C69;
  [4.4.29.21](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md).
- **Commit:** `2b75278`.

### 2026-12-01 20:54 · renamed: "the law" → axioms and core results

- **Why:** Brennan: "I don't want to use the word law anymore... It's just a little too muddy."
- **Fixed:** clearer words. Axioms are the starting assumptions; core results are the path from them to what we
  observe; a core result proved in Lean is a core theorem.
- **Broke or put at risk:** no rule changed. Older pages still say "the law" or "the operation"; Lean names and folders
  keep "law".
- **Affects:** wording across the repo; docs/LAW.md became docs/AXIOMS.md in the same commit.
- **Commit:** `20b9dd0`.

### 2026-12-01 20:08 · added: axioms 2 and 3, local clocks with no shared clock, synced so they tend to agree

- **Why:** Brennan: "let's move it to local uh, local turns. And no shared clocks. But a synchronization process
  that... tends for them to be shared", then "it tends for them to be the same, not shared."
- **Fixed:** a rate sync of local clocks makes clocks run slow near a mass and gives a 1/r² pull, tides and PPN β = 1
  (4.4.29.18). A shared clock was ruled out: it screens the pull to a short range.
- **Broke or put at risk:** clocks alone leave space flat, so light bends half as much as measured (fixed by the frame
  widening at 22:05). Whether the sync is a rate sync or a phase sync is left open.
- **Affects:** AXIOMS sections 1, 2, 5, 6;
  [4.4.29.18](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md).
- **Commit:** `e85863e` (pushed 20:35; it also made docs/LAW.md, the page now called AXIOMS.md).

### 2026-11-25 · start: axiom 1, the operation a ∘ₖ b = a + b + k·ab

- **What:** the operation with its dial k and the lift (slopes multiply) was the whole theory at the first public
  release, v0.1.0. It is unchanged since; the quaternion and matrix levels were always inside it (0.4.4).
- **Commit:** *unconfirmed* (before this repo's history; released as v0.1.0, DOI 10.5281/zenodo.24539305).
