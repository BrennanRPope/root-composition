# Axiom change log: every change to the axioms and the core results

A running list, newest first, of each change to the axioms or the core results: what changed, why, what it fixed and
what it broke or put at risk. Like commit messages, but for the theory's rules. Started Dec 2, 2026, once versions
stopped tracking every change: rules change often, and without a record it is easy to lose track of which rules were
in force, what each change fixed and what it broke.

[AXIOMS.md](AXIOMS.md) says what the axioms and core results are now; this page says how they got there.
[CHANGELOG.md](../CHANGELOG.md) groups changes by release; axiom changes no longer raise the version by themselves. Since Dec 15, 2026, axiom changes go to main when they are ready, with no version change, and a release comes only when there is a result worth announcing, approved by the maintainer.

**Adding an entry.** Every change to the axioms or the core results (added, widened, flagged, unflagged, retired,
swapped, renamed) gets an entry here in the same push as the change to AXIOMS.md, on top of the list. Fill in each line;
write "none known yet" rather than leaving one out. Times are UTC. Anything not confirmed from the repo is marked
*unconfirmed*. Results tested and not added are not entries: they live in AXIOMS.md sections 4 to 6.

---

## Jan 2, 2027: three sentences on the axioms page brought up to date, and what *Number systems in physics* rests on

- **What changed:** sentences that say what rests on what, or what is adopted. No axiom, core result, named reading or proposal changes.
  1. *Assumptions of the physics:* core result 2.11, a pull as a meeting with the neighbours, is now listed from 2b, 2c and 3a with the named reading *a hidden order*. It was still listed from 2b, 3a and 1b. "Nothing else is assumed" now says "beyond the named readings of section 1".
  2. *The proposal on what a point's time is:* "Nothing on it is adopted" is now "Nothing else on it is adopted".
  3. *The proposal on a pull on the time each clock shows:* 2.11 would have no proof that the pull is straight with part (1) "and neither a hidden order nor (2)". It said "with (1) alone".
  4. *Number systems in physics* (C144, a position) is listed from turns as multiplications (C119) and a frame's tick as a turn (C121), in its entry, in its list of supports and in the audit's row for core result 2.3. It was listed from axiom 6, now core result 2.11.
- **Why:** 2.11 has rested on *a hidden order* since Dec 29, 2026, and *what an event is* was adopted from that proposal (decided the same day). These sentences still said what held before.
  C144's "axiom 6" was the rule as it stood until Dec 15, 2026, turns as multiplications together with the tick, and was read as the pull, which became 2.11. The reading never uses the pull; the tick it uses does rest on 2.11.
- **What it fixed:** the page no longer gives 2.11 two different bases, or its proposal page two different marks.
- **What it broke or put at risk:** none known yet.
- **Pages and claims affected:** docs/AXIOMS.md; C144, which now lists C119 and C121 among what it depends on, with its sources and its promote note reworded (nothing rests on C144, so no circle); docs/PHYSICS-WITHOUT-TUNING.md (one sentence) and page 3.3.3.4.24 (two); the pictures axioms_tree.png and one_job_each_math.png. In Lean, one comment and no statement.
- **Commit:** this push.

## Jan 1, 2027: the crowd rule in new words, link by link, still under review

- **What changed:** the wording of one proposal under review. Nothing is adopted. The axioms and the core results are what they were.
  1. *The crowd rule* said: a thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it. It is now two sentences. *Arrow:* a thing has an arrow at each place and moment, read against the zero there. *Alike:* take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there.
  2. *Beside it,* "a tick turns the arrow" is now *Tick:* carried along the road that a thing goes, its arrow turns with its own ticks.
- **Why:** the old rule did two jobs. And it compared arrows at different places outright, which axiom 2b doesn't allow, since no zero is shared. *A tick turns the arrow* had the same fault.
- **What it fixed:** how an arrow at one place is compared with one at another, on a level and for plain turns. New zeros change nothing in the new words, and the old ones can fail then (in Lean). Half of the point on finitely many points: the rule can be said on them.
- **What it broke or put at risk:** nothing proved. On a level, read from zeros that fit, the new words are the old ones, so the proofs that take the old ones as hypotheses stand as they are. Newly listed as open: a link's turn can depend on the thing, as round a magnet. Still open: why the arrows are alike, how a particle passes from point to neighbour, and a crowd that is bounded.
- **Pages and claims affected:** docs/AXIOMS.md (Under review); new page 4.1.7.11, in Lean; the words on pages 4.1.7.8, 4.1.7.8.2, 4.1.7.9 and 4.1.7.10; supporting claims K842 to K845 (words) and K849 (new). No row in docs/claims.csv and no Reality Check score rests on it.
- **Commit:** this push.

## Jan 1, 2027: what an event is, adopted as a reading (decided Dec 29, 2026)

- **What changed:** sentence 1 of the clock proposal is adopted by the maintainer, by itself and in the words it had: an event is shared by two or more points, each a neighbour of the others, and it is the same event for each of them. It stands with the
  named readings of Part II, section 1, as *what an event is*. The proposal keeps sentences 2 (time) and 4 (pull) under review, and its costs now say which sentence brings them.
- **Adopted text around it:** the wording of *the log is made of events* and of *each event has an action* stays. Notes beside them get one sentence each: it takes two or more points, and how a path takes part is open; a tick that no neighbour takes part in isn't an
  event; and a tick, the one known amount, is an event only with a second point.
- **Why:** the log is read as made of events, and nothing said how many take part in one. It is a reading and not an axiom, since the axioms speak of updates and nothing rests on it.
- **What it fixed:** *event* has one meaning where the growing log is read. No theorem, claim or core result rests on it.
- **What it broke or put at risk:** no clash with an axiom, a core result or another adopted reading as they are worded. *A cost, weighed by the maintainer before this went in:* on a line, a square grid or a cubic grid every event is between exactly two points, since no two
  neighbours of a point are neighbours of each other there. A tick that takes in all of a clock's neighbours is then several events and not one. *Open:* how a particle takes part beyond the points it is on; whether a clock's tick is an event; and the pages with an event of one party, listed beside the reading. Reading places as properties of events (under review) gets harder, since an event is said
  by its points now.
- **Pages and claims affected:** docs/AXIOMS.md (Part II sections 1 and 4, the audit, Under review, and the picture axioms_map.png); pages 3.3.3.4.13, 3.3.3.4.35 and 3.3.3.4.40 (notes on status, no result changes); docs/DECISIONS.md, INDEX.md, docs/TREE.tsv,
  docs/INTUITIONS.md, docs/NAMING-COLLISIONS.md. No row in docs/claims.csv, and no Lean.
- **Commit:** this push.

## Dec 31, 2026: *a far step that adds* asks for less, and core result 2.16 with it

- **What changed:** the wording of one named reading, and of the core result that rests on it. The numbered axioms are what they were.
  1. *A far step that adds* said: far away, a step can turn two pages of arrows into their sum and their difference. It says now: far away, a step can add up two pages of arrows, so much of each. Neither amount is nought, and together they don't make exactly one whole. The name stays.
  2. *Core result 2.16* takes that far step, a·u + b·v with whole numbers a and b, neither nought, and a + b not one, in place of (u + v, u − v). Its conclusion stays word for word: fixed shares, no rest, and with the squares kept, columns at right angles and equally long.
  3. *Any two pages can share a table* keeps its wording. Its note on two blank pages gave a reason that holds only for the sum and the difference; it gives one now that holds for any true mix. By hand, on page 3.3.3.4.24.
- **Why:** the sum and the difference were more than the proof needs. Any true mix of two pages does the same work, and a reading put in by hand should ask for as little as it can.
- **What it fixed:** half a clock's tick has such a mix in one of its two rows. So once it is settled how a path's arrow is made from clocks, it would supply the reading itself, and not something else in its place.
- **What it broke or put at risk:** nothing proved. One extra is narrower: that sizes alone are enough is proved for the sum and the difference only. For another mix it can fail: a rule that always writes 7 shows the same sizes in both orders against the amounts −2 and 1. Read with
  signs, as *a hidden order* has it, it is caught. The reading is still put in by hand, and it still doesn't say why arrows add. *Not exactly one whole* can't be dropped: a far clock that coasts has the amounts 2 and −1, and lets a rest stay.
- **Pages and claims affected:** docs/AXIOMS.md (Part II section 1, core result 2.16); C152; supporting claims K720 and K722; pages 3.3.3.4.5 and 3.3.3.4.24, with the Lean for a true mix (`FarStepAndRest.order_hidden_from_true_mix_if_and_only_if_shares`). Core result 2.11 doesn't use the reading.
- **Commit:** this push.

## Dec 29, 2026: the crowd rule, a proposal under review

- **What changed:** one new entry under review: a thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it. The entry also says what rests on what: first, that there are arrows; on that, side by side, this rule and that a tick turns the arrow; and the result on both. Nothing is adopted. The axioms and the core results are what they were.
- **Why:** the two-target acceptance test rests on it. The test asks one count of ticks for two measured numbers, the gain of a higher clock and the phase of a neutron on a high and a low road. The count on main didn't hear the
  height and failed both. First a sentence was let in on trial, that a thing left to run takes the road on which it counts the most ticks. Then that sentence was shown to follow, for the roads of the test, from the crowd rule, and the rule took its place.
- **What it fixed:** nothing adopted. The test is passed in part: both numbers come out, but only with this rule, which wasn't among the pieces allowed at the start.
- **What it broke or put at risk:** nothing proved. How the rule goes with the adopted reading that a particle passes from point to neighbour is open, and so is a crowd that is bounded. Open too: how arrows at different places are compared, since by axiom 2b no zero is shared, and how an arrow at every place goes with finitely many points (axioms 1a and 2a), where it can hold only as a limit.
- **Pages and claims affected:** docs/AXIOMS.md (Under review); new pages 4.1.7.8, 4.1.7.8.1 and 4.1.7.8.2, in Lean. No row in docs/claims.csv and no Reality Check score rests on it.
- **Commit:** this push.

## Dec 29, 2026: "no last event" withdrawn from the clock proposal, and a correction to points that come and go

- **What changed:** two proposals under review. Nothing adopted changes.
  1. *The clock proposal* loses its sentence 3, "no last event: every point has an event, and after each another". It is kept as history. Sentences 1, 2 and 4 stand word for word and keep their numbers.
  2. *The proposal on free points* keeps its three parts word for word. The note that it clashes with sentence 3 goes. What it says of a rest is corrected: coming and going isn't enough by itself to be rid of one.
- **Why:** the two couldn't both be adopted. A trial on paper weighed them: each side was argued, and then a ruling was made. The maintainer had left the choice to it, and it ruled that this one goes. "Every point has an event" says next to nothing, since a point with no event isn't in the log. "After each another" is a promise
  that no finite log can show or break, and nothing uses it.
- **What it fixed:** the clash. That no point is without neighbours is axiom 2a's and needs no new sentence. That each point shares an event with one is no longer said, and is listed as open.
- **What it broke or put at risk:** nothing proved. A guard is lost: clocks can stall again, as three linked clocks that agree do if events happen only where clocks differ. Which events come next is listed as open. For the free points, a point
  with two or more events has a motion of its own, so such points, where they are the same everywhere and finitely many to a region on average, favour some motion, which is a rest. No axiom gives that condition, and two ways out without
  it are named on docs/AXIOMS.md (*no wind*). Points with one event each escape it too, but links between them bring a direction back if each has finitely many (known).
- **Pages and claims affected:** docs/AXIOMS.md (Under review, Withdrawn). No row in docs/claims.csv, and no Lean.
- **Commit:** this push.

## Dec 29, 2026: what a point is and what a particle does, adopted as readings; that the points stay, withdrawn; points that come and go, under review

- **What changed:** the proposal in two parts of Dec 28, 2026 leaves "Under review" by the maintainer's decision, and a new one enters.
  1. *What a point is, adopted:* a point is a unit of the grid and not a particle.
  2. *What a particle does, adopted:* a particle passes from point to neighbour.
  3. *That the points stay, withdrawn.* It was the second half of part 2. It moves to "Withdrawn proposals, kept as history", with the whole two-part entry as it stood.
  4. *New, under review,* in three parts: free points come and go; a particle is a knot in the points; a particle takes some points with it. Nothing of it is adopted or tried.

  The two adopted ones stand beside axiom 2a as readings and not axioms. The axioms and the core results are what they were, and 2c's words don't change.
- **Why:** the axioms start from points and didn't say whether a point is a particle, or what a particle does on them. That the points stay isn't held, and it asked for a grid that stands still, which sits badly with 2c. The
  new proposal says what is held in its place.
- **What it fixed:** *point* has one meaning. That a particle passes only from point to neighbour follows from locality (3a) with two conditions named there, by hand, for a pattern on points and links that don't change; where they change, it says something of its own. No
  proof, claim or core result rests on either reading.
- **What it broke or put at risk:** nothing proved. Open with the two readings: what a particle's own time counts, what holds a particle together on its way, and where new points come from when space grows. The new proposal clashes with
  sentence 3 of the clock proposal (no last event), and asks 2a and 3a to say how points and links change. Its entry lists the tests it has to pass.
- **Pages and claims affected:** docs/AXIOMS.md (Part II sections 1 and 4, the audit, Under review, Withdrawn, and the picture axioms_map.png); page 4.1.7.7, renamed from *points-stay* to *a-particles-age*, which says now what its
  ages need in place of points that stay; docs/DECISIONS.md, INDEX.md, docs/TREE.tsv, docs/INTUITIONS.md, docs/NAMING-COLLISIONS.md. No row in docs/claims.csv, and no Lean.
- **Commit:** this push.

## Dec 29, 2026: core result 2.11 rests on a hidden order, and 2.16 is new

- **What changed:** five things on AXIOMS.md, adopted by the maintainer.
  1. *A named reading, a hidden order:* of two steps far apart, neither is first, not even in what the two share. It has three parts: a shared step, every page, no first.
  2. *A named reading, a far step that adds,* put in by hand: far away, a step can turn two pages of arrows into their sum and their difference.
  3. *A named reading, any two pages can share a table:* any two pages of arrows, of any length, can stand in one table that two far ends share. It is proved for pages of two whole numbers each, and put in by hand for longer ones.
  4. *Core result 2.11,* a pull is a meeting, rests on the first reading, with own motion (2c) beside own zero (2b) and locality (3a), in place of *ensemble additivity*. The form of the pull is the same, word for word.
  5. *Core result 2.16,* a step on arrows whose order is hidden takes fixed shares, is new. It rests on all three readings.

  The proposal behind it, one result with two halves (Dec 26, 2026), leaves "Under review". *Ensemble additivity* stays a named reading that no core result rests on.
- **Why:** it is the likeliest picture of what the theory is after, one root under both the quantum and the relativity side. It is adopted as that, and not because it is derived.
- **What it fixed:** 2.11 speaks of single numbers, which is how axioms 3b and 3c use it; its proof used to let the pull act on an average that no clock need show. It holds for any finite number of neighbours, on whole numbers. Quantum
  theory's side has a core result beside it, by the same theorem.
- **What it broke or put at risk:** nothing adopted. For a clock's tick the new condition is exactly as strong as the old one (C165), so it is a trade and not a gain. Four things have no reason yet: why two far-apart clocks would share
  a step, why each would tick on every page of what they share, why a far step would add, and why any two pages longer than two whole numbers could share a table. Two far steps whose order shows in what they share would count against it. Two working pages lean on *ensemble additivity* and name it
  themselves now: 3.3.3.4.1, for uneven pairs, and 4.5.6.2, for counts that follow an average.
- **What was corrected on the way:** one shared step is enough for a straight pull only if the order stays hidden with it at each of three places in turn: left, right and now here, each against before there. Core result 2.16 was first drafted as needing only the first two readings; its proof uses every two pages of arrows, and the meetings
  proved so far make them all only for pages of two whole numbers each. The introduction of section 2 said that 2.9 and a corollary of 2.10 rest on 2.11. They don't.
- **Under review, changed in wording:** *a pull on the time each clock shows* (the kept squares) asks for less now, since 2.11 speaks of single numbers: left to derive are pushes that are returned, and nothing pulled when all clocks agree. *An event's
  action turns the arrow* names the hidden order where it named ensemble additivity.
- **Pages and claims affected:** docs/AXIOMS.md; claims C121, C152 and C165; pages 3.3.3.4.1, 3.3.3.4.5, 3.3.3.4.21 to .25, .27, .34, .36, .37, .39, 4.4.36 and 4.5.6.2; README.md; the lists and the two pictures of the axioms. Comments
  only in Lean: no theorem is new or changed.
- **Commit:** this push.

## Dec 29, 2026: what a point is and what a particle does, under review

- **What changed:** AXIOMS.md's "Under review" section has a new proposal, dated Dec 28, 2026, in two parts: a point is a unit of the grid and not a particle; and a particle passes from point
  to neighbour, and the points stay. Nothing is adopted, and no axiom, core result or adopted reading changes.
- **Why:** the axioms start from points and don't say whether a point is a particle, and the word *clock* is used for things at places and for things that travel.
- **What it would fix:** *point* gets one meaning, the one that the hunt's pages on kept turns, waves and knots already use.
- **What it would break or put at risk, if adopted:** nothing proved. It would leave open whether a particle has a frame of its own, and so whether core result 2.6's moving clock gives its time, and it sharpens the open question of a grid at rest
  beside axiom 2c. The words and the picture of 2c would change. The entry sets old and new side by side.
- **Pages and claims affected:** docs/AXIOMS.md (Under review), page 4.1.7.7 (new). No row in docs/claims.csv, and no Lean.
- **Commit:** this push.

## Dec 29, 2026: four sentences on event, time and pull, under review

- **What changed:** AXIOMS.md's "Under review" section has a new proposal, dated Dec 28, 2026, in four sentences: an event is shared by two or more points and is the same for each; a point's time is
  how many events it has shared in; no event of a point is its last; and a pull changes how often a point's events happen, counted against a neighbour's events. Nothing is adopted, and no
  axiom, core result or adopted reading changes.
- **Why:** the axioms use the word *clock* and don't say what one is. The proposal says what a point's time counts, and leaves *clock* as whatever shows that number.
- **What it would fix:** time gets a meaning that needs no clock beforehand and no shared now. That no point is alone would follow from the first and third sentences.
- **What it would break or put at risk, if adopted:** 2.11's straight pull on time from every start, for events between pairs, on two clocks alone, a line, a square grid and a cubic grid; a rate that is a clock's own; the clock as the source of
  2.9's quarter turn; 2.6 and 2.8, until a frame's clock part is worked out from counts; the one amount that is known, a clock's tick as one mark. The wording of 2b, 3b and both readings of the event
  log would change. The entry sets old and new side by side.
- **Pages and claims affected:** docs/AXIOMS.md (Under review), page 3.3.3.4.40 (new). No row in docs/claims.csv, and no Lean.
- **Commit:** this push.

## Dec 28, 2026: proposed axiom 8 and proposed wall inertia withdrawn

- **What changed:** two proposals leave AXIOMS.md's "Under review" section by the maintainer's decision and move to a new section, "Withdrawn proposals, kept as history", word for word
  as they stood: *proposed axiom 8*, a tick turns as much as it walks, and *proposed wall inertia*, a wall between cells has a mass of its own. Neither was ever adopted, so no
  axiom, core result or adopted reading changes. The number 8 isn't used again. The rule for proposals under review on AXIOMS.md says now where a withdrawn one is kept and that results resting on it are marked "withdrawn".
- **Why:** axiom 8 fits only the charged leptons it was built on; both quark families and the neutrinos miss, and with the quotient at two thirds and the phase at two ninths the muon
  misses by about one part in a hundred thousand. Wall inertia is one number for each wall, chosen by hand and derived from nothing yet.
- **What would bring them back:** for axiom 8, a reason for the turn. For wall inertia, a reason for what holds a wall together.
- **What it fixed:** fewer open assumptions. The pages also say now what a wall is: the border between two neighbouring cells, and not the operation's own wall at −1/k, which is light speed.
- **What it broke or put at risk:** nothing adopted. The rounds of page 4.4.29.32.1.4 that rest on either proposal are kept as history: 49 to 51, 53, 54, 56, 59 to 64, 67 to 69 and 78
  to 102, in whole or in part.
- **In the same push, wording only:** what is said around the two readings of the event log and the turn is more exact (a clock's mark is the unit, and how big it is as a turn is put in;
  without the turn an amount does nothing to an arrow; a whole number of turns, or an arrow that is nought, gives no tie). What was adopted and what is under review stay as they were.
- **Pages and claims affected:** docs/AXIOMS.md; page 4.4.29.32.1.4 (headings, labels, assumptions, the head of its scripts) and its Lean file's comments; page 6.3.1;
  docs/supporting-claims.tsv (K603, K605, K609 to K611); docs/INTUITIONS.md; docs/PARKED-LEADS.md; docs/DECISIONS.md. No row in docs/claims.csv.
- **Commit:** this push.

## Dec 28, 2026: two readings adopted, the log is made of events and each event has an action; the proposal behind them split

- **What changed:** two pieces of the reading proposed on Dec 27 are adopted by the maintainer, as readings and not axioms. *Part one* moves from AXIOMS.md's "Under review" section to the named readings of
  Part II, section 1, in the words it had: the log is made of events; an event says what happened, who took part is a property of it, and of those who took part none
  comes first; one participant's record is a view. *Part two* is split into two halves. The first, *the amount*, is adopted too: each event has an action, an amount. The second, *the
  turn*, that an event's action turns the arrow that goes through it, stays under review by the maintainer's decision and gets an entry of its own. It is quantum theory's own rule, not derived;
  a reason why arrows add and cancel would help earn it. Part three, where and when are properties of an event, stays under review by the same decision, in an entry of its own; it would be ready once
  axiom 2a's points and neighbours can be rebuilt from events alone. That the action
  behind a reading counts each event once is no longer part of the proposal. It is stated as what adding up over events means. The axioms and the core results are what they were.
- **Why:** most pages about the growing log read it this way already. The reading gives them one name for it, and pages about clocks can start from events that clocks share.
  Part two did two jobs in one, and its older text had only the first in its main sentence. The turn is where quantum theory's rule comes in, and it isn't derived.
- **What it fixed:** nothing in a proof. No theorem, claim or core result rests on either reading.
- **What it broke or put at risk:** no clash was found with an adopted axiom or a core result. Three places to watch, now written beside the reading:
  (2a) points and neighbours are still where the physics starts, and the reading doesn't build them out of events; (2b) each point still reads its own view against its
  own zero; (3a) an update at a point changes no other point, so an event that two points take part in has to be read as an update at each of them. No page works
  out yet what one event between two points writes at each. What "take part" means is still open: the pages take it that a neighbour that is only read doesn't, and the reading
  doesn't settle it. The reading also speaks of a growing log, and that the universe is one is claim C25, still open.
  With the amount, one amount is known, a clock's tick, which counts as one mark. The amounts of a collision and of a shared event, sizes and signs, are put in by hand,
  and until the turn is adopted or derived the amount has no work to do for arrows.
- **In the same push, wording only:** the proposal for 2.11 below says that no whole-number strength *but nought* has a floor in three directions, and that its line on
  weight times strength is by numbers, not in Lean.
- **Pages and claims affected:** docs/AXIOMS.md (Part II sections 1 and 4, Under review, and the picture axioms_map.png), page 3.3.3.4.35 and what quotes its status
  and its parts (page 3.3.3.4.37, INDEX.md, docs/TREE.tsv, docs/INTUITIONS.md, docs/NAMING-COLLISIONS.md, docs/shared-pieces-files.tsv, the head of its Lean file). No row in docs/claims.csv.
- **Commit:** this push.

## Dec 28, 2026: a proposal for core result 2.11, a pull on the time each clock shows, listed under review

- **What changed:** AXIOMS.md's "Under review" section now holds a proposal for core result 2.11 in two parts, the second built on the first: (1) a pull acts on the time each clock shows, and not on an average; (2) an update keeps the
  squares, the motions squared plus strength times stretch now times stretch before. No axiom, core result or adopted reading changes.
- **Why:** 2.11's proof lets the pull act on an average that no clock need show, and axioms 3b and 3c speak of what clocks show.
- **What it fixed:** nothing yet, being a proposal. If adopted, (2) would stand in for the named reading *ensemble additivity* until it is derived, and it asks more: no rest, every clock counted the same in the total, and equal strengths at both ends of a link.
- **What it broke or put at risk:** nothing yet. If adopted, 2.11 would lose its rest, which the size tick uses for content, and strengths that differ at the two ends of a link.
- **Pages and claims affected:** docs/AXIOMS.md (Under review), page 3.3.3.4.39 (new). No row in docs/claims.csv, since none may rest on a proposal.
- **Commit:** this push.

## Dec 27, 2026: a proposed reading, the log is made of events and holds their actions, listed under review

- **What changed:** AXIOMS.md's "Under review" section now holds a proposed reading, in three parts to be taken or left one by one: (1) the growing log is made of events, those who
  took part are properties of an event and none comes first, and one participant's record is a view; (2) each event has an action in the physics sense, and the action behind a
  reading counts every event behind it once; (3) where and when are properties of an event too. No axiom, core result or adopted reading changes.
- **Why:** 3.3.3.4.34 found that a straight pull between clocks needs a step that two far-apart clocks share, and a log kept clock by clock has none.
- **What it fixed:** nothing yet, being a proposal. Page 3.3.3.4.35 proves, without it, that such a step comes out in one small log whose shared events have sizes, signs and places put in
  by hand, and between two clocks that meet three times, one step apart at the second meeting and level at the third.
- **What it broke or put at risk:** none known yet. Part (3), places as properties of events, isn't squared with axiom 2a's points.
- **Pages and claims affected:** docs/AXIOMS.md (Under review), page 3.3.3.4.35 (new). No row in docs/claims.csv, since none may rest on a proposal.
- **Commit:** this push.

## Dec 26, 2026: a proposal for core result 2.11, one result with two halves, listed under review

- **What changed:** AXIOMS.md's "Under review" section now holds a proposal that core result 2.11 become one result, that a
  far step leaves a rule only fixed shares and a rest, with a readings half (today's pull) and an arrows half. No axiom or
  core result changes: 2.11 keeps its text, its named reading and its place.
- **Why:** 2.11 was looked at as two results, one for clocks and one for arrows. Each alone would serve one theory only,
  and the two turned out to have one short proof under them.
- **What it fixed:** nothing yet, being a proposal. It would give 2.11 a proved result on the quantum side.
- **What it broke or put at risk:** none known yet. If adopted, the bridge to averages over many runs has to be made.
- **Pages and claims affected:** docs/AXIOMS.md (Under review), page 3.3.3.4.24 (new), docs/shared-pieces.tsv. No claims row,
  since none may rest on a proposal.
- **Commit:** this push.

## Dec 25, 2026: complex values and threads rest on turns as multiplications, not on core result 2.11

- **What changed:** AXIOMS.md (2.9, the entanglement corollary under 2.10, the corollaries of 2.11, core result 2.5's note in Part I,
  the retired axiom 4 entry in Part II section 1, and sections 4 and 5) now says
  that complex values (C82) and entanglement's threads (C98) rest on turns as multiplications (C119, from axiom 2b) and core
  results 2.13 to 2.15. Before, it said core results 2.11 and 2.13 to 2.15. No axiom or core result is added or retired, and no statement changes; 2.9's heading and first
  sentence do change in what they say it rests on.
- **Why:** until Dec 15 axiom 6 held two statements, that turns are multiplications and that a pull is a meeting. The first
  became C119 and the second became 2.11. Both results use the first, and their "axiom 6" was carried over to the second.
- **What it fixed:** a circle on paper. 2.11 (C121) uses C120, which uses C105, which uses C82. C82's sentence also named C120; it now
  names core results 2.13 to 2.15 (C146 to C148), which are what it uses. No Lean proof was ever in a circle.
- **What it broke or put at risk:** none known yet.
- **Pages and claims affected:** C82 now also uses C119 and C146 to C148; C98 also C119 and C120; C119 no longer lists C112, an
  earlier route that its proof doesn't need. A claim's row may use only rows above it, so in docs/claims.csv C119 and
  C146 to C148 moved above C82, and C98 below C120. The same words on the pages that quote them.
- **Commit:** this push.

## Dec 25, 2026: AXIOMS.md in two parts, the mathematics and the physics

- **What changed:** AXIOMS.md now has Part I, Root Composition (the mathematics: axiom 1 and core results 2.1 to 2.5 and 2.12),
  and Part II, Causal Composition (the physics built on it: axioms 2 and 3, the two named readings, the proposals under
  review and core results 2.6 to 2.11 and 2.13 to 2.15). Corollaries that read a math core result as physics moved to Part II,
  under their own heading. Every axiom and core result keeps its number and its wording, word for word; none was added,
  retired or changed in meaning.
- **Why:** the mathematics should stand on its own, whatever becomes of the physics, and a reader should see at once which
  results rest on an assumption about nature.
- **What it fixed:** the Lean library had a few places where a math page used a physics page; those facts now live on the math
  side. Claim C123 (exact arithmetic on fractions) listed two physics claims it doesn't use; they are off its list.
- **What it broke or put at risk:** the numbers no longer run straight down the page (Part I skips from 2.5 to 2.12). None
  known otherwise.
- **Pages and claims affected:** docs/AXIOMS.md and its two pictures; the new page docs/MATH-AND-PHYSICS.md; C123. The Lean
  library became two packages, lean-library and lean-causal-composition, with theorem names unchanged except for the plain
  algebra of flips on pairs (`FlipsOnPairs`), taken out of `LeaningHelix.Zigzag`.
- **Commit:** this push, Dec 25, 2026.

## Dec 22, 2026: the three union corollaries of 2.4 proved in the core library, without Mathlib or choice

- **What changed:** three corollaries under core result 2.4 (unions inside a universe are negative dials; every union is
  the operation at its overlap dial; measured infinite sets unite at the universe's dial) now point to proofs in the core
  library, `Lean_7_1_5_1__UnionsOnDials.lean`. All three come from one rule, that a size adds over sets sharing no point
  (`AdditiveContent`); counting finite lists is proved to be such a size. The sentence that one dial chains three sets only
  when the triple overlap is k²abc now has a proof (`size_union_three_on_dial_iff`); it had a counterexample and an
  expansion before. The table of pieces drops its two Mathlib rows. No axiom and no core result changed, and no version.
- **Why:** the corollaries rested only on the Mathlib copy, which uses choice, while the bar for the theory is
  constructive proofs in the core library.
- **What it fixed:** nothing in heading 2.4 but one kept bound rests on Mathlib (`op_infinite`, infinite cardinals, a
  statement about choice). The measured corollary no longer needs measure theory, limits or real numbers.
- **What it broke or put at risk:** the statements are not letter for letter the old ones. Sets are yes-or-no tests
  (every point can be asked), finite sets are counted along a list, and the measured form asks for finite additivity only,
  so it covers more sizes than a measure but says nothing about infinitely many pieces at once.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's note on negative dials, 2.4, the pieces table); page 7.1.5.1;
  proof index; no claims row (the three have no claim id).
- **Commit:** this push, Dec 22, 2026.

## Dec 21, 2026: proposed wall inertia listed under review; the two named readings named where they are used

- **What changed:** the wall inertia proposed in round 79 of page 4.4.29.32.1.4 is listed in AXIOMS.md's "Under review"
  section, beside proposed axiom 8, so every proposal under review is on one page; the round headings that use it
  (79, 80) and the one that uses axiom 8's radian per tick (49) carry the under-review mark. Section 4's entry for the
  old flagged axioms 6, 7b and 7c is retitled for the two named readings that replaced them, and claims C121 and C146
  to C148 and the README now name those readings where the results rest on them. The README's axiom summary now
  includes locality and the floor (3a, 3c), and it files the pull and the meeting under "partly derived". Wording only:
  the axioms, the core results and the proposals' text are unchanged.
- **Why:** an independent review (Dec 21, 2026) found the wall inertia unregistered, three headings unmarked, and the
  named readings stated in section 1 only, so a reader of the README, the claims or section 4 could miss them.
- **What it fixed:** the under-review status is applied the same way to both proposals, and the two assumptions behind
  2.11 and 2.13 to 2.15 are visible wherever those results are cited.
- **What it broke or put at risk:** none known yet.
- **Pages and claims affected:** docs/AXIOMS.md (Under review; section 4), README.md, docs/axioms pictures,
  docs/claims.csv (C121, C146 to C148), docs/supporting-claims.tsv (K609 to K611), page 4.4.29.32.1.4.
- **Commit:** this push, Dec 21, 2026.

## Dec 21, 2026: proposed axiom 8 (under review): its round 69 test and a sharper lepton test recorded

- **What changed:** docs/AXIOMS.md now records, under proposed axiom 8, that the proposal failed the check it was not
  aimed at (round 69 of page 4.4.29.32.1.4: both quark families and the neutrinos' ratio of splittings miss, so its
  advance prediction is already excluded), and a sharper test on the charged leptons: with Koide's quotient exactly two
  thirds and the phase exactly two ninths, the muon-to-electron mass ratio comes out 206.77032 against a measured
  206.768283, about one part in a hundred thousand off. Round 49's ninths are labelled a lemma plus two readings. The
  proposal's wording, its status (under review) and the axioms in section 1 are unchanged; whether it stays under
  review or is withdrawn is the maintainer's decision.
- **Why:** an independent review (Dec 21, 2026) found the axiom page still said the proposal was waiting for an
  unaimed check after round 69 had run one, and that round 69's lepton band let the quotient float.
- **What it fixed:** the axiom page matches what the rounds found; a reader weighing the proposal sees its tests.
- **What it broke or put at risk:** none known yet. The lepton check uses pole masses with no running, as the page
  does; a different mass definition would need its own check.
- **Pages and claims affected:** docs/AXIOMS.md (proposed axiom 8); page 4.4.29.32.1.4, rounds 43 and 69; no claims
  row (none rests on the proposal).
- **Commit:** this push, Dec 21, 2026.

## Dec 21, 2026: new status "under review"; proposed axiom 8 brought to main under it

- **What changed:** a new status, **under review**, defined once in AXIOMS.md (section "Under review: proposed axioms,
  not adopted"): a drafted proposal on main that is readable and testable but not adopted, not counted among the
  axioms, holding up no core result, claim, README headline or Reality Check score, and passing its status on to every
  result that uses it. The proposed axiom 8 (a tick turns as much as it walks), kept on the branch
  `claude/project-thread-grdfdh` since Dec 20, is brought to main under it, with rounds 50 to 66 of page 4.4.29.32.1.4.
  The axioms in section 1 and their number are unchanged.
- **Why:** the maintainer's decision that drafted proposals should live on main, with a status that says they are not
  yet adopted, rather than on branches where they are hard to find and build on.
- **What it fixed:** the proposal and the results built on it (the radian walk, the two ninths cross term, the
  free-and-bound, triality and charge-as-turn rounds) can be read and checked from main; the status is reusable for any
  later proposal.
- **What it broke or put at risk:** a reader could take a result under review for an adopted one; every such result
  carries the words "under review" in its heading and doc comments to prevent that. The proposal remains a forced fit:
  an independent review (Dec 21, 2026) found the one-dial reading of the two ninths does not hold as stated, and round
  64 found no single reading of the hand gives both one radian and two ninths.
- **Pages and claims affected:** AXIOMS.md (new section; axiom 8 moved there from section 1's history),
  page 4.4.29.32.1.4 (round headings), docs/INTUITIONS.md, docs/DECISIONS.md, CONTRIBUTING.md; supporting claims
  K603 to K613 (none is a core claim).
- **Commit:** the merge of `claude/project-thread-grdfdh` into main, Dec 21, 2026.


### 2026-12-20 · proposed, on a branch, reworded: axiom 8, a tick turns as much as it walks

- **What changed:** the proposed axiom 8 on the branch `claude/project-thread-grdfdh` is reworded from "one tick turns a
  hand by one radian" to "in one tick the tip of a hand walks a distance equal to the hand's length". Main is
  unchanged.
- **Why:** on the maintainer's word, so that the axiom holds no number and the radian comes out of it.
- **What it fixed:** the radian is no longer put in: 64 small meetings walking one arm land inside cos 1's bracket
  (`OwnZeroTick.tangent_walk_lands_on_cos_one`, choice-free), and finer ones close in on one radian. Rounds 48 and 49
  follow as before in the limit, and with a finite number of meetings per tick from 270 on.
- **What it broke or put at risk:** the forced-fit concern is reframed, not removed: the ratio of one arm needs no
  number, but choosing it is still what hits the leptons' phase. The turn is still a limit, a constructive real.
  Rounds 20 to 23 are still unchecked against it (*unconfirmed*).
- **Pages and claims affected:** docs/AXIOMS.md (axiom 8, proposed); page 4.4.29.32.1.4, round 51; no claims row.
- **Commit:** on the branch, Dec 20, 2026 (not on main).

### 2026-12-20 · proposed, on a branch, not accepted: axiom 8, one radian per tick

- **What changed:** a proposed new axiom, 8: one tick turns each cell's own clock hand by one radian. Written into
  AXIOMS.md on the branch `claude/project-thread-grdfdh` only; main is unchanged until the maintainer decides.
- **Why:** rounds 42 to 49 of page 4.4.29.32.1.4 found that the charged leptons' Koide phase matches 2/9 of a radian,
  which no turn built from whole numbers or fractions can make, and that it follows from the clock and shift's equal
  ninths (round 49) and a meeting's two orders (round 37) once a tick turns a cell by one radian.
- **Credit:** the 2/9 phase and the tau mass it gives were noticed earlier in Koide's formula (Koide 1982; Brannen
  2006); the proposal would supply a reason, not the numbers.
- **What it fixed:** would make the leptons' phase, 2/9 of a radian, and with Koide's 2/3 the tau's mass (1776.97 MeV
  against 1776.86 ± 0.12) follow from the axioms plus three named readings.
- **What it broke or put at risk:** the first axiom that is not a count or a fraction (a limit, the operation
  compounded); found while aiming at a target, so a forced fit until an unaimed check passes; rounds 20 to 23's turns
  per tick are whole fractions of a turn and have not been rechecked against a radian tick (*unconfirmed* whether they
  change).
- **Pages and claims affected:** docs/AXIOMS.md (axiom 8, proposed); page 4.4.29.32.1.4, round 50; no claims row.
- **Commit:** on the branch, Dec 20, 2026 (not on main). Kept on the branch by the maintainer the same day, waiting for an outside check it was
  not aimed at.

### 2026-12-20 · core result 2.9: values are complex, now over the constructive reals with the step from a shared quarter turn in Lean

- **What changed:** core result 2.9 (C82) keeps its statement and status. Its Lean backing moved from fraction parts
  to the constructive reals of page 9.2.5.4.54 (brackets of the choice-free fractions of page 9.2.5.7) and is free of
  `Classical.choice`. Two pieces the page used to argue or only check are now proved: a quarter turn that commutes
  with every value and squares to −1 makes the complex numbers act as the values' scalars, for any ring of values
  (`complex_scalars_of_central_quarter_turn`), so no list of rival number systems is needed for that step; and two
  complex cells hide nothing from local reads, 16 of 16 (`WhyComplex.local_reads_see_every_joint_value`). The rival
  rungs are ruled out over the constructive reals (`WhyComplex.rungs_picked`).
- **Why:** to build complex numbers from the constructive reals in Lean, choice-free, and to close as much of 2.9's
  step from the axioms as can be proved.
- **What it fixed:** 2.9 no longer rests on core Lean's fractions (whose lowest-terms lemmas reach choice), on the
  Frobenius list of candidate number systems for the step to complex values, or on a numerical check for local
  tomography.
- **What it broke or put at risk:** none known yet. Still argued on the page, not derived: that each cell has a quarter
  turn with J·J = −1 (3.1.8's reading of the clock axioms, its algebra in Lean, its analytic steps checked) and that
  neighbouring cells' quarter turns agree exactly (axiom 3b read as exact agreement, section 5).
- **Pages and claims affected:** docs/AXIOMS.md (2.9 and the note on axioms 6 and 7's history); C82; pages 4.4.29.32
  and 9.2.5.4.54 (new).
- **Commit:** on main, Dec 20, 2026.

### 2026-12-20 · reworded: one name for the turn at every dial

- **What changed:** wording only; no axiom or core result changed in content, number or status. Axiom 2's note and core
  result 2.6 now say a change of frame multiplies by one value of the plane, a turn and a stretch, and that speed reads
  only the turn; 2.6 names Einstein's rule as the hyperbolic-turn case (familiar as a Lorentz boost) and Galileo's as the
  parabolic-turn case (a Galilean boost). The list of results the old wording gave now says "steps are multiplications
  ..., each a turn and a stretch" and "a frame's tick is one of those steps". The "Before (Dec 2 to Dec 15, 2026)" block
  is history and keeps its old wording ("turns at a cell are multiplications", "the plane a tick turns in").
- **Why:** the repo adopted one name for multiplication by a size-one value of the dial's plane, a turn at every dial,
  with its kind elliptic, parabolic or hyperbolic by the sign of k² − 4d (DECISIONS.md, NAMING-COLLISIONS.md). The
  axioms page called a frame change "a turn" though it multiplies by any value, size included, and named no kind.
- **What it fixed:** the axioms page now matches C119 (any value, a turn and a stretch) and the repo-wide naming.
- **What it broke or put at risk:** none known yet. Pages written before Dec 20, 2026 that say "turn" for the whole
  step, or "turn / shear / boost" for the kinds, read by the NAMING-COLLISIONS row.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 2's note, the list of results the old wording gave, 2.6). No
  claims rows.
- **Commit:** on main, Dec 20, 2026.

### 2026-12-20 · reworded: 2.13's definition names its assumption

- **What changed:** wording only. 2.13's definition said "a definition of the word, not a new assumption"; it now says
  the assumption is section 1's named reading, *meetings are combined picks*. Two citations that call complex values
  derived from 2.11 and 2.13 to 2.15 (section 4 of AXIOMS.md, LEADS.md) now add that those rest on the named readings,
  and page 4.4.29.32.1.3 says 7b and 7c follow with nothing assumed beyond 2.13's reading. 2.13 to 2.15 keep the
  "reframing" label; none is called derived.
- **Why:** a review of the disputed points of the Dec 19, 2026 review found the 7a to 7c move a real simplification
  (three axioms to one named reading plus a definition) but the content moved rather than disappeared, so "reframing"
  is the honest label, and 2.13's "not a new assumption" contradicted section 1's named reading. The maintainer
  approved the fixes.
- **What it fixed:** 2.13 no longer contradicts section 1.
- **What it broke or put at risk:** none known yet.
- **Pages and claims affected:** docs/AXIOMS.md (2.13, section 4), docs/LEADS.md, page 4.4.29.32.1.3. No claims rows
  (C146 to C148 already say "reframing").
- **Commit:** on main, Dec 20, 2026.

### 2026-12-19 · reworded: 2.11's assumption named, meetings' reading named, 3c's claims bounded

- **What changed:** wording only; no result, proof or status changed. (1) Core result 2.11 now names its assumption,
  ensemble additivity (a tick adds member by member over a far frame's readings), states that its local-tick input is
  the same statement as no signalling on the pair (`localPairTick_iff_steeredPairNoSignal`), and names Jensen's
  functional equation as its mathematical core; the Lean doc comment that said no signalling "is no longer an input"
  is corrected. (2) Section 1 gains "Named readings (not numbered)": *meetings are combined picks* (behind 2.13 to
  2.15) and *ensemble additivity* (behind 2.11), so the list of assumptions is complete on its face. (3) 2.15 and 2.10
  say which object is the joint state: the pair block of 2.13's record is the tensor product; the side corners are
  extra; that the pair block is the universal bilinear map is open. (4) Axiom 3c's note no longer says the strength is
  "exactly 1, a number not chosen to fit": the floor is the leapfrog stability bound (CFL) read as an axiom, it bounds
  the strength (at most 1 per link on a line, 1/3 in three directions, round 19) and doesn't pick it; strength 1 on a
  line is the marginal edge. Its mass-floor note now says those facts are short and about the field's own pairs.
- **Why:** an outside review (Dec 19, 2026) found the headline words stronger than the Lean: "no longer an input",
  "follows" and "not chosen to fit" where an assumption had been restated or a bound read as a value. The maintainer
  asked for its findings to be folded in, and approved merging the wording the same day.
- **What it fixed:** the assumptions behind 2.11 and 2.13 to 2.15 are named in section 1; 3c's note matches what is
  proved, including round 19's three-direction bound.
- **What it broke or put at risk:** none known yet. Two readings are now listed beside the axioms, so the list of
  assumptions is longer on its face, though no assumption was added.
- **Pages and claims affected:** docs/AXIOMS.md (section 1, 2.10, 2.11, 2.15, the pieces table); the Lean doc comment
  of `OwnZeroTick.pull_is_meeting_local`; pages 4.4.29.32.1.4 (round 16's result) and 4.4.29.18 (third pass); the
  axiom review. No claims rows.
- **Commit:** merged to main Dec 19, 2026 (branch claude/project-thread-grdfdh).

### 2026-12-19 · note widened: axiom 3c is the mass floor for the field's own pairs

- **What changed:** axiom 3c's note, not its wording. It said that 3c's floor might also be step 6's "one energy floor
  for every size of world" but that this had not been shown. It now says that for the field's own pairs (a kink and an
  antikink in the stretch between neighbours) it is shown, with the antiparticle's equal mass, and keeps open whether
  massive matter is made of those pairs.
- **Why:** the third pass on page 4.4.29.18 (Lean, choice-free) found that at rest the tick's kept quantity is
  n·Σ stretch², at least 0 on a line of any length exactly when 0 ≤ n, and that a kink and its antikink cost the same
  (`OneSignMass.field_floor_iff`, `field_pair_mass`, `kink_antikink_same`). Approved for main by the maintainer,
  Dec 19, 2026.
- **What it fixed:** for anything made of the field's own pairs, the sign of mass and the antiparticle's equal mass
  follow from 3c, so two of step 6's three assumptions are covered there.
- **What it broke or put at risk:** none known yet. The field's pairs are waves, not resting matter (`bump_moves`), so
  the step from them to massive matter is open; energy having weight stays a separate assumption.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 3c's note and the pieces table); page 4.4.29.18; proof index
  P0792 (K567). No claims rows.
- **Commit:** merged to main Dec 19, 2026 (branch claude/project-thread-grdfdh).

### 2026-12-19 · split: axiom 3b's direction becomes axiom 3c, a floor

- **What changed:** axiom 3b, "each update moves a point's zero toward its neighbours'", no longer gives the direction.
  It now says only that neighbouring zeros pull on each other (the pull is not zero). New axiom 3c: the quantity an
  update keeps has a least value, on a world of any size. Toward, not away, follows from 3c with core result 2.11
  (`OwnZeroTick.floor_iff_strength`), and with 3b the strength on whole numbers is exactly 1
  (`floor_whole_strength`).
- **Why:** the direction was assumed. Round 16 of the own-zero tick page (4.4.29.32.1.4, Lean, choice-free) found it
  follows from a floor on the tick's kept quantity, and that the same floor fixes the strength, so one plain
  principle replaces a chosen sign. Drafted Dec 19, 2026, at the maintainer's request, and merged the same day on the
  maintainer's approval.
- **What it fixed:** the pull's sign and strength are no longer chosen; strength 1 is round 2's magic step, a wave
  that moves one cell per tick.
- **What it broke or put at risk:** axiom 3 is now three parts, not two. 3c is new and not derived; the floor is shown
  needed on the checkerboard pattern only, and that it holds on every ring for strengths 0 to 1 is the standard
  leapfrog result, not proved here. Whether step 6's energy floor (sign of mass) is the same floor is not shown. With
  fractions for the strength the floor allows anything from 0 to 1, so the strength is fixed only on whole numbers.
  At strength 1 the floor is reached by a growing zigzag (`keptQ_magic`), so the floor stops runaway growth, not all
  growth.
- **Pages and claims affected:** docs/AXIOMS.md (axiom 3, the pieces table); page 4.4.29.32.1.4 round 16; proof index
  P0791 (K566). No claims rows.
- **Commit:** merged to main Dec 19, 2026 (branch claude/project-thread-grdfdh).

### 2026-12-18 · reworded: core results 2.9 and 2.10 cite what axiom 7 became

- **What changed:** wording only. 2.9's heading and text, 2.10's heading and its entanglement corollary, and section 4's
  space-dimensions line said "flagged axiom 7" or "axioms 7a to 7c"; they now cite core results 2.11 and 2.13 to 2.15,
  noting that these were axioms 6 and 7 until Dec 18, 2026. No result, proof or status changed.
- **Why:** axiom 7 had no part left after 2.15 (entry below), so "flagged axiom 7" was stale. A README review found it;
  the project fixes an inconsistency as soon as it is found (rule of Dec 17, 2026).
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
- **Why:** Dec 18, 2026, approved by the maintainer as the next step after 7b moved to 2.14. Round 14 had found the
  record keeps each cell (`partedRecord_keeps_left`, `partedRecord_keeps_right`), which is 7c for the pick.
- **What it fixed:** one fewer flagged axiom; with 2.13 to 2.15, everything axiom 7 said follows from one definition, a
  meeting is axiom 1's combined pick. It also answers round 3's Dec 5 correction (`four_flip`): the bare four-product
  record can't tell a pair from both flipped, but the pick's record can, through its side corners.
- **What it broke or put at risk:** 2.13 to 2.15 all rest on 2.13's reading of a meeting, so they stand or fall
  together, and that reading (nature's interactions are meetings in this sense) is now the one assumption where axiom 7
  was. 2.10's product now rests on 2b and 2.13 to 2.15. Bound kept: the record's count, one number, loses a cell at the
  absorbing value k·b = −1 (`count_absorbs_at_minus_inverse`, `count_loses_at_absorbing`), so results that read 7c on
  counts rather than records should be checked, *unconfirmed* whether any does. Claims row C148 added the same day,
  approved by the maintainer.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7c bullet and the independence bullet, the opening
  summary, the assumptions line, section 4's flagged-readings line, new section 2.15); round 15 on page 4.4.29.32.1.3;
  K565, P0790, C148; claims that cite axiom 7c (C120 and its dependents) now mean 2.15.
- **Commit:** merged to main Dec 18, 2026, approved by the maintainer.

### 2026-12-18 · moved: axiom 7b to the core results (2.14)

- **What changed:** axiom 7b, "meetings group", becomes core result 2.14, "Meetings group and turn with their cells".
  With a meeting as core result 2.13 defines it (axiom 1's combined pick), both of 7b's jobs are proved in Lean:
  brackets don't matter (`combine_groups`, `partedRecord_groups`) and a record turns the way its cells do
  (`record_turns_with_cell`, new). The number 7b stays empty; axiom 7 is now 7c alone.
- **Why:** Dec 18, 2026, approved by the maintainer as the next step after 7a moved to 2.13. The axiom review of Dec 18
  (item 3) had found 7b doing two jobs, brackets and turning.
- **What it fixed:** one fewer flagged axiom; 7b's turning content now sits in what "pick" means (an item is picked as
  it is), and conjugation, the fifth power and the tripling placement are ruled out because none of them is a pick.
- **What it broke or put at risk:** 2.14 rests on 2.13's definition of a meeting, so it stands or falls with that
  reading. 2.10's product now rests on 2b, 2.13, 2.14 and 7c. Found on the way, not folded in: the record keeps each
  cell (`partedRecord_keeps_left`, `partedRecord_keeps_right`), which is 7c for the combined pick; moving 7c was left
  for review by the maintainer. Claims row C147 added the same day, approved by the maintainer.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7b bullet, the opening summary, the assumptions line, new
  section 2.14); round 14 on page 4.4.29.32.1.3; K564, P0789, C147; claims that cite axiom 7b (C120 and its dependents) now
  mean 2.14.
- **Commit:** merged to main Dec 18, 2026, 19:00 UTC , approved by the maintainer.

### 2026-12-18 · moved: axiom 7a to the core results (2.13)

- **What changed:** axiom 7a, "records are values", becomes core result 2.13, "Records are values: a meeting is the
  operation". A meeting of two cells is now defined as the operation acting on them, axiom 1's combined pick of their
  collections (1b side picks and 1c pair picks in k kinds), and everything 7a said is proved from that definition in
  Lean: the record has the operation's count, the empty cell is its one zero, and three meetings group. The number 7a
  stays empty; axiom 7 is now the chain 7b and 7c. One word changed: for cells with parts (complex cells) the record is
  "of the same kind" (a cell with more parts), not "in the same set". New Lean: `OneJointZero.sides_only_is_dial_zero`
  (side picks alone are the combined pick on dial 0); the rest was round 13, already on main.
- **Why:** Dec 18, 2026. Question: can axiom 7a, records are values, be derived, so that it moves from the axioms to the
  core results? The complex case was worked first, then a draft. The project's rules on axioms: as little assumed as
  possible, each part single-purpose and composable.
- **What it fixed:** one fewer axiom, and the one assumption round 13 left ("a meeting is axiom 1's combined pick")
  becomes the definition of a meeting, the same ∘ₖ that 2.11's pull is built from, so meetings and pulls use one
  operation. The choice of build is not free: among axiom 1's builds tried, the combined pick is the one with one zero
  (pairs alone have none, the kept pair has two, sides alone are its dial 0 case).
- **What it broke or put at risk:** "same set" became "same kind" for complex cells: the record of two complex cells is
  not a complex number (round 3's `bilinear_factors`, `shared_loses`); results that read 7a as "in the same set" for
  complex values should be checked, *unconfirmed* whether any does beyond 2.10, which uses the four-product record and
  is unaffected. That nature's interactions are meetings in this sense stays a reading (the theory's one-operation
  reading), not a theorem. Signed parts lean on the undo (2.12). Claims row C146 added in a follow-up push the same day
  , approved by the maintainer.
- **Pages and claims affected:** docs/AXIOMS.md (section 1's 7a bullet, the opening summary, the assumptions line,
  new section 2.13); round 13 on page 4.4.29.32.1.3; docs/axiom-review/README.md (7a row); K563, P0787, P0788; claims
  that cite "axioms 7a to 7c" (C120 and its dependents) now mean 2.13 with 7b and 7c.
- **Commit:** merged to main as 91717f68, approved by the maintainer; claims row C146 after.

### 2026-12-18 · added: the undo as core result 2.12

- **What changed:** new core result 2.12, "The undo: the operation run backwards" (C145). An element that carries an
  undo has exactly one, on both sides; removing a known part is deterministic on every dial (the difference
  a ⊖ₖ b = a ∘ₖ b⁻); the wall has none; on whole numbers only 0 has an undo, yet the known-part answer
  (a − b)/(1 + k·b) is unique when it exists. No axiom changed, and nothing is renumbered.
- **Why:** Dec 18, 2026, approved by the maintainer. The undo was part of the theory's first version, which had not
  found a clean way to state it. Framed as built from ∘ₖ and its zero alone, so the theory is still one operation.
- **What it fixed:** the undo was written at least eight ways across the repo (the dial-1 circle inverse and
  subtraction with Lean's 1/0 = 0, a field on page 0.1.1, the grown helix's and motion's undos, the move
  `shrink_undo`, the whole-number undo of sets). It is now one result for every dial and number system, carried as a
  field, in core Lean, free of choice and of real numbers, with the dial-1 forms as its k = 1 case.
- **What it broke or put at risk:** none known yet. The older copies are grouped in the proof index, not deleted
  (deletes wait for approval by the maintainer). Splitting a value with no part known still needs a choice everywhere
  except whole numbers on dials 0 to 2; that bound is kept, not fixed.
- **Pages and claims affected:** docs/AXIOMS.md (section 2's story note, new 2.12, the "what holds them up" table),
  C145 in docs/claims.csv, page 0.1.8.
- **Commit:** this push (the commit that adds this entry).

### 2026-12-18 · moved: axiom 6 to the core results (2.11)

- **What changed:** axiom 6, "a pull is a meeting", is no longer an axiom. It becomes core result 2.11, "A pull is a
  meeting with the neighbours", proved from own zero (2b), locality read on records (3a) and counting by members (1b).
  Its number stays empty, as axiom 5's did; no other axiom is renumbered. C121's wording now names those three axioms
  in place of axiom 6.
- **Why:** Dec 18, 2026: with axiom 6 proved from the others, moving it to the core results was approved by the
  maintainer, on the condition that the result be stated formally. Drafted on a branch as a formal statement (setting,
  hypotheses by axiom, an equation for every dial) with a plain gloss, for review; the one theorem stating it,
  `OwnZeroTick.pull_is_meeting_local_on`, was added in core Lean, free of choice. The formal 2.11 replaces axiom 6 on
  main; the merge was approved by the maintainer.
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
- **Why:** Dec 18, 2026. Question: should locality (axiom 3a) also cover "an empty slot reads nothing"? The other
  choices were naming it as its own part, or not yet; reading it into 3a was approved by the maintainer.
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
- **Why:** Dec 18, 2026, approved by the maintainer: locality is split out first, since axioms 3 and 6 both lean on it,
  and the concepts in each axiom are split up so each is as simple as possible. It is the first step the axiom review of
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
- **Commit:** this push (the commit that adds this entry; on branch claude/project-thread-grdfdh until the maintainer
  approves the merge).

---

### 2026-12-18 · unflagged: axiom 6 (a pull is a meeting)

- **What changed:** axiom 6 is no longer flagged. Its last flagged piece, that the pull is built from meetings with the
  neighbours, is now proved in core Lean, whole numbers, free of choice: own zero and no signalling on the pair make
  the pull the frame's rest plus a meeting (`OwnZeroTick.pull_is_meeting`), and no signalling on the pair follows from
  no signalling through one shared record of the two neighbours and a far cell
  (`OwnZeroTick.steeredPairNoSignal_iff_pairNoSignal`, `pull_is_meeting_steered`). It stays listed as an axiom, since no
  signalling is not among the axioms. Claim C121 is reworded to say the meeting reading follows once no far reading may
  signal, and names the new Lean theorems.
- **Why:** Dec 18, 2026: the last flagged piece of axiom 6 was proved, so taking the flag off was approved by the
  maintainer. The proofs were requested earlier that day.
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
- **Why:** Dec 18, 2026, approved by the maintainer: the three reading rules that axiom 6's proof still assumed were
  derived earlier that day, so they come off the flag.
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
- **Why:** Dec 18, 2026 (UTC), approved by the maintainer: once the straight-line pull was proved, axiom 6's flag was
  narrowed so that part is listed as proved. The proof was started the day before under the project's rule that physics
  axioms carry as little as they can: the physics models should not use axioms chosen so that known physics comes out.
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
- **Why:** the math one-job-each audit found that 1b named the one-from-each pick that 1c then had to qualify (the k = 0
  clause, a careful clause, which the project's rules on axioms read as a sign to split), and that 2a's "finitely many"
  repeated 1a. Both changes approved by the maintainer, Dec 17, 2026.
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
- **Why:** Dec 17, 2026, from the math one-job-each audit: splitting the math result from its physics reading avoids a
  "partly derived" label that came only from sharing one entry; approved by the maintainer. The physics work should
  depend on the math side, not the other way round. The physics side's name was left to the contributors.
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
- **Why:** the project keeps one proof per fact (rule of Dec 14, 2026); on Dec 17 every identical-statement warning from
  the new linters was to be fixed. This was the last of the 136 flagged groups.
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
- **Why:** Dec 16, 2026: the first recommendation of a generalist review that day (a whole-number dial page and Lean
  file); the review's point was that the old sentence holds only where k is invertible. The C03 and README wording came
  with that item.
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
- **Why:** Dec 15 to 16, 2026: a review for overclaims listed 51 items, all to be fixed; this entry covers items 2, 8
  and 33.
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
- **Why:** Dec 15, 2026. Question: is anything done so far no longer correct, with the axioms as now written? A
  read-only check found these five; the fixes went straight to main, approved by the maintainer.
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
  record is a value the operation acts on, in the same set as a cell's), **7b, meetings group** and **7c, meetings lose
  nothing** (different values leave different marks). What the old wording stated but is proved moves out of the axioms
  to the core results it already was: turns are multiplications (C119, from 2b), a frame's tick is one of them (C121,
  from 2b and 6), two cells combine as a product (C120, from 2b and 7a to 7c), values have fraction parts (axiom 1's
  counts). *Status: accepted and on main, with no version change (the Dec 15 release rule); v0.13.0 waits for a result
  worth announcing.*
- **Why:** every axiom should be single-purpose and composable (rule of Dec 14, 2026), and an axiom that would need
  loosening, as axiom 7 would, is a sign to split it into smaller, simpler axioms. Drafted Dec 15. The draft first
  merged 7b and 7c into one line, meeting nothing changes nothing (J(a, e) = a, `OneJointZero.zero_meets_iff`). On
  review the two were kept apart, since axioms, like single-purpose functions, should not duplicate each other and each
  should be composable: grouping and losing nothing are independent (Lean), so each is one job, and the one line does
  both and only means them given 7a's one-zero rules; it stays as their corollary.
- **Fixed:** the axioms now state only what is assumed: four short parts in place of two long entries that each mixed
  a proved rule with an unproved one, and each result can cite only the parts it uses.
- **Broke or put at risk:** none known yet. Each result the old wording gave still follows from the named parts
  (C82, C98, C113, C119, C120, C121). Three or more cells in a product stay checked by numbers only, not Lean, as
  before. No Lean change.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axioms 6 and 7, the opening "Words" list, Assumptions);
  docs/axioms/axiom67_parts.png and .py; CLAUDE.md (axiom 7 as a chain). No claim rows changed.
- **Commit:** 8cb1faf0 and later commits on branch claude/project-thread-0srs42, merged to main Dec 15, 2026.

---

### 2026-12-14 21:50 · split (accepted Dec 15): axioms 2 and 3 become four single-purpose parts

- **What changed:** axiom 2, local frames, is split into a chain of three parts: 2a points and neighbours (there are
  finitely many points, each linked to its neighbours), 2b own zero (each point reads against its own zero, a turn and a
  size together, with no shared zero) and 2c own motion (a point's zero covers its state of motion, so no point can tell
  it is moving). Axiom 3, agreement, keeps its one job, worded on updates: each update moves a point's zero toward its
  neighbours'. 2a is new in words; "finitely many" is new. *Status: accepted. Reviewed by the maintainer on a branch and
  approved for merge (Dec 15, 2026), released as v0.12.0.*
- **Why:** Dec 14, 2026: every axiom should be single-purpose and composable, so axioms that do several jobs are broken
  up into simpler ones.
- **Fixed:** results can name exactly the part they rest on: axiom 6's turns (C119) use only 2b, the speed ruler (C122)
  only 2c. The points and their neighbours, which every sync result used, are now stated.
- **Broke or put at risk:** "finitely many points" rules out an infinite set of points as a starting assumption; results
  on smooth or infinite space read as limits of finite ones (as fractions already are for real numbers, C123). *Checked
  Dec 14, 2026*, before the change was accepted, on the pages that cite axioms 2 and 3 and the physics pages on space,
  without changing any page: two results take a continuum of points as given. **C80** (4.4.29.30, the ruler check: sync
  fair to sliding points smoothly gives Einstein's equation by Lovelock's theorem) needs a smooth 4D manifold; under 2a
  it becomes a limit statement that waits on an open problem in discrete gravity (does a finite net's sync cost converge
  to a relabelling-fair one?), which C81 (4.4.29.31) already names as its one unproven piece. **C110** (4.4.29.37, knots
  in a smooth soup, already a forced fit) defines the soup as a field with no grid and uses Derrick's scaling, which
  exists only on a continuum; on a grid the grain itself holds a knot's size. Its numbers come from a finite grid, so it
  restates as a grid-spacing-to-zero limit with a check that the knot size converges. Restatable with little work, since
  finite grids already back them: the 1/r pull and tides (4.4.29.18), the light and Mercury numbers in C69 (4.4.29.21),
  Saint-Venant on 4.4.29.20, Schur's theorem in C13 (4.2.2, needs a discrete curvature version), C95's "any share of
  syncing threads" (the break scale grows as the share falls), the critical point in C84 and C90 (the agreement length
  is capped at the net's size), and Lean on ℤ-indexed rows (`LeaningHelix`, `OwnZeroTick.magic_step`), which are local
  rules that hold on a large enough ring. Already finite or already a limit: the particle, knock-out, wave and mass
  results on periodic nets (C75, C78, C99, C100, C101, C103, C86, C89, C91, C93, C113, C70) and the Dirac steps (C132,
  C133), which 2a supports. "Fails for infinite cells" in C108 means infinite-dimensional cell records, not infinitely
  many points; 2a keeps the joint of all cells finite. One caveat: 4.4.29.14's kept turns use a held edge; on a closed
  finite net the total winding is zero. The form of the pull and exact agreement stay open, as before. No Lean change.
  **Kept, Dec 15, 2026 07:28**, approved by the maintainer after the check: 2a keeps "finitely many points"; C80 and
  C110 now carry that reading in their importance-hinges notes.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axioms 2 and 3, the opening "Words" list, Assumptions);
  docs/axioms/axiom2_frames.png and .py; CLAUDE.md (the rule on axioms); claims C80 and C110 (importance-hinges notes
  only, no label or score change).
- **Commit:** 0c055f8b, 47bc7796 and 22c9f59e (branch), merged to main in the v0.12.0 push on Dec 15, 2026.

---

### 2026-12-14 21:10 · split (accepted 21:15): axiom 1 becomes three single-purpose parts on counts

- **What changed:** axiom 1, the operation, is split into a chain of three parts: 1a collections (things come in finite
  collections, counted by whole numbers), 1b combining (pick one from the first, one from the second, or one from each)
  and 1c kinds of pairing (a one-from-each pick comes in one of k kinds). a ∘ₖ b = a + b + k·ab and the lift are now
  results of counting, not assumptions. "The operation" stays the name of the whole chain, so citations of axiom 1 keep
  their meaning. Signed numbers, fractions, fractional and negative dials and the other levels are built, not assumed in
  axiom 1. Reviewed on branch claude/project-thread-0srs42 and accepted by the maintainer, Dec 14, 2026, 21:15. A minor
  version, v0.11.0.
- **Why:** Dec 14, 2026: axioms should assume as little as possible and rest on the finite work rather than on anything
  that requires continuous numbers, and each should be single-purpose and composable, like a single-purpose function. A
  chain that is often used, with links that are easy to see, may stay together under one name, so axiom 1 is split into
  its three simple, understandable parts, reviewed before merging.
- **Fixed:** axiom 1 no longer assumes adding and multiplying on every level of number at once; it assumes only finite
  collections and picks. The count was already proved in core Lean on lists (`SetsFromOperation.allTheseK_length`,
  `allTheseK_complete`, `allTheseK_nodup`, `unitsIso`, `product_is_dial_gap`).
- **Broke or put at risk:** the bridge from counts to fractions (`circK_natCast_int`, `circK_intCast_rat`,
  `fraction_dial_is_count`) is built in core Lean (built on a local machine, Dec 14, 2026, commit ef1a37c2). Negative
  dials rest on unions in a universe, which are in the Mathlib build, not core Lean. A complex dial (k = i, C61) is not
  a count; it comes in through the built levels (C115), as complex values do. Nothing else known yet.
- **Pages and claims affected:** docs/AXIOMS.md section 1 (axiom 1, the opening "Words" list, Assumptions, Levels);
  docs/axioms/axiom1_picks.png and .py; topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation (Lean
  section 6); CLAUDE.md (the rule for axioms). No claim rows changed.
- **Commit:** edfd3a7e (draft), ef1a37c2 (Lean build), merged to main in the v0.11.0 push.

---

### 2026-12-13 07:10 · reworded: which positive Δ gives the split plane (2.3)

- **What changed:** core result 2.3 (C115) now says that a move u² = p·u + q gives the split plane only when Δ = p² + 4q
  is the square of a non-zero fraction; a positive Δ that is not a square gives a field with no wall (ℚ(√Δ)), and over
  the reals the two merge into the split plane, its wall reached only as a limit. Nothing added, widened, flagged,
  unflagged, retired or swapped.
- **Why:** Dec 13, 2026, approved by the maintainer, on the proposal from the number recipe page (0.4.4.3), which
  reached main the same day. Since Dec 8 (C123) axioms 6 and 7 read over fractions, and over fractions "Δ positive"
  alone does not give zero divisors.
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
- **Why:** Dec 8, 2026: order is a choice, and saying so helps reviewers see that the one-centre and many-centre
  settings are connected; the scope should be stated clearly in the repo.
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
- **Why:** Dec 8, 2026: three independent reviews of the repo were taken as findings to fix, as the top priority.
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
- **Why:** Dec 8, 2026. Question: where do biquaternions and vectors sit? Adding biquaternions to the number-systems
  core result and proving vectors in Lean were both approved by the maintainer. The doubling work came from asking
  whether octonions fit, and led on to a Jordan test and a sedenion test (could sedenions help the theory?).
- **Fixed:** vectors had no number-system entry and their product (C23) was only checked; it is now proved. C116 now
  has its reason: a doubled level groups only if the level below commutes, and quaternions don't.
- **Broke or put at risk:** none known yet. The join is still partly derived (flagged axiom 6's reading and a
  hand-written join), so the biquaternions and vectors are partly derived too. Octonions are still not cell values: that
  would need axiom 7 to ask only meetings of two to group, which waits for approval by the maintainer.
- **Pages and claims:** AXIOMS.md (section 2 levels line, 2.3, Limits), 0.4.4.1, 0.4.4.2 (new); C115 (widened),
  C124 and C125 (new).
- **Commit:** 4f2f25d (on main with merge 6eee6db).

### 2026-12-08 07:53 · axioms 6 and 7 move from real numbers to fractions

- **What changed:** axiom 6's values are now complex numbers with fraction parts, and axiom 7's product is the tensor
  product taken over fractions, not over the real numbers. Statements about real numbers, smooth turns and
  exponentials are read as limits of fraction ones, with the gap bounded. The assumptions line and the list of levels
  say the same. Both flags stay where they were (axiom 6 for its tick, axiom 7 for its last two rules and three or
  more cells). Section 2.10 (C108) gets a note that its one smoothness step is no longer needed.
- **Why:** Dec 8, 2026, approved by the maintainer, as the next step in correcting the smoothness assumption: space is
  taken to be grainy underneath (Dec 4), so no axiom should assume it is smooth.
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
- **Why:** Dec 7, 2026: the recommended next work, approved by the maintainer.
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
- **Why:** Dec 6, 2026, approved by the maintainer. Question: should axiom 2 cover a frame's motion? The speed ruler had
  just been proved from that one reading.
- **Fixed:** the ruler of heading 2.6 ("read the lift as the Doppler factor squared") was a choice and is now a
  theorem: speed is ruler part over clock part, speeds chain as (v + w + p·v·w)/(1 + q·v·w), the walls are speeds every
  frame shares, the old ruler is the ratio of the walls' stretches, and with no time direction (C27) a moving clock runs
  at r² = 1 − v²/c². Only c is observed. Reality Check's L1 and L5 count as derived, the first targets met (2 of 69).
- **Broke or put at risk:** it is the relativity principle taken as part of axiom 2, not derived from the other
  axioms; anything that finds a preferred frame would break it. It covers one line only: boosts in different
  directions (L3) and boosted histories (L2) are not built. Speed is defined as ruler part over clock part, and p = 0
  is a clock-setting convention. *Originally from* Ignatowski (1910) and Lévy-Leblond (1976).
- **Pages and claims:** AXIOMS.md (axiom 2 entry, assumptions line, heading 2.6, section 5 question removed),
  docs/axioms pictures, 4.1.5 (status S), lean-causal-composition/RootCompositionRealityCheck.lean (L1, L5 met); C122.
- **Commit:** 14faeaf0.

### 2026-12-05 03:10 · axiom 6's tick part rests on "a pull is a meeting"

- **What changed:** the tick part of axiom 6 (a frame's tick is one of its turns), its one flagged part, no longer
  rests on "a frame's last two entries are one two-part value". It rests on one reading: a pull on a cell is that cell
  meeting its neighbours. The rule is unchanged and the flag stays, now on that reading.
- **Why:** Dec 5, 2026, approved by the maintainer, as the second of two proposals (the first is the entry below): add
  the pull reading, so that "a pull is a meeting with the neighbours" becomes axiom 6's assumption. Holding off was also
  considered, since it is one more reading; the reading was added.
- **Fixed:** axiom 2's own zero on a frame's last two entries and its rest gives the no-pull tick as the dual turn on
  (step, now), so the two-part value is supplied; a pull that is a meeting is a whole-number mix of the steps to the
  neighbours, so linear, and each wave's tick is a turn (C121, Lean `OwnZeroTick`). Ties axiom 6's last gap to axiom 7.
- **Broke or put at risk:** it is a new reading, not derived. A cubic pull keeps own zero, losing nothing and the
  light-speed wall, and is ruled out only by this reading. Built pulls come in whole strengths only, so slower waves are
  unexplained (averaging over grains untested). A review (Dec 5) found the Lean lemmas here mostly restate their
  hypotheses: the weight sits in the readings.
- **Pages and claims:** AXIOMS.md (axiom 6 entry, assumptions line, section 4), docs/axioms picture (axiom 6's box),
  4.4.29.32.1.4; C121.
- **Commit:** 84cc24d3.

### 2026-12-05 03:08 · axiom 7's "lose nothing" corrected

- **What changed:** in axiom 7's note, "meetings lose nothing" now means each cell's placement keeps its value. The
  four-product record is picked because every adding record can be read off it, not because it keeps the pair.
- **Why:** Dec 5, 2026, approved by the maintainer, as the first of two proposals (the second is the entry above):
  correct axiom 7's note, so that "lose nothing" means each placement keeps everything. A review (Dec 5, commit 27522a9)
  found the word used in two senses and that four a b = four (−a) (−b).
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
- **Why:** Dec 5, 2026, approved by the maintainer: the swap takes axiom 7 from "built by the operation itself" to four
  rules (every record is a value under the operation, each record has one zero, meetings group, and meetings lose
  nothing). Behind it, the aim of Dec 3: assumptions that require less.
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

- **Why:** Dec 4, 2026: work to close set theory's two open gaps (freely overlapping unions, infinite sets), with any
  result placed as a corollary under the Sets heading. Placement as a core result or a corollary had been delegated by
  the maintainer the same day.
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
- **Why:** Dec 5, 2026, approved by the maintainer as an axiom change: axiom 6's note rests on axiom 2's own zero.
  Behind it, the aims of Dec 3 (assumptions that require less) and Dec 4 (space is grainy underneath, so the axioms
  should not assume it is smooth).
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
- **Why:** Dec 4, 2026, approved by the maintainer as an axiom change: fold axiom 5 into axiom 6 by counting a frame's
  tick as one of axiom 6's turns.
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
- **Why:** Dec 4, 2026: the core results needed a plan for what goes in them without overcrowding them. Corollaries are
  grouped as sub-bullets under the result they lean on, and the core results should tell one good story. The maintainer
  delegated the sort and the order.
- **Fixed:** the core list had grown to about 30 rows in two tables split by evidence, not by what rests on what. It
  now reads from the operation up, with ten load-bearing steps and the rest hung under the step they use.
- **Broke or put at risk:** nothing left the theory and every claim id is kept; C88, C96, C70 and C118, each added as
  its own core result with the maintainer's approval, are now corollaries (their dated history kept). Pages that cited
  "AXIOMS.md section 3" now cite 2.8, 2.9 or 2.10; any page that still says "section 3" for a checked core result is
  stale. Unions in a universe rest on independent (product-shaped) sets only; freely overlapping unions stay a miss.
- **Pages and claims:** AXIOMS.md (sections 2 and 3, words, pictures' caption, how-to-use), docs/axioms pictures
  (headings drawn bold or thick), README core section, CLAUDE.md words line, 4.4.29.32. No claims.csv row changed.
- **Commit:** the push that adds this entry.

### 2026-12-04 21:19 · core result added: power sets compose by the operation at dial 1 (C118)

- **Why:** adding "power sets compose by the operation at dial 1" to the core results was approved by the maintainer.
  The next set item after the product (C117), proposed one at a time.
- **Fixed:** set theory's power set now comes from axiom 1 at the product's dial: subsets of A ⊔ B are pairs of subsets
  (`SetsFromOperation.powIso`), so 2^(a+b) − 1 = (2^a − 1) ∘₁ (2^b − 1) (`SetsFromOperation.nonempty_subsets`), and n
  single items compose to 2^n − 1 (`ones_compose`, `Combinatorics.nonempty_subsets_lift`). Derived from axiom 1 alone,
  in core Lean; the Mathlib build has the cardinal form for any sizes (`SetsFromOperation.card_pow_sum`).
- **Broke or put at risk:** none known yet. It counts subsets; Cantor's theorem (a set is always smaller than its power
  set) is not derived. Unions in a universe, division and the Russell's-paradox page (7.1.5.1.1) are still not core;
  each waits for approval by the maintainer.
- **Pages and claims:** AXIOMS.md (section 2, new row), C118 (new, uses C117, C02), 7.1.5.1, 7.5.1, README core
  section, docs/axioms pictures.
- **Commit:** the push that adds this entry.

### 2026-12-04 19:59 · core result added: the Cartesian product is the operation's cross term (C117)

- **Why:** adding "the Cartesian product is dial 1 minus dial 0" to the core results was approved by the maintainer. Set
  theory is central to mathematics, and the aim is for sets to fall out of the theory.
- **Fixed:** set theory's product now comes from axiom 1: picking from A, from B or from both counts (1+a)(1+b) − 1 =
  a ∘₁ b, so |A × B| is the gap between dial 1 and dial 0 (`SetsFromOperation.product_is_dial_gap`), and dial k is k
  labelled kinds of "both", a change of units on sets (`allTheseK_length`, `allTheseK_nodup`, `unitsIso`). Derived
  from axiom 1 alone, in core Lean.
- **Broke or put at risk:** none known yet. It does not cover unions of freely overlapping sets (their size is not a
  function of the sizes) or infinite sets (a ∘ₖ b = max(a, b), the dial drops out); both are kept as bounds on 7.1.5.1.
  Power sets, unions in a universe, division and the Russell's-paradox page (7.1.5.1.1) are not core; each waits for
  approval by the maintainer.
- **Pages and claims:** AXIOMS.md (section 2, new row), C117 (new, uses C02, C03), 7.1.5.1, README core section,
  docs/axioms pictures.
- **Commit:** the push that adds this entry.

### 2026-12-04 19:57 · axiom 6's note: grainy steps, smooth average (pointer only)

- **Why:** space is taken to be grainy underneath, so the axioms should not assume it is smooth; what may be smooth all
  the way down is the average (the probability idea). Adding the pointer to axiom 6's note was approved by the
  maintainer.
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

- **Why:** the Grassmann numbers were already proved in Lean inside the four-part join; adding them to the core results
  was approved by the maintainer.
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

- **Why:** Question: what is each number system good for, and when should a problem switch between them? Picking the
  system should be part of the main workflow, and number systems are core, so they belong among the most fundamental
  core results. Approved by the maintainer.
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

- **Why:** adding "the wall is light speed" to the core results was approved by the maintainer. It came from checking
  the leaning-helix hunch (particles rotating, but not always perpendicular to the flow of time), and then checking the
  wall.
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

- **Why:** finite order asks more than axiom 6 needs, so the weaker assumption was taken, since assumptions should
  require as little as possible. Approved by the maintainer.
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

- **Why:** resting axiom 5's note on "every motion of a frame is set by the pull" instead of "the update reads as few
  past entries as it can" was approved by the maintainer. Earlier the same day, on axiom 6's wording: a core axiom
  should be said in the plainest and most precise way.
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

- **Why:** resting axiom 6's note on a clock's turn coming home instead of "uses the value once" was approved by the
  maintainer, in the plainest and most precise wording, since it is a core axiom: "A turn has finite order: repeating it
  some number of times returns every value to itself (Tⁿ = id). Values don't wrap round."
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

- **Why:** resting axioms 5 and 6 on their new readings, as axiom 7 now does, was approved by the maintainer.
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

- **Why:** the choice between resting axiom 7's note on "the joint is built from a cell's entries and numbers by the
  operation itself" and on "no tear at the wall" was delegated by the maintainer. The pick was the new reading. It came
  out of the question whether adding and multiplying can both be shown as values of k.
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

- **Why:** Question: does the theory need a bounds section? The answer, approved by the maintainer, was a limits section
  next to the core results, shown as an outer ring around them, with the local k results there and kept out of the core
  results. For the picture, a tree shows what depends on what by how it goes up; the ring and the tree are shown
  together, each showing one thing.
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

- **Why:** the Fourier transform is central to much of mathematics, so its proven part goes into the core results,
  marked to match what it rests on; approved by the maintainer.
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

- **Why:** the tensor product belongs among the core results; listing it marked partly derived until the wall gap closes
  was approved by the maintainer.
- **Fixed:** the path from the axioms to how two systems combine, and so to entanglement (C98), now has its own core
  result: for finite cells the product is forced by the operation given one reading, a cell's copy in the joint has no
  tear at the wall ([3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md), rounds 1 to 4).
  Listed under results checked numerically only (section 3), since the forcing step is checked, not proved in Lean.
- **Broke or put at risk:** it is partly derived. It rests on axiom 7's "no tear at the wall" reading, which is not
  derived, and the axioms alone leave a map that doesn't halve; the step from smoothness to adding is cited and checked
  for 2 × 2 complex cells only; it fails for infinite cells. Axiom 7 stays flagged; separate pure-math work is trying to
  derive the reading.
- **Pages and claims:** docs/AXIOMS.md (section 3 row, picture), 3.3.3.3, C108.
- **Commit:** this push.

### 2026-12-03 20:13 · narrowed, flag stays: axiom 7 now rests on smoothness at the wall, not on the dial (C108)

- **Why:** deriving the halving rule was the next aim, and round 4 goes on main, as almost all work does. The note on
  axiom 7's line was updated to the reading round 4 found; wording only, no axiom added or removed.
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

- **Why:** the tensor product was a promising lead to make work. After round 2, a note on axiom 7's line saying it now
  rests on that one reading, with a change log entry, was approved by the maintainer.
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

- **Why:** an attempt to derive axiom 4's two still-flagged parts succeeded; retiring axiom 4 as its own patch, with its
  flag moving onto axioms 6 and 7, was approved by the maintainer.
- **Fixed:** one fewer patch: flagged patches go from four to three (axioms 5, 6, 7). Axiom 4 was chosen to match
  entanglement; all three of its parts are now results. Its no-sync part came from 3D space and one light cone (C95,
  18:35). Its thread part (meetings leave threads that the ends' own turns can't open or close) and its one-cell part (a
  reading that keeps its entry settles the far end and sends nothing; the pair reaches exactly 2√2) follow from flagged
  axioms 6 and 7, chosen earlier the same day for complex values, not for entanglement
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

- **Why:** on the stronger proof: order is still necessary for some operations, so both are kept, and the theory says
  plainly that it doesn't end at order-free maps, which are a known slice of it but not all of it. Quantum mechanics
  relies on order mattering.
- **Fixed:** the order-free slice no longer rests on assuming order doesn't matter: over any field, chaining two
  one-number elements plus at most one wall forces slope 1 + k·a, and order-freeness follows (Lean,
  `OneWall.one_wall_forces_slope`, `one_wall_commutes`). C88 and section 2 now say plainly that order-free is a known
  slice, not the whole theory.
- **Broke or put at risk:** nothing known yet. C96 covers only families where each element is one number; full
  straight-line maps, mixed dials and matrices compose in an order that matters and stay central.
- **Affects:** AXIOMS section 2; C88 (reworded), C96 (new, uses C88, C05); [6.1.1.30.1.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/6_1_1_30_1_1__one-wall/README.md).
- **Commit:** this push (see `git log -- docs/AXIOM-CHANGELOG.md`).

### 2026-12-02 18:35 · narrowed flag: axiom 4's no-sync part is derived (C95)

- **Why:** Question: can axiom 4's no-sync rule be derived from space staying 3D? Once it was, counting the no-sync part
  as derived, with the other two parts still flagged, was approved by the maintainer.
- **Fixed:** the part of axiom 4 saying a long thread carries no trade or sync is no longer assumed. Given threads that
  outlive their meeting, two rule-it-out tests leave no room for partial sync: any share of syncing threads ends 3D at
  large scales (small-world crossover), and any sync strength sends ahead of the light cone, in proportion to the
  strength ([3.3.3.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_1__no-sync-threads/README.md)).
- **Broke or put at risk:** none known yet. The derivation leans on the light cone (C47, through the flagged axioms 6 and
  7 via C82) and on space being 3D at large scales; the 3D step also assumes thread lengths spread widely (falling off
  slower than length⁻⁶), the light-cone step does not. Checked numerically only, not in Lean. Axiom 4 stays flagged for
  the thread itself and its one-cell reading.
- **Affects:** AXIOMS sections 1, 4, 5 and 6; C95 (uses C73, C82, C93); 3.3.3, 3.3.3.1. Next release is a minor version
  (v0.8.0), not cut: waits for approval by the maintainer.
- **Commit:** `e8e7e0a`.

### 2026-12-02 14:39 · added: core theorem "the order-free slice of straight-line maps is the operation" (C88)

- **Why:** adding the new Lean proof to the core results was approved by the maintainer, worded as "the order-free part
  of the straight-line maps is a + b + k·ab", since order does matter in the theory: it does not study only one kind of
  system, and systems where order matters stay in scope.
- **Fixed:** the operation is no longer only chosen: among straight-line maps y = m·x + a it is forced, as the
  order-free slice, all holding −1/k fixed (Lean, `straight_comm_forces_slope`, `straight_comm_is_operation`).
- **Broke or put at risk:** nothing known yet. The result assumes order doesn't matter; it narrows nothing, and systems
  where order matters stay fully in the theory. A version without that assumption (only that chaining two elements gives
  another element's line) is being proved next and may replace this entry, if the maintainer approves.
- **Affects:** AXIOMS section 2; C88 (uses C05); [6.1.1.30.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/README.md).
- **Commit:** `fc0a867`.

### 2026-12-02 05:48 · swapped: axiom 6 "values are complex" → flagged axioms 6 and 7; complex values become a core result (C82)

- **Why:** the axiom "values are complex" doesn't read like an axiom, so it is removed and replaced by the two things
  found that make complex values fall out.
- **New axioms:** 6, turns at a cell are multiplications by its values; 7, two cells combine as a product. Both flagged
  (patches, borrowed until derived).
- **Fixed:** complex values are no longer assumed. With axioms 1 to 3 the two readings rule out real, quaternion and
  octonion values, and from complex values come the 1 + 3 dimensions (C47) and quantum's complex amplitudes (C61).
- **Broke or put at risk:** two flagged patches where there was one. C82 is checked numerically only, not in Lean. The
  derivation reads axiom 3's "tend to agree" as settling to exact agreement, which is untested (AXIOMS section 5).
- **Affects:** AXIOMS sections 1, 3, 4; C82, C47, C61; [4.4.29.32](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md).
- **Commit:** `34e7f28`.

### 2026-12-02 05:24 · swapped: axiom 2's bare count of three rulers → flagged axiom 6, values are complex

- **Why:** Question: could complex numbers be held as a flagged axiom? The swap was approved by the maintainer. (Time
  from AXIOMS.md; commit at 05:27.)
- **Fixed:** the number of dimensions stopped being a bare count: complex values give the 1 + 3 (0.4.4; C47), and the
  same axiom carries quantum's complex amplitudes (C61). One assumption now did two jobs.
- **Broke or put at risk:** four dimensions now rested on a flagged patch. Replaced 24 minutes later (entry above).
- **Affects:** AXIOMS sections 1 and 4; C47, C61; 4.4.29.31's list of Lovelock's assumptions (C81).
- **Commit:** `edc588f`.

### 2026-12-02 04:28 · retired: the exponential clock and rulers (C74), kept as a miss

- **Why:** retiring the exponential patch was approved by the maintainer.
- **What it was:** a flagged borrowed piece listed with the core results (entry of Dec 1 23:48), not an axiom.
- **Fixed:** removed a piece that failed GW250114's ringing once spin was counted (about 15% low, fading a third too fast
  at any mass and spin; C79). Frame sync kept fair to relabelling at every order gives general relativity's rulers and a
  horizon with nothing added (C80).
- **Broke or put at risk:** lost its distinctive predictions (no horizon, a shadow 4.6% wider, no echoes). Pages that
  rest on it become results about a retired patch: 4.4.29.23's strong-field part, 4.4.29.26, 4.4.29.28's throat part,
  C77. C80 itself is not a core result yet; that waits for approval by the maintainer.
- **Affects:** AXIOMS sections 3, 4, 6; C74, C77, C79, C80;
  [4.4.29.29](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_29__spin-check/README.md),
  [4.4.29.30](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md).
- **Commit:** `7d915f0`.

### 2026-12-02 01:05 · added, flagged: axiom 5, the log reads its last x entries

- **Why:** adding "the log reads its last x entries" as a flagged axiom was approved by the maintainer.
- **Fixed:** with x = 2 (momentum), frame sync rings at light speed as Hulse–Taylor and GW170817 need (4.4.29.23),
  prices reach Newton's 1/r behind a light-speed front (4.4.29.25), and released particles meet from 18 cells instead
  of 11 (C78).
- **Broke or put at risk:** not enough alone: particles still freeze once motion fades (C78). Larger x is open and may
  bring runaway modes (Ostrogradsky 1850; Dahlquist 1956). One more patch to derive.
- **Affects:** AXIOMS sections 1, 4, 5; C75, C78;
  [6.2.9.3.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/README.md).
- **Commit:** `894ce4c`.

### 2026-12-01 23:48 · added, flagged: the exponential clock and rulers, listed with the core results (C74)

- **Why:** it fits well, since curvature falls right out of it, but it is added flagged, as a patch; approved by the
  maintainer.
- **Fixed:** rulers composing like clocks at every order gave the whole jet (the exponential metric) with nothing tuned
  past the lift, and derived 4.4.29.20's rate × length = 1 rule instead of adding it.
- **Broke or put at risk:** committed the theory to no horizon, a shadow 4.6% wider and neutron stars about 1% redder.
  The throat's ringdown came out about 4% low (4.4.29.26), then about 15% low with spin (C79). Retired Dec 2 04:28.
- **Affects:** AXIOMS sections 3, 4, 5; C74;
  [4.4.29.23](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_23__whole-jet/README.md) (forced fit).
- **Commit:** `150cb01`.

### 2026-12-01 23:33 · added: core result, the price of energy at a place is its clock rate (C70)

- **Why:** adding it to the core results was approved by the maintainer.
- **Fixed:** the measured gravitational redshift (Pound and Rebka, GPS) follows from local prices; neighbour-only
  prices agree as temperature × clock rate (Tolman). The price theorems are in Lean.
- **Broke or put at risk:** uses the borrowed coupling of energy to clocks.
- **Affects:** AXIOMS sections 2 and 3; C70;
  [4.4.29.25](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md).
- **Commit:** `cbd67bf`.

### 2026-12-01 23:18 · added, flagged: axiom 4, long threads (entanglement)

- **Why:** the axiom reads like a patch, so it is added but flagged; approved by the maintainer.
- **Fixed:** without it the axioms stop at Bell's 2 (C71, Lean); with it a pair reaches exactly 2√2 and sends no
  message (C72), and the gravity results stand (C73).
- **Broke or put at risk:** chosen to match entanglement, so every use is a forced fit. A version where long threads
  sync or trade would change the field around a mass by up to 31%, so threads must carry nothing (ruled out, C73).
- **Affects:** AXIOMS sections 1, 4, 5, 6; C71 to C73;
  [3.3.3](../topics/3__quantum/3_3_3__entanglement/README.md).
- **Commit:** `b8be64c` (pushed 23:23).

### 2026-12-01 22:05 · widened: axiom 2, each point's clock becomes a whole frame; core result, space stretches as clocks slow (C69)

- **Why:** Question: should each point's clock become a whole frame? Approved by the maintainer.
- **Fixed:** clocks alone left space flat, so light bent half as much as measured (4.4.29.18, 4.4.29.20). With frames
  synced at the cheapest fair cost, space stretches as much as clocks slow (γ = 1): light bends 1.751″ at the Sun's
  edge and Mercury turns 42.98″ a century, nothing tuned, without the rate × length patch.
- **Broke or put at risk:** the derivation assumes the sync doesn't charge for sliding points around. That is a working
  assumption, not part of the axiom; in four dimensions it is still borrowed (C81, 4.4.29.31).
- **Affects:** AXIOMS sections 1, 2, 3, 5; C69;
  [4.4.29.21](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md).
- **Commit:** `2b75278`.

### 2026-12-01 20:54 · renamed: "the law" → axioms and core results

- **Why:** the word "law" was too muddy for the theory.
- **Fixed:** clearer words. Axioms are the starting assumptions; core results are the path from them to what we
  observe; a core result proved in Lean is a core theorem.
- **Broke or put at risk:** no rule changed. Older pages still say "the law" or "the operation"; Lean names and folders
  keep "law".
- **Affects:** wording across the repo; docs/LAW.md became docs/AXIOMS.md in the same commit.
- **Commit:** `20b9dd0`.

### 2026-12-01 20:08 · added: axioms 2 and 3, local clocks with no shared clock, synced so they tend to agree

- **Why:** move to local turns with no shared clock, and a synchronization process that tends to make neighbouring
  clocks the same, not shared.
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
