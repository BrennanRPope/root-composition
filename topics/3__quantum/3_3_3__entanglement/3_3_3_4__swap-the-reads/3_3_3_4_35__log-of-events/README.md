**Tree [3.3.3.4.35-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A log of events, and of their actions: two readings adopted, two proposals under review

**What this is.** How to read the theory's growing log: it is made of events, those who took part are properties of an event, and what each event adds is its *action*, in the physics sense. It was proposed in three parts. **On Dec 28, 2026, part 1, the log is made of events, and the first half of part 2, each event has an action, were adopted as [named readings](../../../../../docs/AXIOMS.md#1-the-physics-axioms) and not axioms. The other half of part 2, that the action turns an arrow, and part 3 are [under review](../../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted): not adopted, and nothing rests on them.** No theorem or core result rests on the adopted readings either. The page also asks what such events give two clocks and two arrows, and proves how far that goes. Parent: [3.3.3.4](../README.md).

![Left, a net of dots joined by three coloured lines; some dots lie on two or three lines. Right, two clocks' roads that part and meet three times, with ticks marked. They show 0 and 0, then 10 and 8, then 18 and 18](figures/le1_log_of_events.png)

## The three parts

> **1. The log is made of events** *(adopted, a reading).* An event says what happened. Who took part is a property of it, and of those who took part none comes first.
>
> **2. It is a log of actions,** in two halves.
> - *The amount (adopted, a reading):* each event has an action, an amount.
> - *The turn (under review):* an event's action turns the arrow that goes through it.
>
> **3. Where and when are properties of an event too** *(under review).* This part is by itself for a reason: axiom 2a starts from points and their neighbours, and the two aren't squared yet. Nothing on this page uses it.

One participant's record is then a **view**: the events it took part in, in order. It isn't a log of its own.

*Picture:* a shop's log says "an order was placed". The order, the customer and the goods are named in that entry. The entry isn't kept in the customer's file and copied to the order's. Ask for one customer, and you get a view. So a collision of two particles is one entry with two names in it. And when the takings are added up, the order counts once, not once for the customer and once for the goods.

**Two halves, because they do two jobs.** Part 2 was one part until Dec 28, 2026. *The turn* is the real assumption: it is quantum theory's own rule, put in here and not derived. Without it, the amount does nothing to an arrow. What would help earn it is a reason why arrows add and cancel.

**Which amounts are known, and which are put in by hand.** *Known:* one, a clock's tick, which counts as one mark. *Put in by hand:* all others, among them a collision and any event that two clocks share, sizes and signs alike.

**Counted once.** The action behind a reading is the total over all the events that lie behind it, each counted once. That is no part of its own. It is what adding up over events means, since a collection holds each of its events once. *Not everything is such a total.* A clock's own time isn't, if each event counts one: on an even log a straight clock has heard of its ticks *squared* ([3.3.3.4.38](../3_3_3_4_38__one-last-event/README.md)).

**Which action?** The one in physics: the quantity that a path adds up, and that turns its arrow. For a particle left alone it is its mass times its own clock's time, up to a sign (known). So a tick is an event with one participant, and its action is one mark. That is what [4.1.7](../../../../4__gravity/4_1_7__ticks-along-a-path/README.md) already has: along a straight run a clock's count and an arrow's turn are the same mark, once for each tick.

Each part can be taken or left by itself. Of the two halves of part 2, the amount stands alone, and the turn needs the amount.

**Part 1 beside the axioms.** Nothing in it clashes with them, and three things stay as they are. *Points* ([axiom 2a](../../../../../docs/AXIOMS.md#1-the-physics-axioms)): the points and their neighbours are still where the physics starts. Those who take part are such points, or paths through them, and part 1 doesn't build points out of events. *Own zero* (axiom 2b): each point reads its own view against its own zero. *Locality* (axiom 3a): an update at a point changes no other point. So an event that two points take part in has to be read as an update at each of them, and not as one update that changes two. What one event between two points writes at each isn't worked out here.

**How many take part: two or more points.** That is a reading of its own, [*what an event is*](../../../../../docs/AXIOMS.md#1-the-physics-axioms), adopted Dec 29, 2026, after this page was written. The page has events with one participant: a tick, some events of the small log below, and some in check E1. Under that reading each needs a second participant, or another word. It is open which. The theorems here hold for any number of participants, so they stay as they are.

**Still open: what "take part" means.** The pages here take it that a neighbour that is only read doesn't take part, since otherwise every tick would be a shared event. That is what the pages do so far, and the adopted reading doesn't settle it.

## The first test: does a shared event's action belong to both?

[3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md) found that a straight pull between clocks needs one step of reading that two far-apart clocks share. Take the action behind a reading here and a reading there together.

**Yes, it belongs to both, because it is counted once.** Add up what lies behind the one and what lies behind the other, and the events behind both are counted twice. Take them away once:

joint(i, j) = own(i) + own(j) − the action of the events behind both

(`jointAction_equal_own_add_own_minus_action_behind_both`). *Shape:* two circles that overlap.

![Two overlapping circles hold the events behind a reading here and a reading there, with an action on each; the event in the overlap counts once](figures/le2_counted_once.png)

This rule isn't new. For each event it is the operation on dial minus one, a + b − a·b, which already stands for "either or both" on [1.2.1](../../../../1__dials/1_2_1__trace-dial-survey/README.md) and in the [gallery](../../../../0__trunk/0_5__known-math-gallery/README.md) (at least one of two chances).

**1. For clocks it is the missing step.** Take one small log. Two clocks take part in two events together, with one step of action each and opposite signs. The one of −1 lies behind the far clock's reading before and its reading now, the one of +1 behind its reading now only, and both lie behind the same one reading here. Then the table of joint actions is a part for each clock in every entry but one, and that one is a step more (`jointAction_of_smallLog_equal_oneTiedStep`). The sizes, the signs and the places are all chosen by hand. Given them, the step comes from counting a shared event once. It has the opposite sign to the action behind both, −1, since that is what is taken off. **The places matter:** with both events behind the same readings the two actions cancel, and there is no step.

**2. For arrows, a turn that only the pair gets is the tie.** Let the pair's arrow be turned by w, once, where both paths went through the event. That turn is put in by hand, and what follows from it is one line of algebra. The theorem holds no event and no action: that an event's action sets the turn is the second half of part 2, under review, and not a result. The pair is then tied by w − 1, times the arrows (`tie_of_shared_turn`). So on that reading any event whose action is not a whole turn ties them, as long as none of their own arrows is nought. With both halves of part 2 the two sentences would be one: the action adds and the arrow multiplies, since the action is the operation's flat coordinate ([4.4.28](../../../../4__gravity/4_4__time-study/4_4_28__collapse-as-write/README.md)).

**3. For the pull it is the same demand again.** The step is there. To make it bind, both clocks have to tick page by page on the joint action, with the order hidden, and on a pull that is ensemble additivity, both ways round (`page_ticks_on_shared_action_hide_order_if_and_only_if_pair_tick_local`). So the action supplies the step and doesn't replace the assumption.

**What is put in.** The size and the sign of a shared event's action, which readings it lies behind, and the turn w. In a real log the parents of an event would say what lies behind what; working the places out from there isn't done here. Two events of opposite sign are what the proof uses. Shared events that all have one step of one sign seem to be enough too: counting by threes, through every pull, only the straight ones are left (check E7). That isn't proved for whole numbers.

**What about light?** Light has no ticks, and still it has a phase. So ticks alone aren't the whole action. In a log of events that needn't be a contradiction:
- a light ray keeps its phase all the way (known), so along the ray nothing is added. The phase was given by the event that sent the light;
- on [4.1.7.4](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md) every leg runs at light speed and has no ticks, and all the turning sits at the corners, that is, at events.

*The gap:* what action such an event has isn't derived anywhere here. A theory of light needs it.

**Has it been said before?** The pieces, yes. That an event brings its own action has been supposed for causal sets. A rule of the same shape is known for functionals of fields, and so are pairs that are tied by an action they share. The thing not found is the step here: the action of a shared past as a step between two clocks' readings. See [known vs new](#known-vs-new).

One warning comes from there. The usual action of a causal set belongs to *pairs* of events and not to single ones, and counting once fails for it when the two regions are any sets of events. It holds for pasts, though, and pasts are all this page uses (its Lean counting takes any set of events, with an amount on each): a past that holds the later event of a pair holds the earlier one too, so no pair is split between two pasts. So counting once doesn't tell whether the amounts sit on events or on pairs. That they sit on events is part 2's own choice, in its first half.

## How much of the theory already reads this way? Most of it

| Where | What it has |
|---|---|
| The growing log, [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md) | Births with parents. **Already events.** It doesn't say who took part |
| One record, [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md) | Each birth names the paths it acts on, one, two or more, and a path is a line of births. **Already part 1,** in its Lean too (`Act.uses`, `Lines`) |
| Shared records, [4.5.6](../../../../4__gravity/4_5_6__shared-records/README.md) | Entries that two places both hold. Close: places come first there |
| The log of one helix, core result 2.7 | One participant only, so there is nothing to choose |
| Two clocks, [3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md) | Starts from each clock's own readings, with no event that both share. **This is what would change** |

So the change is smaller than it sounds. It gives one name to what most pages do, and it lets the clocks' pages do it too.

## The same step without any action put in

The test above gives shared events an action by hand. Can the step come from ticks alone, from events that two clocks merely share?

**The step, yes. What makes it count, no.**

**1. Try the log as it stands.** A log of events has one history in every order, whoever takes part and whatever the rule (`events_leave_same_history_in_every_order`). So a bent pull still hides its order. Being made of events doesn't straighten anything by itself.

**2. Ask what far-apart clocks can say of each other.** Nobody can hold them side by side. What can be said is how far each has gone on *since they last met*. With shared events in the log, that is something the log knows.

**3. Let them meet three times.** One clock travels and comes back while the other stays. Then they show 10 and 8, as relativity has it: a clock that went and came back counts less ([4.1.7.1](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_1__bent-paths/README.md)). Then the other one travels, and they agree again at 18 and 18.

Read them since they last met. Every entry of the table is a part for each clock, but for one. There the two counts differ by what the clocks disagreed on, **and that belongs to both and to neither alone**. It is exactly the tied step of 3.3.3.4.34 (`clocks_that_disagree_once_share_one_tied_step`, where one step stands for the ticks they are apart). If clocks agreed at every meeting there would be none (`own_readings_when_clocks_agree_at_every_meeting`).

*Shape:* a loop of two roads whose counts don't close.

**4. Does it bind the pull? Only with one more assumption.** Suppose both clocks tick *on that table, page by page*: here once for each reading there, and there once for each reading here. Suppose the same is written whichever ticks first. Then the pull is straight, and not otherwise. But that is ensemble additivity again, both ways round (`page_ticks_hide_order_if_and_only_if_pair_tick_local`).

**5. And the log doesn't do that by itself.** In the log a tick writes one number. A tick on every page would have to go up by one whenever a reading does, for the reading now, the left one and the right one alike. No pull does that (`no_pull_ticks_as_one_number_on_every_page`). *Shape:* three slopes that would each have to be one, while for a straight pull they add up to two. A bent one does no better.

| | |
|---|---|
| **Given by events with two parties** | a step that belongs to both clocks, as soon as they have met and disagreed |
| **Still assumed** | that a clock ticks once for each reading of the other, and that the order of the two doesn't show. On a pull that is worth exactly as much as ensemble additivity |

So the open question has moved one step on. It was *where would two clocks get a shared step?* It is now *why would a clock tick on every page of what it shares, and not once?* Paths do just that: their record has a page for each way the others can stand.

## What it gives each side

| | |
|---|---|
| **Quantum theory** | *Part 1:* a tie is one event with two parties. Two paths at rest that meet once are tied, and no answers fixed beforehand fit (`OneRecord.a_tie_nobody_put_in`, 3.3.3.4.13's). *Part 2, the turn:* a turn that only the pair gets ties its arrows (`tie_of_shared_turn`, one line of algebra). *Gap:* which action a meeting has, and that it sets the turn |
| **Relativity** | *Part 1:* no shared clock and no first party. What each one went through comes in one order, however the log was written (`same_view_in_every_order`). And two clocks that meet three times, with the far one's lead the same at the first and third meetings and one step more at the second, share a step (`clocks_that_disagree_once_share_one_tied_step`). *Part 2, the amount:* only the one small log built by hand (`jointAction_of_smallLog_equal_oneTiedStep`). *Gap:* that clocks tick on every page of what they share, and where shared events lie |

`same_view_in_every_order` asks for one thing: of two events with the same participant, one lies behind the other. Take that away and views come in many orders (check E2).

## What would settle it

- *For more than a reading:* a result that can be had from events with parties and not from records kept one by one. The shared step of clocks that met is a first small one. A proof that clocks made of paths tick page by page would be a strong one: then the straight pull would follow.
- *Tried since:* [3.3.3.4.36](../3_3_3_4_36__one-shared-action/README.md) puts one action that both share in place of the two events placed by hand. A step then comes out by itself, with its signs. That it can be as small as one is a condition there, and that clocks tick page by page is still assumed. [3.3.3.4.37](../3_3_3_4_37__counted-once/README.md) gets the tick on every page on a line, if a clock's reading is the total of the actions behind it, each event once, and assumes that.
- *Against:* something in the theory that needs a participant's record to hold what no event says.
- *Part 1 and the amount are adopted.* What they allow, and isn't done yet: 4.4.38's log gets its participants written in, as 3.3.3.4.13's has them, and pages about clocks start from shared events. No proof changes.
- *The turn:* a reason why arrows add and cancel would help earn it. *Part 3* waits until the points and neighbours of axiom 2a can be rebuilt from events alone.
- *The turn and part 3:* if adopted by the maintainer, they join the named readings of [AXIOMS](../../../../../docs/AXIOMS.md). If withdrawn, the theorems here stay, since none of them rests on a part.

**What it leaves open in the axioms.** Axiom 2a starts from points and their neighbours. Part 3, places as properties of events, would have to be squared with that, and isn't here. Part 1 takes those points as given, and part 2 doesn't need part 3.

**Open questions, not answered here**
- Is the step that two clocks share the entanglement itself, and does it belong to the event where they met? For paths a tie comes only from a shared meeting ([3.3.3.4.10](../3_3_3_4_10__shared-path/README.md)). For clocks a shared step comes from meetings as well, and needs them to have disagreed. Whether the two are one thing isn't known.
- What about something with no shared history at all? Nothing found so far keeps its pull from being bent. In a crowded space it would meet a neighbour almost at once, and stop being different. That is a thought, not tested.

## Set down before the proof

[3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md) found what a straight pull between clocks needs: one step of reading that two far-apart clocks share. **If an event with two parties is what the log is made of, does that step come for free?**

**Yes:** from events that two clocks share, and no further assumption, the pull has to be straight.

**In part:** the shared step comes from such events, and something else has to be assumed before it binds the pull. Then the page names it and says how it compares with ensemble additivity.

**No:** events with two parties give no shared step, or they give it and a bent pull still hides the order.

**Circles to keep out:** 2.11, ensemble additivity or no signalling as a given; an event that is *said* to look the same to both parties, unless that is named as the assumption.

**Added when the actions came in:** a shared event's action only counts as an answer if the step comes from the events. If a joint action for the pair is simply put in, it is compared with ensemble additivity, and called the same demand if it is.

**Said beforehand.** 4.4.38's one history holds for births with any number of parents and any rule. So a rule for a bent pull will still leave one history, whoever takes part in the events.

## How the bars came out

**In part.** A shared step comes out of events with two parties, placed by hand, by counting a shared event's action once or by reading clocks since they last met. That it binds the pull has to be assumed besides, and on a pull that assumption is ensemble additivity. The circles were kept out: the assumption, that clocks tick page by page and hide their order, is named each time and used nowhere else. In the test with actions, the sizes and signs of the shared events are put in by hand, and so are the readings they lie behind.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_35__LogOfEvents.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_35__LogOfEvents.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_35__LogOfEvents.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a second or two. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) le1, le2.

## Assumptions

- The theorems don't rest on any of the three parts. Events wait for their parents and read nothing else, as in 4.4.38.
- `same_view_in_every_order`: any two events with one participant are one behind the other.
- The shared step: three meetings; the second lies behind one reading here and the far clock's two own readings, the third behind that reading and the far clock's reading now. The clocks disagree by one step at the second and agree at the third as at the first.
- Actions are whole numbers of steps here. The small log has eight events with one participant and two with both; the readings here and there can be any whole numbers. Which events lie behind which reading is a table written out by hand, for the shared ones too, and isn't worked out from a log's parents.
- That a clock that went and came back counts less is 4.1.7.1's, with its own assumptions. The numbers 10 and 8 are for travel at three fifths of the speed of light. In the picture the slopes are not to scale.
- Wherever clocks tick page by page: both clocks have the same pull, with its own zero, and tick page by page. That is a hypothesis of the theorem, not a finding about clocks.
- E4, E5 and E7 count by threes. The Lean doesn't rest on the script.

## Known vs new

| Piece | Status |
|---|---|
| One log of events, with views worked out from it | known: event sourcing in software |
| One event that names many things, none of them the one it belongs to | known: object-centric event logs (Berti and others 2023), made because filing each event under a single case bends the data |
| Order from what happened before what, with no shared clock | known: Lamport 1978 |
| Each party's view is the same in every order of independent steps | known: the theory of traces (Mazurkiewicz 1977) |
| Events as what the world is made of | known: causal sets (Bombelli, Lee, Meyer and Sorkin 1987); events that carry energy and momentum (Cortês and Smolin 2013); relational quantum theory, where events are interactions between systems (Rovelli 1996, and the Stanford Encyclopedia's entry) |
| The action of a free particle is its mass times its own time; it turns the arrow; it adds along a path | known: textbook; de Broglie 1924, Feynman 1948 |
| A turn that only the pair gets, where both went through one event, ties it | known: the controlled phase of quantum computing |
| Counting what lies behind either of two, once | known: inclusion and exclusion; the operation on dial minus one, page 1.2.1 |
| A clock that went and came back counts less | known: relativity |
| An event that carries an amount of action of its own | known as an idea: each element of a causal set brings an action of about one unit, its sign going up and down at random, or better a phase (Ahmed, Dodelson, Greene and Sorkin 2002, for the size of the dark energy). Action as a count of changes: Margolus, Toffoli |
| A sum of two with what they share taken off once, for actions | the same shape is known in field theory: a local functional of fields obeys F(φ₁ + φ₂ + φ₃) = F(φ₁ + φ₃) − F(φ₃) + F(φ₂ + φ₃), for φ₁ and φ₂ that live in separate places and a background φ₃ that both share (Buchholz and Fredenhagen 2020). It is said there of fields, not of two regions and their overlap. For regions *it fails* for the usual action of a causal set, which counts pairs: pairs with one end in each part are missed (Dowker, Liu and Lloyd-Jones 2024). For two pasts nothing is missed: a past that holds the later event of a pair holds the earlier one and all between them. So the rule here doesn't need each event to have its own amount; that is how the page states it |
| Odds of two far-apart regions with the common past put in once | known: quantum factorizability, formally so in field theory (discussed by Dowker and Sorkin 2023, who set it aside for a principle of their own) |
| An action that belongs to a pair and not to either, and ties it | known: the direct action of two charges has one term for both worldlines (Fokker 1929; Wheeler and Feynman 1949); two masses in superposition stay untied when the phases from their joint action split into a part for each, and are tied when a calculation gives phases that don't (Christodoulou and others 2022) |
| Quantum clocks that act on each other get tied | known: Castro Ruiz, Giacomini and Brukner 2017, through gravity |
| That the action of the shared past, counted once, or two clocks' disagreement at a meeting, is exactly one tied step between the two clocks' readings, and what else is needed for it to make a pull straight | ours as statements and Lean proofs. None found in this search (Dec 27, 2026: about a dozen searches and a dozen papers looked at, read in extracts, not whole). The pieces are all known, as the rows above say |

## Sources

"Looked at" means that extracts were read for this page, not the whole paper.

- L. Lamport, "Time, clocks, and the ordering of events in a distributed system", Commun. ACM 21 (1978) 558–565.
- A. Berti and others, [*OCEL (Object-Centric Event Log) 2.0 Specification*](https://arxiv.org/pdf/2403.01975), 2023. Looked at for this page.
- M. Cortês and L. Smolin, [*Energetic causal sets*](https://arxiv.org/abs/1308.2206v1), 2013. Abstract read for this page.
- [*Relational Quantum Mechanics*](https://plato.stanford.edu/entries/qm-relational/), Stanford Encyclopedia of Philosophy. Looked at for this page.
- L. Bombelli, J. Lee, D. Meyer and R. Sorkin, "Space-time as a causal set", Phys. Rev. Lett. 59 (1987) 521–524.
- A. Mazurkiewicz, *Concurrent program schemes and their interpretations*, Aarhus University, 1977.
- L. de Broglie, *Recherches sur la théorie des quanta*, thesis, Paris, 1924.
- R. P. Feynman, "Space-time approach to non-relativistic quantum mechanics", Rev. Mod. Phys. 20 (1948) 367–387.
- M. Ahmed, S. Dodelson, P. B. Greene and R. Sorkin, [*Everpresent Λ*](https://arxiv.org/pdf/astro-ph/0209274), 2002. Looked at for this page.
- D. Buchholz and K. Fredenhagen, [*A C\*-algebraic approach to interacting quantum field theories*](https://arxiv.org/pdf/1902.06062), Commun. Math. Phys., 2020. Looked at for this page.
- F. Dowker, R. Liu and D. Lloyd-Jones, [*Timelike boundary and corner terms in the causal set action*](https://arxiv.org/html/2501.00139), 2024. Looked at for this page.
- F. Dowker and R. D. Sorkin, [*An intrinsic causality principle in histories-based quantum theory: a proposal*](https://arxiv.org/pdf/2305.16828), 2023. Looked at for this page.
- M. Christodoulou and others, [*Locally mediated entanglement in linearised quantum gravity*](https://arxiv.org/pdf/2202.03368), 2022. Looked at for this page.
- E. Castro Ruiz, F. Giacomini and Č. Brukner, [*Entanglement of quantum clocks through gravity*](https://arxiv.org/abs/1507.01955), 2017. Abstract read for this page.
- [*Variational principle for the Wheeler–Feynman electrodynamics*](https://ar5iv.labs.arxiv.org/html/0901.1077), arXiv 0901.1077. Looked at for the direct action's form.
- T. Toffoli, [*Action, or the fungibility of computation*](https://www.taylorfrancis.com/books/9780429500459/chapters/10.1201/9780429500459-21). Abstract read for this page.
- N. Margolus, [*Looking at nature as a computer*](https://people.csail.mit.edu/people/nhm/looking-at-nature.pdf). Looked at for this page.

Fokker, Wheeler and Feynman (1949), Lamport, Bombelli and others, Mazurkiewicz, de Broglie and Feynman are cited from general knowledge, not reread.
