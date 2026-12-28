# The tick is a balance of pushes

**Tree [3.4.2.2-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.4 Path sums and the classical limit › [3.4.2 quantum action](../README.md)

**What this is.** Does the principle of least action come out of the theory, or does it have to be put in? This page follows one idea from the light in a glass of water to the clocks of the theory: what is left over at an event, when all the pushes on it are added up? Parent: [3.4.2](../README.md).

**The answer.** *Balanced* comes out, and *least* only sometimes. A clock's tick is a balance of pushes, exactly and on whole numbers. There is an action behind the tick only if each push is returned, equal and opposite. Balanced is also least only where the action bends up. Arrows that the same action turns have the balance too, on their whole sum, with nothing put in for it. These statements are proved in Lean; the angle of the light and the mirrors are worked out in the checks. The physics is known. What stays assumed is [below](#what-stays-assumed).

![Left, light goes from air into water; two equal arrows along the surface, before and after; two dashed routes cost more; below, a row of small arrows that line up near the crossing. Right, a flat line, an oval and a tight circle touch at one point where a route bounces](figures/bp1_refraction.png)

> **Names:** an *event* is a clock at a moment, a *leg* joins two events, and the *gap* is what the one shows less what the other shows. The *push* is how much the action of a leg changes when one end moves by a step. Some of these words mean other things on other pages: see [NAMING-COLLISIONS](../../../../docs/NAMING-COLLISIONS.md).

## The steps

**1. The test: light into water.** A step in air costs 3 and a step in water 4 (water's index is about four thirds). The surface is the same all along, so it can't take a push along itself. If nothing is left over at the crossing, the push along the surface is the same before and after:

3 · sine(angle in air) = 4 · sine(angle in water).

That is the known rule of refraction, and no route was compared with another. The route of least cost, worked out separately, crosses at the same place ([checks B1, B2](checks_output.txt)). Across the surface the pushes differ. There the surface is a partner, and takes the rest.

**2. A first miss: balance on each leg isn't balance at an event.** If the action goes by the gap, the pushes at the two ends of a leg are equal and opposite ([3.3.3.4.36](../../3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_36__one-shared-action/README.md)). It is tempting to stop here. But take legs of 1 and 3, with the square of the gap for an action. Move an event a step up and a step down, and compare. Each leg's two ends cancel, and 8 is left over at the event between them, toward the longer leg (B4). *A leg is one push with two ends. An event is where legs meet.* So balance at an event is a second question.

**3. A second miss: "no single event can do better" is too weak for least.** Gaps of 0, 1 and 2 pass that test and cost 5, while 1, 1 and 1 cost 3 (B5). Every event is off by a step at most, and it adds up along the path. So a statement about least has to speak of all changes at once.

**4. What any change does.** Let the action of a leg be the triangle of its gap, d(d + 1)/2, times a weight. (Counted from both ends this makes the square, d² = d(d + 1)/2 + (−d)(−d + 1)/2.) Two gaps end to end make two triangles and a rectangle. Add that up over any finite net of events, and for a history x and a change h, of any size and at any number of events:

> **A(x + h) = A(x) + A(h) − Σ over events of h(e) · push(e)**
> (`action_after_change_equal_own_actions_less_change_times_push`)

Here push(e) is what is left over at e, all its legs added up. *Shape:* a slope and a bend. The slope is the push left over, and the bend is the same wherever one stands. Nothing is dropped, so nothing has to be small.

**5. So balanced has a plain meaning.** The pushes balance at some events exactly when every change of those events costs just what it costs by itself: A(x + h) = A(x) + A(h) (`pushes_balance_if_and_only_if_change_costs_only_its_own_action`). *Picture:* standing on level ground. In squares it is the middle of a mirror: a change and its opposite cost the same, A(x + h) = A(x − h) (`pushes_balance_if_and_only_if_opposite_changes_cost_the_same`).

![Left, a dot showing 4, joined up to 6 and down to 1, its own readings after and before, and sideways to 2 and 5, its neighbours, with the four pushes written beside them. Right, a bowl, a flat line and a hill through one point, with a change and its opposite at equal heights](figures/bp2_four_pushes.png)

**6. The tick is such a balance.** At every event a clock is pushed by its own reading after, by its own reading before, and by the clocks it is linked to. Give a step in time the weight one, and a link between two clocks minus its strength. Then:

> Every clock keeps its tick at every inner moment exactly when the pushes there leave nothing over but its rest (`tick_kept_if_and_only_if_pushes_leave_only_rest`).

The tick is the one of [core result 2.11](../../../../docs/AXIOMS.md), on any net: next = 2 · now − before + rest + the sum of strength times gap. Without a rest the pushes balance. **A rest is a push that nobody returns.** For clocks without a rest, that pull each other equally, the tick is kept exactly when any change of the inner moments and its opposite cost the same, with steps squared less stretches squared for the action (`tick_kept_if_and_only_if_opposite_changes_cost_the_same`).

**7. In halves as well.** [3.3.3.4.36](../../3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_36__one-shared-action/README.md) found that squares share even steps only, and that triangles, half of that, share a single one. The balance holds for triangles too, with each leg counted once (`tick_kept_if_and_only_if_change_costs_only_its_own_action`). A triangle isn't the same for d and −d, so each link is listed in one direction. Which one makes no difference to the result, on any net and for any strengths: turning a link round changes the action by the gap itself, and a change pays for that in its own cost. In squares no direction is needed. One theorem has both: it asks only what a leg and its way back add up to.

**8. An action only for pushes that are returned.** Is there always one number behind the ticks? Move clock i and look at the push on j, or move j and look at the push on i. One number has to answer both the same, because it is the same corner of the same little square. So:

> There is one action whose changes are the pushes of the ticks exactly when mass times pull is equal at both ends of every link (`clocks_have_one_action_if_and_only_if_pushes_returned`, and trials in B7).

With a pull that isn't returned the clocks still tick, but no action stands behind them. So *equal and opposite* isn't an ornament: it is what turns a tick into a balance of one action. The masses may be any whole numbers. They let the pulls differ as long as the pushes agree.

**9. Arrows have it on the whole sum.** Take one event, let it show anything on a round of places, and give each history an arrow, turned by the action. Counting from the next place on changes nothing, since every place is counted. So:

> Σ over places of (arrow) · (turn by the push left over − 1) = 0
> (`any_arrows_times_turn_by_push_less_one_add_to_nought` for any action, `arrows_times_turn_by_push_less_one_add_to_nought` for that of a net, with the very push of step 4)

No balance was put in. *Picture:* a closed walk of arrows. For a surface that is the same all along, the push left over is the same at each place, and then the arrows cancel altogether unless that push is a whole turn (`arrows_along_even_surface_cancel_unless_push_is_whole_turn`). This needs numbers in which a product is nought only if one of its parts is, as the usual arrows have. Lean proves the cancelling, and the angles are read from it. No push left over is the angle of refracted light again. With one whole turn for each place, or two, it is how a grating sends light off to the side.

## Smallest, largest, or only balanced?

Three mirrors that touch at one point have the same balance there, equal angles. On the flat one the route is the shortest nearby, on the oval all routes are equal, and on the tight one it is the longest nearby (B3, right half of the first picture). So balance sees the direction of the mirror, and least depends on how it bends.

For the clocks, a balanced history is least exactly when no change of the free events costs less than nought by itself (`balanced_history_least_if_and_only_if_no_change_costs_below_nought`). A clock that swings against a still partner comes round after 6 ticks. Over 2 ticks the balanced run is least, over 3, half a swing, it ties, and over 4 some changes cost less (B8). Steps in time count for the action and stretches against it, so *least for a short while, and then only balanced* is the rule. Nature does the same (known). This is another number than the one that axiom 3c gives a floor: that is the kept quantity, in which stretches count for and not against.

## Both sides

| | What the balance does | Proved |
|---|---|---|
| **Clocks (relativity)** | each clock, without a rest and pulled by gaps, equally from both ends, keeps its tick exactly where a change and its opposite cost the same | `tick_kept_if_and_only_if_opposite_changes_cost_the_same` |
| **Arrows (quantum)** | the turn by the push left over is no turn on the whole sum | `arrows_times_turn_by_push_less_one_add_to_nought` |

Both rest on the line of step 4, and the build checks that they do ([both sides](../../../../docs/BOTH-SIDES.md)).

*Why the balanced histories are the ones seen* is the known next step for arrows: off balance they wind round and cancel, so that with many turns for each unit of cost the crossings near the balanced one carry the sum (B10, by numbers). It doesn't matter there whether the balance is least or most.

## Was it a circle?

- **Is "balanced" only the balance equation under another name?** For a path of its own, yes: "nothing is left over at an event" *is* that equation, said as bookkeeping. For the clocks, no: the tick has its own reasons ([2.11](../../../../docs/AXIOMS.md), [the two entries](../../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/6_2_9_3_1_1__two-entries/README.md)), and that it is a balance is a result. For arrows, no: it comes from counting every place once.
- **Is least put in by the choice of the action?** No. The same action is least over 2 ticks and not over 4.
- **Does the action explain the tick?** No, it says the same thing. What is gained is one number for a whole net of clocks, a reason to ask that pushes be returned, and a line that arrows share.

## What stays assumed

- **That a path of its own leaves nothing over at its events.** The tick is about what a clock shows. That the *place* of a thing ticks like that isn't shown here. For slow clocks of one mass, pulled equally from both ends, it can be traded: if a thing's place is read as the middle of a crowd of arrows, and the crowd starts even about it, then nothing is left over at the later events ([3.4.2.3](../3_4_2_3__middle-of-a-crowd/README.md)). It stays assumed for light, for clocks near light speed ([4.1.7.2](../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_2__straight-path-has-most-ticks/README.md) left the same question open) and where a pull isn't straight.
- **That the action turns the arrow, and that arrows add.** This is quantum theory's own rule.
- **What a step costs in water.** The checks use four thirds of a step in air. Light that meets matter many times on its way would give a cost that grows with the length of the way, the form that refraction needs. The number isn't derived.

## What it could become

- **A clock's path from its arrows, near light speed.** For slow clocks [3.4.2.3](../3_4_2_3__middle-of-a-crowd/README.md) has it for the middle of a crowd that starts even. For fast ones it takes a weight for each turn of a path; [4.1.7.4](../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md) has a first one.
- **Least on whole numbers.** Step 3 has a repair: if one and the same push fits every leg of a path, the path is least among all with its ends, where the legs' actions bend up. It has a short argument by hand and trials, and isn't proved in Lean.
- **A reason for returned pushes.** Step 8 says what they are worth. That interactions are always shared by two would give them.

## Assumptions

- A finite net of events, whole numbers, any weights on the legs. The action of a leg is the triangle or the square of its gap. For other actions step 4 doesn't hold as it stands, and step 9 does in its first form.
- The clocks tick as in core result 2.11, on any links, the first and the last moment held. A rest is allowed in step 6, and none in step 7 and in the statement in squares.
- In step 8 there is at least one inner moment. The changes are asked for there, for steps of one: each is minus twice the mass times the push, up to an amount for each event that is always the same.
- In step 9 a turn takes sums to products, and comes home after all the places and after a triangle of them. The first is enough for an odd number of places, by hand, and with every leg counted both ways, where whole rounds are proved to turn no arrow (`goesRound_legAction` on [3.4.2.3](../3_4_2_3__middle-of-a-crowd/README.md)). B9 tries both. That the arrows of an even surface cancel unless the push is a whole turn also needs numbers in which a product is nought only if one of its parts is. In pairs of numbers it can fail (the test file has such a pair).
- No axiom is added or changed.

## Known vs new

| Piece | Status |
|---|---|
| The rule of refraction, from least time or from the push along the surface | known: textbook optics. The second is Descartes's and Newton's way, who took light to be faster in water; with the push as the slope of the cost it comes out slower, as measured ([arXiv 2503.04206](https://arxiv.org/abs/2503.04206), read in extracts) |
| On whole steps, balance is "push in = push out" at every event | known: discrete mechanics (Marsden and West 2001; see also [arXiv 0911.2258](https://arxiv.org/abs/0911.2258), read in extracts) |
| A quadratic form is level at x exactly when it is even about x, and there A(x + h) = A(x) + A(h) | known: textbook algebra |
| The leapfrog tick on a line or a net is the balance of steps squared less stretches squared | known: discrete mechanics |
| An action exists only for returned pushes | known: Helmholtz 1887; for whole steps [arXiv 1203.1209](https://arxiv.org/abs/1203.1209), read in extracts |
| Least for short times and then only balanced | known: Jacobi; [Gray and Taylor 2007](https://eftaylor.com/leastaction.html) |
| The balance on the whole sum of arrows | known: the equations of Schwinger and Dyson; here the telescoping of a round sum |
| A steady push and a surface with even marks: arrows cancel except at whole turns | known: the grating; a geometric sum |
| Core result 2.11's tick put as a balance of pushes, with the rest as what they leave over, and one exact line on whole numbers under both the clocks' balance and the arrows', in Lean without real numbers or choice | ours as statements and proofs, short. Not searched for in print beyond the sources above. Not new physics |

Sources without a link are cited from general knowledge.

## Set down before the proof

**Yes:** the tick is a balance on any net, for squares and for halves, and the arrows' line rests on the same piece. **No:** some net or some strength where the tick is kept and the balance fails. **Miss:** it holds for one side only, or only for small changes. **Circle to look for:** balance put in under another name.

*How it came out:* a yes, for the tick and for arrows. The two misses of steps 2 and 3 came first, on paper, and shaped the statement: at events and not on legs, and for all changes at once.

## Files

Lean, with no real numbers and no choice: [`Lean_3_4_2_2__BalanceOfPushes.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_4_2_2__BalanceOfPushes.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_3_4_2_2__BalanceOfPushes.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds. B6 and B7 try the clocks' statements from their plain words on nets drawn at random, with the ticks and the action counted apart. B9 tries the arrows' on rings of places: for any action, for the action of nets drawn at random, and for a steady push. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) bp1 and bp2.
