**Tree [3.3.3.4.36-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Does one shared action make the pull straight?

**What this is.** [3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md) found that two far-apart clocks need one step that belongs to both, or a bent pull gets through. [3.3.3.4.35](../3_3_3_4_35__log-of-events/README.md) got such a step from two events placed by hand. This page tries to do without the hand: let the two share **one action**, like two bodies that push on each other, and see which pulls are left. Parent: [3.3.3.4](../README.md).

**The answer: yes, with one condition.** Let both clocks tick on what the action gives, page by page. If two of the steps they share have no common measure but one, only a straight pull hides the order of the ticks. If they are all even, a zigzag pull gets through as well, and for pulls that read one gap the full list is proved. All of this is proved in Lean. **The same shared step ties two arrows.** What is not gained: that ticking page by page is still assumed, and with it the demand on the pull is worth exactly ensemble additivity, as before. (Ticking page by page is part (b) of the named reading *a hidden order*, which core result 2.11 rests on since Dec 29, 2026.)

## The picture

![Two columns. On the left the push grows by one for each step of the gap, and below it a pull whose dots lie on one straight line, with an arrow for each stride of one. On the right the push grows by two, and below it a zigzag pull: even dots on one line, odd dots on another, with an arrow for each stride of two](figures/sa1_shared_step.png)

Two things stand a gap apart, and between them there is one action, one number for each gap. **The push** is how much that number changes when one of them takes a step. (In physics: momentum is how the action changes from place to place.)

*Above:* the push itself changes as the gap grows. The height of a stair is **the shared step**: how much the push here changes because the *other* one moved. It belongs to both.

*Below:* a pull that hides the order must add the same for every stride of one shared step. With strides of one, all dots lie on one line. With strides of two, the odd dots may lie on a line of their own.

## The steps

**1. One action, two pushes.** If only the gap counts, move one side by a step and then the other. The gap is what it was, so the action is too. What the one step gave, the other takes back:

(S(x + s, y) − S(x, y)) + (S(x + s, y + s) − S(x + s, y)) = 0.

So the two pushes are **equal and opposite**, and that needn't be put in (`opposite_push_on_each_side_of_gap_action`). This is known: it is how Newton's third law comes from the sameness of space.

**2. What is shared.** Let each side stand at one of two places. The action is then a part for this side, a part for the other, and one thing more if both have moved (`sharedAction_equal_own_parts_add_sharedStep`):

shared step = S(a′, b′) − S(a, b′) − S(a′, b) + S(a, b).

*Shape:* three corners of a square lay a flat sheet, and the shared step is how high the fourth corner stands over it. By the gap, it is minus the bend of the curve. A steady push shares nothing.

**3. One line for every action.** Let the far clock have stood elsewhere at its reading before. A clock that goes on as it went counts "before" backwards. So if the clock here ticks first, the shared step is added to its readings, and if the far clock ticks first, it is taken away. The two orders write the same only if

P(gap + shared step) − P(gap) = P(gap) − P(gap − shared step).

That is written for one gap. A pull reads two, one to each neighbour, and the same holds if either moves or both move together. The last case is what rules out a twist, a pull like the product of the two gaps.

That is the whole argument (`pull_changes_equal_up_and_down_by_sharedStep`). It asks nothing of the action, not even that it goes by the gap.

**4. The first hope fails.** It was: *any* bent action leaves only straight pulls. A first trial, counting by fives, had said so. For whole numbers it is false. The square of the gap is bent everywhere, and by two, so all its shared steps are even. A pull that asks only whether a gap is odd or even hides its order there, and is not straight (`odd_or_even_pull_hides_order_on_squared_gap`). Counting by fives couldn't see it, because there two is as good as one.

**5. What holds instead.** A pull is straight **in strides of a shared step** (`pull_straight_in_steps_of_sharedStep`). And two strides make every stride that can be walked with them: whoever can walk in twos and in threes can go a single step (`evenInStepsOf_combination`). So:

> Let both clocks tick page by page on what the action gives, and let the order be hidden for all places and own amounts. If two of the shared steps have no common measure but one, only a straight pull hides the order (`pull_has_no_signal_when_order_hidden_on_sharedAction`). If all of them are multiples of g, any pull that repeats every g hides it too (`periodic_pull_hides_order_when_sharedSteps_are_multiples`).

One shared step of one is enough by itself.

**6. The full list, for a pull that reads one gap.** What gets through between the strides? Being straight in strides isn't enough. Half the gap, rounded down, is straight in strides of two, and it still shows its order on the square of the gap (checks A3, A4). What it adds for a stride of two is one, and it isn't straight in strides of one.

Let c be one shared step, and s(d) what the pull adds when the gap goes from d to d + c. Now let both clocks move at their left readings. With one order the far gap is changed by what the pull here gained, with the other order it is the other way round. The two have to come out the same:

P(e + s(d)) − P(e) = P(d + s(e)) − P(d).

From this it follows that the pull is straight in strides of s(d) as well. Two shared steps carry this over to any stride g that can be walked with them, as in step 5. The other way round, take s(d) for a stride of g: a pull that is straight in both gives g times either side as s(d) times s(e), and that doesn't care which is which. So:

> Let every shared step be a multiple of g, and let two of them make g between them. A pull that reads one gap hides the order exactly when it is straight in strides of g, and also in strides of whatever it adds for one of them (`one_gap_pull_hides_order_if_and_only_if_straight_in_strides_and_in_amounts`).

*Shape:* each riser of the staircase is itself a stride in which the stairs are straight. It is one argument for every g. With g = 1 only the straight pulls are left, with g = 0 all of them pass. *In between:* on the square of the gap, a pull that gives the gap itself where it is even and three times the gap where it is odd gets through. It neither repeats nor is straight, and it adds two or six for a stride of two. The first half of the condition was tried in check A3, and check A4 shows that it isn't enough. For the second half, pulls that are straight in strides of g were drawn at random (check A7), and none broke it.

**7. Arrows.** Turn a pair's arrow by the action the two share. The parts for each side turn each one's own arrow and tie nothing. What is left ties the pair (`tie_of_shared_action`):

tie = (all four arrows) × (the turn of the own parts) × (the turn of the shared step − 1).

So a pair with no arrow at nought is tied unless the shared step makes a whole number of turns. *It is the same condition again:* with half a turn for each step of action, the square of the gap never ties a pair, since its steps are even.

## Both sides

| | What one shared step does | Proved |
|---|---|---|
| **Clocks (relativity)** | with a step of one, or two with no common measure but one, a pull that hides which clock ticked first is straight | `pull_has_no_signal_when_order_hidden_on_sharedAction` |
| **Arrows (quantum)** | it ties a pair, unless it is a whole number of turns | `tie_of_shared_action` |

*Missing on the clocks' side:* why a clock ticks on every page of what it shares. *Missing on the arrows' side:* that a step on such tied arrows has to add, which 3.3.3.4.34 has for a tie of one; and why the action sets the arrow's turn, which is quantum theory's own rule and is put in here.

## Was it a circle?

- **Is the straight pull put in?** No. With a straight action no step is shared, and every pull with its own zero passes (`periodic_pull_hides_order_when_sharedSteps_are_multiples` with g = 0; check A3), so nothing else in the setup asks for a straight one.
- **Is it ensemble additivity in other words?** On a pull, yes. Where two of the shared steps have no common measure but one, each gives the other, for one pull on both clocks (`order_hidden_on_sharedAction_if_and_only_if_pair_tick_local`). That was to be expected, as on 3.3.3.4.34: whatever holds for the straight pulls and no others says the same of a pull.
- **Does "by the gap" do any work?** Not for the pull or the tie. It gives the equal and opposite pushes, and nothing else on this page.

## Can it stand in for the log built by hand?

Yes, for what that log was built to show. In [3.3.3.4.35](../3_3_3_4_35__log-of-events/README.md) two shared events were placed by hand.

| Put in by hand there | Here |
|---|---|
| two shared events | one action |
| their opposite signs | gone, for every action: the shared step is a difference of differences, so it brings its own signs |
| which readings they lie behind | gone: every reading has a place, and the result asks for all places |
| their size, one step | still a condition: two of the shared steps have no common measure but one |
| both clocks tick on every page of what they share | still assumed |

What comes in instead: that two clocks' readings share an action of their places at all, and that each reading may have any amount of its own.

## What it could become

- **A reason for the step of one.** The condition says that the two share action in the same smallest step in which they count. If a clock's reading and the shared action are the same kind of thing, that would follow. It would take a reason why a clock counts action. [4.1.7](../../../../4__gravity/4_1_7__ticks-along-a-path/README.md) has the known half: a clock at rest counts its mass times its time.
- **Neighbours may share just that step.** On a line of clocks that pull with strength one, the tick is a balance of pushes: a step in time counts its square, a stretch between neighbours counts minus its square, and the total doesn't tip exactly where the tick is kept. Squares share even steps. But that total is twice what the balance needs: with d(d + 1)/2 in place of d² the balance is the same, and neighbours share a single step (check A6 by numbers; [3.4.2.2](../../../3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md) proves the balance, on any net and for any strengths). That number isn't the same for d and −d, so each link gets a direction. It does no harm if one asks what a change costs beyond its own cost, as that page does. *Not settled:* neighbours read each other, and this page's two clocks don't; and in three directions the floor on the pull (axiom 3c) allows only a fraction of that strength.
- **A partner for a clock's own tick.** If every action is shared by two, a lone tick needs a partner. The likeliest one is its own other end: the reading before. Nothing here shows it.
- **Page by page.** This is the piece that is still assumed on 3.3.3.4.34, 3.3.3.4.35 and here. A result that gives it from something other than the pull would make all three pages count. *Since then* [3.3.3.4.37](../3_3_3_4_37__counted-once/README.md) gives it on a line, from what a reading is: the total of the actions behind it, each event once. That is assumed there. The straight pull comes out directly there, with a rest, so it isn't fed into this page's theorems on pulls.

## Assumptions

- Two clocks, four readings each: now, before, and the two neighbours. Each reading has a place and any amount of its own. Together they hold: own ∘ own ∘ S(place here, place there).
- S is any whole-number rule on pairs of places. "By the gap" is used in step 1 only.
- Each pull keeps its own zero (axiom 2b), and each clock goes on as it went. The far clock may pull by another rule than the one here, except in the two-way result and in the miss, which are for one pull on both clocks.
- Both clocks tick on that table page by page, and the order is hidden for all places and own amounts. **Assumed, not derived.**
- Step 6 is for a pull that reads the gap to one neighbour, the same pull and the same side on both clocks, and for shared steps two of which make g between them.
- In step 7 the action turns the pair's arrow, by a turn that takes sums to products. Put in by hand. "Tied" is for arrows whose product is nought only if one of them is, as for the usual ones.
- Not used: core result 2.11, ensemble additivity, no signalling. No axiom is added or changed.

Open: the full list for a pull that reads both gaps. The same argument should carry over, with four numbers where step 6 has one. That is neither proved nor checked here.

## Known vs new

| Piece | Status |
|---|---|
| Momentum is how the action changes from place to place; an action by the gap gives equal and opposite pushes | known: textbook mechanics |
| One action for two bodies, with the ends at different times | known: direct action between charges (Schwarzschild, Tetrode, Fokker; Wheeler and Feynman 1945, 1949) |
| A steady push ties no arrows; a tie needs a push that changes from place to place | known: [arXiv 2206.12897](https://arxiv.org/abs/2206.12897), read in extracts, for two masses |
| The tick of a wave on a line of whole steps is a balance of pushes, from one action | known: discrete mechanics (Marsden and West 2001) |
| A phase that only the pair gets ties it, unless it is a whole number of turns or one of their arrows is nought | known: the controlled phase of quantum computing |
| Equal changes up and down make a straight line, in strides of c; strides of two sizes with no common measure make a stride of one | known: Jensen's equation; Bézout |
| Which pulls that read one gap hide the order, for any common measure (step 6) | ours as a statement and Lean proof, short. Not searched for in print |
| That a shared action's step decides which pulls hide the order of two clocks' ticks, the sharp condition on whole numbers with its miss, and that one shared step does this for clocks and ties arrows | ours as statements and Lean proofs. Not searched for in print beyond the search on 3.3.3.4.35. Not new physics |

The classical papers are cited from general knowledge, not reread.

## Set down before the proof

**Yes:** for every action that is bent anywhere, only straight pulls hide their order. **No:** some bent action lets a bent pull through, and nothing repairs it. **Miss:** it holds with one more condition; then say the condition and show that it is needed. **Circles to look for:** the three above.

*How it came out:* the yes as first worded is false. With the condition of step 5 it holds, and step 4 shows that a condition is needed.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_36__OneSharedAction.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_36__OneSharedAction.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_36__OneSharedAction.lean). The clocks' results hold for values on any dial, through the operation and its steps. Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds: seven actions against ten pulls, on tables drawn at random, a line of clocks, and the condition of step 6 on pulls drawn at random. The list of what passes on the product 4·x·y was corrected after the first run: half the gap, rounded down, wasn't expected there. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) sa1.
