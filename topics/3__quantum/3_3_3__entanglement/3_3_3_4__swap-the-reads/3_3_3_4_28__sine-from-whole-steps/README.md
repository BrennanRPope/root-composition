**Tree [3.3.3.4.28-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Does the sine come out as an average of whole steps?

**What this is.** On a dial a pull goes in whole marks for each mark of the gap ([3.3.3.4.27](../3_3_3_4_27__held-length/README.md)), and the clock net pulls by the sine of the gap. This page asks whether the sine is what many whole steps look like together. **Partly.** Take histories that agree on a clock before and now, and let it go on by turning as before. In some of them a neighbour pulls it by the whole gap, in the others not at all. Add up the hands: for that tick the sum stands sideways by exactly that share of the sine. That is a height. The clock net turns its hands by an angle, and the two agree only while the share is small. The price is length. The square of the sum falls short by twice both shares times what the clock net charges for the link, and in a trial the average fades tick after tick. A path of quantum theory, with nothing across at first, makes the same mix and doesn't lose that square: it keeps it at right angles. One known identity, read on both sides, says how much is lost and how much is kept (Lean). Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

![A black hand, not pulled, and a blue hand, pulled the whole gap. A dashed straight line joins their tips. An orange hand ends a quarter of the way along that line, a quarter as high as the blue one, and short of the circle](figures/ws1_a_quarter_of_the_sine.png)

*Picture:* three histories in four aren't pulled, one is. All together they point to a place on the straight line between the two hands. Its height is a quarter of the sine. It lies inside the circle.

## 1. It depends on what is averaged

| What is averaged | What comes out |
|---|---|
| The marks, as numbers, over many histories | a straight line in the gap: the share times the gap (W1) |
| The arrows of many dials that all pull by the same whole number | whole marks for each mark again, however the dials are spread (W2) |
| **The arrows of many histories, some pulled by the whole gap and some not** | **the share times the sine, as a height, at every gap** (W3) |
| One history over many ticks | whole steps now and then. Its marks, averaged over the ticks, give the first row, and its arrows, for one and the same gap, the third (by counting) |

So a spread of dials doesn't make a sine. *A spread in whether the pull happened* does. The sine isn't put in: it is the height of the chord's end.

Other whole numbers may join in only if they balance. Pulls by two or more gaps must come equally often the other way, or the average has other waves in it (W4).

**The order stays hidden.** Every single history hides which of two such far-apart ticks came first, whatever whole numbers it pulls by here and there (`whole_pull_hides_order`). So everything counted over the histories hides it too, as long as what each clock does here isn't set by what happens there.

## 2. The price

> **What a mix of arrows loses of its square is the spread between them:** over every pair of histories, both shares times the square of the distance between their arrows.
> (`square_lost_by_mix_equal_spread`, for any finite number of histories and any shares)

Take a clock that goes on as it went, turning once more by its last turn, in histories that agree before and now. A share of whole pulls from one neighbour then gives both at once:

- sideways, the sum stands off by the share times the **sine** of the gap (`mix_of_coasting_and_pulled_hand_stands_sideways_by_share_of_sine`);
- its square falls short by twice both shares times **one minus the cosine**, which is the clock net's own cost for that link (`square_lost_by_mix_of_coasting_and_pulled_hand_equal_link_cost`).

So the sine and the cost of the clock net come out of one mix, one as its height and the other as its dip.

**Height, not turn.** The sine here is how high the sum stands across the unpulled hand, in units of a full hand. [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md) counts the sine of a straight pull on arrows the same way. The clock net's own rule adds its strength times the sine to the *angle* and keeps the hand full. The sum's own turn is the angle whose tangent is the share times the sine over what is left forward, one less the share times one minus the cosine. That is the share times the sine only while the share is small. At a share of one half and a gap of a quarter turn the sum turns 45 degrees and the net's hand 28.6 (W6).

**A gentler pull doesn't help.** *For one tick,* the square lost for each bit sideways is one less the share, times twice the tangent of half the gap (W6). So a small share loses no less for each bit. *Over more ticks,* it gets worse. Take a quarter of the share and twice the ticks, and the clock net's hands turn about as far as before. In a trial the average hands follow less and less: with shares of four in ten, one in ten, one in forty and one in a hundred and sixty, the net's hands turn by 11 to 14 degrees each time, and the average hands by 14, 7, 1 and half a degree (W10). *On this ring it's the ticks that do it.* Hold the share still, at any of the first three. After three ticks the average hands have made about nine tenths of the net's turn or more. After twelve, at four in ten there is no hand left to turn, about a hundredth of one, and at the other two they have made about a tenth of it or less. The longer it runs, the further the histories that were pulled early have run ahead of the rest.

## 3. Tick after tick, it fades

![Four dials. At first twelve orange hands, seven to be seen, reach the circle. After four ticks they are a little shorter than the grey ones. After eight they are less than half as long, and after twelve they are stubs near the middle](figures/ws2_the_average_fades.png)

Twelve clocks in a ring, one link in ten pulling at each tick. After one tick the average hands are within a tenth of a degree of the clock net's and hardly shorter. After twelve ticks they have about an eighth of their length left, and they no longer point where the net's hands point.

**Nor is the average a clock of its own, in general.** Two crowds can agree in their average before and in their average now, and a tick later, with no pull at all, their averages point opposite ways (`average_hand_does_not_fix_next_average`). What happens next is in the histories and not in their sum.

So the clock net, whose hands keep their length for good, is not such an average. Each history is a clock with a full hand and no sine. The sum has a sine and no full hand.

## 4. Where the lost length goes in quantum theory

![Two bars. A crowd of clocks: 4 kept and 16 lost. A path: 4 along and 16 kept across](figures/ws3_a_path_keeps_the_rest.png)

The tick of a path ([3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md)) with nothing in its across parts gives each cell, along, a mix of itself and the next cell. The shares are k·k and m·m. That is the crowd's mix, with the pull's share m·m of the whole.

> **The square that this mix loses is the square of the across part next door,** to the last whole number.
> (`square_lost_by_mix_of_two_cells_equal_square_across`)

*In words:* a crowd knows only the point on the chord. A path also knows how long the chord is, and writes that down at right angles. Nothing is lost, so it can go on.

A path's parts here are single numbers. A cell that holds a hand has two, and the same goes for each of them on its own.

## 5. Does it serve both sides?

| Side | What the one identity does there |
|---|---|
| **Relativity** | it gives the price of the sine: clocks that go on and are pulled in a share of histories lose the link's cost. The pull reads only the gap, so turning every hand alike changes nothing (`gapArrow_turned`) |
| **Quantum theory** | it says what the across part of a path's tick is for: it holds just what a crowd with the same shares would lose |

So the identity is read on both sides, and it is **not offered as a [shared piece](../../../../../docs/BOTH-SIDES.md)**. It is plain algebra and known. In both proofs the lost square could also be worked out in place, and the sine itself doesn't rest on it. What is worth having is where it lands on each side. A piece would be a result that needs it.

## 6. What this could become

**The lead: let histories add up as a path's arrows do, not as shares.** Shares alone give the sine and lose the length. The path has the same shares and an across part, and holds the total. So the clock net's pull may be the *along* half of a tick whose *across* half was left out. To try: give each clock's hand an across part of its own, tick it as a path does, and see what the pull on the hands is after many ticks, and what the across part would be for a clock. One guess is the clock's motion, since on [3.3.3.4.25](../3_3_3_4_25__gaps-carry-arrows/README.md) motions and gaps carry a path's arrow on a line. (Tried on [3.3.3.4.29](../3_3_3_4_29__clocks-with-an-across-part/README.md): the sine stays and nothing fades, but no clock keeps its length.)

## How it was found

**The spread was looked for in the wrong place first.** Many dials, all pulling by one whole number, seemed the natural crowd. Spread them as you like: if they all pull by the same whole number, the average turns in whole marks. Averaging the marks gave a straight line, which is the pull of core result 2.11 with a fraction for its strength, and no sine.

Then came the plainest mix, pulled or not pulled, and the sine was there at once. The rest of the page is about its price. That price turned out to be a number the clock net already had, the cost of a link. And the path's tick, written beside it, had the same two shares and one term more. That term is the price.

## Set down before the test

[3.3.3.4.27](../3_3_3_4_27__held-length/README.md) leaves two ways to hold a clock's length. One is a mark on a dial, and there a pull goes in whole marks for each mark of the gap, with no sine in it. The clock net pulls by the sine of the gap. Could that sine be what many whole steps look like together?

**Given.** A clock is a mark on a dial. It goes on as it went, and in each history the pull adds a whole number times the gap. Every history hides which of two far-apart clocks ticked first. What differs from history to history may be the clocks' marks or the whole number.

**What is averaged** has to be said each time, and four answers are tried:
1. the *marks*, as numbers, over many histories;
2. the *arrows* that the marks point to, over many dials that all pull by one whole number;
3. the arrows, over many histories whose whole number differs, in fixed shares;
4. one history, over many ticks.

**A yes:** for one of these the average turns by a strength times the sine at every gap, no sine is put in, and the average goes on doing so tick after tick, as the clock net does.
**A no:** none gives a sine without one being put in.
**Partly:** the sine comes out, but something the clock net needs is lost. Then the page has to say what is lost, how much, and where it could go.
**A miss:** shares picked gap by gap to make the sine fit; a match read off a graph and not worked out; a result with a job on one side only.

**Both sides.** *Relativity:* the average must be a pull between clocks with a zero of its own. *Quantum theory:* it has to say something about a path's arrows, whose tick ([3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md)) also mixes a cell with the next.

**Said beforehand.** An average of arrows is a mix of turned hands, so by 3.3.3.4.27 its length can't be held if it mixes two. A sine for a single tick looks likely on paper for the third answer. What happens tick after tick is not known.

## How the bars came out

- **Partly.** The third answer gives the sine at every gap as the *height* of the sum, for one tick, with no sine put in and every history hiding its order. The bar asked for a *turn* by a strength times the sine. That is met for small shares and missed for large ones.
- *What is lost:* the length. By twice both shares times the link's cost, at one tick, and gentler pulls over more ticks don't avoid it in a trial.
- *Tick after tick:* no. The average fades, and it doesn't say what comes next.
- *Where the length could go:* into an across part, as in a path. Proved for the path's tick, and not tried for the clock net.
- *Both sides:* the identity is read on each and needed by neither, so no shared piece is offered (section 5).
- What was said beforehand held: a sine for one tick, and a length that can't be held.
- *Put in by hand:* which histories pull; the share, a free number here, as the pull's strength was before; and that a history pulls by one whole gap or not at all. With other whole numbers in the mix other waves come in, unless they balance (W4).

## Future work

- The lead in section 6.
- *Where the share comes from.* A log that writes everything down would have to say why this history pulls at this tick and that one doesn't.
- *Whole pulls and three directions of space.* Averaged marks tick with a fraction for a strength, which three directions ask for ([`three_dims_whole_no_pull`](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md)). Whether the gaps of each single history stay bounded isn't looked at.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_28__SineFromWholeSteps.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_28__SineFromWholeSteps.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_28__SineFromWholeSteps.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), about a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) ws1 to ws3.

## Assumptions

- Finitely many histories, each with a whole-number share. Hands are whole-number arrows of one length; everything is grown by a common number in place of fractions.
- In Lean the sine is a sideways part and the cosine a forward part. No angle is used. So "sideways by the sine" is about the height of a sum, and not about how far it has turned.
- A history pulls by one whole gap or by nought.
- A clock goes on by *turning* as before, so each history's hand keeps its length. On 3.3.3.4.27 clocks go on *straight*, twice now less before as arrows, and lose their length even with no pull. That loss isn't in the price worked out here: all of the price is the mix's.
- The order that every history hides is that of two such ticks, one here and one far away. It isn't hidden from a far step that adds up arrows, which is the order 3.3.3.4.27 asks about. The mix itself is straight on arrows, but it isn't what a history does.
- For the sine and its price, all histories agree on the clock before, the clock now and its neighbour. After one tick they no longer do, and the result says nothing about the next.
- Whether a history pulls is settled without reading the clocks or the far path.
- Proved for one neighbour. With more, the shares of the neighbours' pulls add up where each history is pulled by one neighbour at most; that is not in Lean.
- The path starts with nothing across. The tick is 3.3.3.4.19's.
- Checked and not proved: the four ways to average (W1 to W4), the sum's own turn and the loss for each bit sideways (W6), the fading (W7) and the gentler pulls over more ticks (W10). The last two are counts over 20000 random histories on one ring with one start.

## Known vs new

| Piece | Status |
|---|---|
| A mix's lost square is the spread over pairs | known, an old identity (Lagrange) |
| An average of turned arrows is shorter, and fades under random turns | known: the characteristic function of a spread; dephasing in quantum theory |
| Its sideways part is the share times the sine | known in substance: a random turn's average has the sine in it |
| The sine of the clock net's pull and its link cost as height and dip of one mix of whole pulls | ours as a reading; not found stated, short search of what we know and no search in print |
| A path's across part holds just what a crowd with the same shares loses | ours as a reading; a short step from the tick keeping its total |
| All the Lean, for finite numbers and without choice | ours |

## Sources

No paper was followed. The first three rows of the table are textbook facts, cited from general knowledge.
