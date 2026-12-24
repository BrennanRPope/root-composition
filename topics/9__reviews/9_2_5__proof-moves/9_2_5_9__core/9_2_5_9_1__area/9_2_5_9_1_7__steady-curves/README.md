# A curve that never stops is never read as rest

**Tree [9.2.5.9.1.7-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_7__SteadyCurves.lean`, `Lean_9_2_5_9_1_7__SameCurve.lean`

> **Names:** some words on this page (aggregate, reading, trade, needle, strength, steady, wall, follows, pairing) also mean something else in standard
> math, physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

Think of a chain of steps as an event log that only grows: nothing in it is overwritten, and an undo is one more entry. Replaying the log builds its
**full structure**, with every length, rectangle and box kept as its own piece (page [9.2.5.9.1.5](../9_2_5_9_1_5__full-structure/README.md)). Any choice of
entries, replayed in order, builds a structure, and two structures are the same only when the same entries were chosen in the same order
(`fullStructure_injective`, whatever the entries are, undone steps included). So the full structure forgets nothing.

The **layer aggregates** are the totals read off that structure, one for each order of directions. The totals can forget: two different logs can have the
same ones. This page and page [9.2.5.9.1.6](../9_2_5_9_1_6__undone-steps/README.md) ask which logs those are.

For steps in one piece, page 9.2.5.9.1.6 has the answer: logs that differ by steps of nothing, by a step against its own undo, and by *trades*. A trade
swaps two steps around an undone one: "a, undo b, c" becomes "c, undo b, a". When the tips of the three steps share a straight line, both logs have the
same totals, so the totals can't tell whether a or c came first.

For a curve they can. **A curve that never stops and never turns straight back loses only its clock:** how fast it was walked. **And the two logs of a
trade then have different totals, so the totals show which step came first,** unless all three steps run along one line through the start, or two of them are
the same.

Status: working. All three results below are proved in Lean, with no `sorry`, no axiom of choice and no real numbers; the third for curves without
corners, and by hand with corners. That layer aggregates pin down such a curve has long been known; the route is what may be new. The names are
provisional and nothing here is in the move register. Parent: [9.2.5.9.1 Area and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_7__SteadyCurves.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_7__SteadyCurves.lean) (results 1 and 2) and
[`Lean_9_2_5_9_1_7__SameCurve.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_7__SameCurve.lean) (result 3).

| Result | Status |
|---|---|
| 1. Once each step is taken in two strides, the layer aggregates can tell which of the two swapped steps came first, with the same two exceptions | **Lean**, `yield_equal_layer_aggregates_of_trade_in_two_strides_iff` |
| 2. A curve that never stops and turns gently has an entry visibly above zero | **Lean**, `Curve.yield_positive_entry_of_steady_curve` |
| 3. Two such curves with the same layer aggregates go to the same places in the same order: only the clock and the starting point can differ | **Lean**, `yield_curves_follow_each_other_of_equal_layer_aggregates`; with corners short of straight back, **by hand**, numbers checked |

## 1. What becomes of the trade

![Left, two walks round the same three steps enclose two kinds of area that cancel. Right, tips of steps cut into one, two, four and endlessly many strides: a straight line, then ever more bent parabolas](figures/the-trade-shows.png)

**The trade sweeps nothing on balance.** Changing "a, undo b, c" into "c, undo b, a" moves the walk across a six-sided patch. Its area, counted
with sign, is twice the triangle of the three tips, so it is zero exactly when the tips share a line.

**But that is only the first layer that could show the swap.** Cut a step v into n strides of v/n, and its tip gains a second layer:

| Equation | Shape |
|---|---|
| (1 + v/n)ⁿ = 1 + v + ½(1 − 1/n)·v·v + … | one stride: the tip lies flat; more strides: it lifts off |
| along a line b + s·q, the lift is ½(1 − 1/n)·s²·q·q | the tips of a line lie on a parabola |

A straight line meets a parabola twice at most, so three tips never share a line any more. In Lean, for two strides: **the outer two can change
places only when two of the three steps are the same, or all three run along one line through the start.** The first layer to show the
difference is the fourth, where it is t(t − 1)·qᵢ²·(bⱼqᵢ − bᵢqⱼ) (`trade_in_two_strides_fourth_layer`): zero at the two meeting points t = 0 and t = 1,
and when q runs along b. For three strides and for a curve the same was checked on examples.

So a trade goes unseen only when each step is taken in one piece. For a curve it shows in the layer aggregates, apart from the two exceptions. Along one
line through the start, swapping only changes the order of walking on and back along that line.

## 2. The needle

![Left, a curve with needles that follow its direction, closer at strength 12 than at strength 2. Right, the pull after corners of 60, 120 and 170 degrees climbs back to 1, and after a corner straight back it stays at minus 1](figures/the-needle.png)

Read the layer aggregates at a strength L. A reading is a size y and a needle Y, starting at y = 1 and Y = 0. A short step v changes both:

| Equation | Shape |
|---|---|
| Y becomes Y + L·y·v | the step pulls the needle its way |
| y becomes y + L·(v·Y) | the needle's pull along the step feeds the size |

The size is made of layers: it is the total of the entries at words of equal pairs, i i, then i i j j and so on, each times its power of L²
(`develop_eq_layers_add_remainder`). For a curve that stands still it is 1 at every strength.

**One inequality does the work.** Walk at speed 1, let p be the pull of the needle along the walk as a share of y, and let K bound the turning. Then

  **p′ ≥ L·(1 − p²) − K**

With K = 0 this is the rule for adding speeds, where the fastest is 1 and p = tanh(L·t). The size grows at rate L·p. Read more strongly than the curve
turns, p climbs close to 1 and stays there, so y grows about as fast as e^(L·length): **the reading grows at the rate of the length.**

**The wall is straight back.** The rule rests at p = 1 and at p = −1. A gentle turn never gets near −1. A corner throws p down, and it climbs
back from anywhere above −1. Only a corner straight back lands on −1 itself and stays there, while the size shrinks back the way it
came. This takes the place of the wall of page [9.2.5.9.1.4](../9_2_5_9_1_4__signature/README.md), where a step had slope 0, and of the step w of
page 9.2.5.9.1.6.

![Left, a loop and a stretch walked and walked back, both ending where they start. Right, the logarithm of the loop's reading rises along strength times length; the other stays at 0](figures/loop-or-back.png)

A loop shows the difference. It ends where it started, so every length in its layer aggregates is 0, and so is the total of the first equal pairs.
Its reading still rises.

### What Lean proves

A curve on fractions, with a top speed, is *steady* (`Curve.Steady`) when

- **it never stops:** over any short enough time h it moves by at least a set speed times h;
- **it turns gently:** two neighbouring stretches of time h differ, as steps, by at most a set number times h².

These are differences, not derivatives, so nothing has to be differentiable and nothing has to be decided. **Then some entry of its layer aggregates is
visibly above zero** (`Curve.yield_positive_entry_of_steady_curve`), so its layer aggregates are not that of rest (`Curve.layerAggregates_ne_rest_of_steady`).
The graph of any height with a bounded bend is steady (`Curve.graphSteady`).

The proof runs on a cut of the curve, in fractions only:

| Step | Lean |
|---|---|
| each step gives the pull 4·K·h²·y at the right strength, a turn takes at most 2·K·h²·y, and the strength costs at most K·h²·y more | `turn_costs_little`, `short_step_pulls_little` |
| so the pull never falls below K·h² for each step so far, and the size gains an amount that does not depend on how fine the cut is | `SteadySteps.invariant`, `SteadySteps.grows` |
| past the first N layers of equal pairs, all the rest together add at most (1/16)^N of a fixed number | `RoomToGrow.remainder_within` |
| so one of the first layers holds a definite share, and one word in it does | `pairedTotal_lt_somewhere` |
| the cut can be made fine enough that the curve's own entry is above zero there | `Curve.yield_positive_entry_of_steady_curve` |

It is one argument for the whole curve, and it hands back the word, not only the news that one exists.

## 3. Same layer aggregates, same curve

![Left, two curves from one start, walked along the first and back along the second. Right, the reading of that walk against the square of the strength: flat at 1 when both are one curve walked by two clocks; for two different curves it dips below 1 on the left and shoots up on the right](figures/there-and-back.png)

**Two curves that never stop and turn gently, with the same layer aggregates, go to the same places in the same order.** Only the clock and the starting
point can differ (`yield_curves_follow_each_other_of_equal_layer_aggregates`). In Lean, *follows* (`Curve.Follows`) means: for every ε there is a rising
match of times, starts matched, that keeps the two places within ε, each place seen from its own start. The theorem says that each curve follows the other.

**The idea.** Pick a stop on each curve, equally far along. Walk the rest of the first curve, then back along the rest of the second. If the curves are one,
this walk undoes itself and reads as rest. The proof goes the other way: it shows that the reading of this *there and back* stays bounded at every
strength, and that such a walk gets nowhere. So the two stops are at one place.

| Step | Equation | Shape |
|---|---|---|
| a steady walk of length ℓ at strength L reads between e^(L·ℓ), over a fixed number, and e^(L·ℓ) | q = y + L·(Z·v)/\|v\| becomes exactly q·(1 + L·\|v\|) in a step, and a turn costs it at most a factor 1 + ζ | the size and the pull together stretch like a straight walk |
| there and back is a pairing of two readings | y·y′ − w·Z·Z′, with w = L² | how far apart two points of hyperbolic space are |
| both whole curves have one reading, so there and back stays under a fixed number | (1 − a·b) ≤ 2(1 − a·c) + 2(1 − b·c), by the square of a + b − 2c | two places on the way to one far place, equally far along, are close together |
| below w = 0 a reading turns instead of growing | y² + \|w\|·Z² grows only in second order | a turn of a sphere, not a stretch |
| a series in w that stays bounded on both sides of 0 is constant | its first coefficient is at most a share log(n)/n of the bound, for every n | a polynomial with 2n coefficients can't hide its value at 0 from n places on either side |
| the first coefficient is ½·\|how far the walk got\|² | y = 1 + w·Σ(pairs) + … | the first layer of equal pairs |

The fifth step is where both signs are needed: cos √w stays bounded to the right of 0 and is not constant. The layers past the first 2n add little up to
a strength in step with n, so a polynomial does for the series. Everything happens on one fine cut, in fractions, by one argument for the whole curve.

| Step | Lean |
|---|---|
| the reading keeps up with the length | `Paced.keeps_up`, `Paced.growth_le`, `carry_within_growth` |
| there and back is a pairing | `carry_thereAndBack` |
| four points | `pairing_four_points`, `Ready.pairing_le` |
| equal totals give equal lengths, and the stops are matched by length | `Ready.length_le`, `match_by_length` |
| below 0 a reading turns | `carry_turns` |
| no hiding at 0 | `value_at_middle_within` |
| there and back gets nowhere | `RoomToGrow.gets_nowhere` |
| curves with the same layer aggregates have readings that close in on each other | `Curve.readings_near` |
| for every stop of a fine cut, then for every moment | `Curve.Steady.stops_follow`, `Curve.Steady.follows` |

**What corners would take in Lean.** Only the first step uses that the curve turns gently. At a corner the pull can point back for a while, so the bound
has to start from a pull of −1 + c instead of 0, and lose a factor there. The other steps never look at the turning.

## 4. The same with corners (by hand)

This is an older route to result 3. It is longer, and it covers corners, which the Lean proof does not.

Take curves walked at speed 1, made of finitely many stretches that turn gently, joined at corners that are not straight back: at each corner the
old and new directions have u·u′ ≥ −1 + 2c with c > 0. Straight pieces are the case K = 0.

**The needle keeps up.** Let e = 1 − p be how far the pull falls short. After a corner p ≥ −1 + c for large L, and the inequality above
gives e ≤ C/L + C′·e^(−L·t), t being the time since the corner. So L times the total of e over the walk stays below a number M that does not depend on L, and

  e^(L·T − M) ≤ y ≤ e^(L·T).

Two curves with the same layer aggregates have the same y at every L, so the same length T.

**The length is a clock.** Read the first part of the walk at strength L from the start (needle z, size y) and the rest at strength L + s from the end
(needle z′, size y′). Let W(t) be the two readings multiplied together at time t, W = y·y′·(1 + z·z′). Then, exactly,

  W′ = −s·(W − y·y′·(u − z)·(u − z′)).

Both needles point along the walk, except just after the start or a corner for the one, and just before a corner or the end for the other, never both at
once. So the last term is small, and W(t) = W(T)·e^(s(T − t)) up to a factor that goes to 1 as L grows. The numbers bear this out, with an error
that falls faster than 1/L.

**So every moment can be read off.** The total of W(t)·u(t) over the walk is a sum over entries of the layer aggregates, with one letter marked. Divide by W(T) and let
L grow: the layer aggregates fix the total of e^(s(T − t))·u(t) for s = 0, 1, 2, …. These are the powers of e^(T − t), and polynomials come as close
as wanted to any steady function (Bernstein's polynomials, constructive). So the layer aggregates fix u at every time off the corners. ∎

**For straight pieces with fraction coordinates** this settles the whole question. Leave out steps of nothing and join neighbours along one line through the
start; what is left never turns straight back. So two such walks have the same layer aggregates exactly when the same walk is left of both.

## How it was found

1. **The heights did not carry over.** Page 9.2.5.9.1.6 lowers a chain through finitely many heights. A curve's straight piece acts as e^v, which is
   not a ratio of polynomials, so the space of its suffixes has no finite set of heights to go down.
2. **Layer by layer went nowhere quickly.** The trade in two strides leaves layers one to three untouched once the tips share a line. Only the fourth shows it, and by
   hand the third looked like a proof that a curve's layer aggregates can't show a trade either.
3. **Asking when the swap fails gave the parabola,** and with it the picture: a trade goes unseen only for steps in one piece.
4. **For curves, growth took the place of zero.** Instead of a reading that hits 0, take one that must grow. The known tool is the development of a path
   into hyperbolic space. The size and needle are its simplest coordinates, and the proof shrank to one inequality.
5. **Speed 1 was not needed.** Written with differences, the turning bound covers changes of speed as well, which let the Lean proof stay on fractions.
6. **The first proof of result 3 was the wrong one to build.** It reads a clock off the curve and then rebuilds the direction at every moment, which needs
   approximation by polynomials. Asking instead why there and back should be rest left one number to show zero, and strengths on both sides of 0 did it.

## What is checked

[`checks.py`](checks.py), saved output beside it; [`needle.py`](needle.py) holds the readings.

- Exact, on fractions: the area of the trade; the trade on three tips on one line off the start, for one stride (always holds), two, three and endlessly
  many (never holds), over 324 triples.
- Floating point: the lag of the needle, the clock's error, the cost of a corner (the factor (1 + cos)/2), a walk out and back, and a loop.
- The gain of a chain cut into 40, 160 and 640 steps, which does not shrink.
- For result 3: exact, on fractions, the pairing of there and back and the shares at 0; in floating point, the first layer, the four points, and there and back
  along one curve by two clocks and along two different curves.

## Assumptions

- Result 1: a field where equality can be decided, in which 4 is not 0, and finitely many directions.
- Result 2: an ordered field whose order can be decided and whose whole numbers have no upper bound (the fractions), curves with fraction places at fraction
  times, as on page [9.2.5.9.1.1](../9_2_5_9_1_1__curved-edges/README.md), and bounds that are given: top speed, slowest speed, turning.
- Result 3, in Lean: the assumptions of result 2, for both curves, and that each takes some time. The conclusion holds in the directions in which the curves
  are steady. That two curves which follow each other are one curve by two clocks is the usual reading, and is not stated in Lean.
- Result 3 with corners, by hand: constructive reals; the corners and the bounds are given. Nothing else has to be decided.
- By hand only: result 3 with corners, and the area of the six-sided patch in the limit of small steps.

## Known vs new

| Here | Status |
|---|---|
| layer aggregates determine a curve up to its clock and stretches walked back | **known**: Chen for piecewise smooth curves that don't double back, Hambly and Lyons for every curve of finite length, and a shorter proof in 2026. That a curve with a continuous direction must show within a known layer is also Hambly and Lyons |
| reading a curve back from its layer aggregates | **known** for smooth curves and for straight pieces (Lyons and Xu, two papers) |
| straight pieces: the merged walk is the unique shortest one | **known** (the piecewise linear loop group, as in the 2025 paper on surfaces below) |
| moves of curves that sweep no area, and their agreement with walking back | **known** as thin homotopy |
| the development into hyperbolic space, and its growth at the rate of the length | **known** (Hambly and Lyons) |
| the layer aggregates show a trade from the second stride on, and the parabola of tips | **not found in print**, in a short search. It is a small computation |
| result 2 on fractions, with a gain that does not depend on the cut, constructive and in Lean | **ours**: the route and the formal proof, not the fact. No finished formal proof about signatures of curves was found |
| result 3 | the statement is **known**. The proof in Lean, on fractions and with no choice, is **ours**; no finished formal proof of it was found |
| the route of result 3: there and back bounded at strengths on both sides of 0, so it gets nowhere | **not found in print**, in a short search. Its parts are known: the hyperbolic development, the four-point condition, central differences, and that a series of slow growth bounded on a line is constant (Phragmén and Lindelöf, Liouville). Treat it as possibly new, not as new |
| result 3 by the length as a clock | **not found in print** either, in a short search; possibly new |

**Is there a lead?** Yes, a modest one. Result 3 is a constructive proof, checked by computer, that layer aggregates pin down a curve. The fact is
settled by others, so its worth is in the proof and the picture. The proof only uses finitely many readings, so it should give what the known proofs by
contradiction don't: how close two curves must be when finitely many of their totals agree up to an error.

## Next steps

- **How many totals settle how much.** Read off the Lean proof how many layers, and how exactly, fix a curve to within ε. The proof already runs on one cut
  and finitely many strengths.
- **Corners, in results 2 and 3.** The hand proof covers them. The Lean proof needs the pull tracked as a share of the size from below −1 + c upwards.
- **Any curve with a top speed.** Whether a curve ever stops can't be decided in general. The likely form has an error: layer aggregates that agree closely in many
  layers come from curves that agree closely once what is walked back is cut away.

## Sources

Consulted online in December 2026 for the points named here, through summaries, not read in full.

- B. Hambly and T. Lyons, "Uniqueness for the signature of a path of bounded variation and the reduced path group", *Annals of
  Mathematics* 171 (2010). https://arxiv.org/abs/math/0507536 (Chen's theorems as quoted there; section 3 for a continuous direction).
- T. Lyons and W. Xu, "Hyperbolic development and inversion of signature" (2015). https://arxiv.org/abs/1507.00286
- T. Lyons and W. Xu, "Inverting the signature of a path" (2014). https://arxiv.org/abs/1406.7833
- "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem" (2026). https://arxiv.org/abs/2609.12283 (by contradiction, through winding numbers).
- "Thin homotopy and the signature of piecewise linear surfaces" (2025). https://arxiv.org/abs/2506.16657 (section 2 for paths).
- K.-T. Chen, "Integration of paths: a faithful representation of paths by noncommutative formal power series", *Transactions of
  the American Mathematical Society* 89 (1958) (from memory).
