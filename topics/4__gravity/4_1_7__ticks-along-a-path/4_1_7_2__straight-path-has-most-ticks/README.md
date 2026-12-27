# The straight path has the most ticks

**Tree [4.1.7.2-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.3

![Left: a straight path of ten ticks and a bent one of eight, between the same two points. Right: the same two drawn by their light readings. Two small rectangles, each four by four in area, stand corner to corner in a big one of ten by ten](figures/sp1_rectangles.png)

*Picture:* two ways from one point to another. On the right they are drawn again, by time and place added against time less place. Each leg is now the diagonal of a rectangle, and **the rectangle's area is the leg's ticks, squared**. The bent path's rectangles stand corner to corner inside the straight one's. What they leave uncovered is why the bent path has fewer ticks.

**What this is.** Step three of [the ticks along a path](../README.md). Between any two points that a clock can travel, no path has more ticks than the straight one, and any bend loses some. It is shown by one exact line, for any number of legs: the square of the straight path is the square of the bent path's ticks, and on top of it a loss for each two legs. The loss goes by the square of the bend, so a small bend loses very little. That is what lets quantum theory's arrows nearly agree near the straight path, when one tick turns an arrow only a little. The physics is known. No assumption is added to [step two](../4_1_7_1__bent-paths/README.md). The main file is [`Lean_4_1_7_2__StraightPathHasMostTicks.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_2__StraightPathHasMostTicks.lean).

> **Names:** *path*, *tick* and *leg* are as on [4.1.7](../README.md) and [4.1.7.1](../4_1_7_1__bent-paths/README.md). The two *light readings* of a step are x + y/c and x − y/c, for a time x and a place y. A *loss* is counted in ticks squared.

## 1. One exact line

Write u and v for the two light readings of a leg. For n ticks they multiply to n·n. Along a path the readings add, so the sides of the rectangles add too.

> **The straight path's square is the ticks' square, and for each two legs a loss.**
> (Σuᵢ)·(Σvᵢ) = (Σnᵢ)² + Σ over each two legs of (uᵢvⱼ + uⱼvᵢ − 2nᵢnⱼ)
> (`square_of_straight_path_is_square_of_ticks_and_loss_of_each_two_legs`)

*Why.* Multiply out. The products of a leg with itself are its own square. The products of two legs are the two corners between them. (Σnᵢ)² has twice nᵢnⱼ there instead, and the difference is the loss.

In the picture: 100 = 64 + 36.

## 2. A loss goes by the square of the bend

Let S be the area that two legs span as steps in time and place: nought when they go the same way.

> **The loss, times the loss and 4nᵢnⱼ, is four times the square of S/c.**
> (`loss_of_two_legs_goes_by_square_of_area`)

So the loss is never negative, and it is nought only when the two legs go the same way. Add up over each two legs:

> **No path has more ticks than the straight one** (`no_path_has_more_ticks_than_the_straight_one`), **and a path has as many only if it is straight** (`path_has_the_ticks_of_the_straight_one_only_if_it_is_straight`).

Both are said of squares. So the straight path needn't take a whole number of ticks.

*Shape:* the little squares stay inside the big rectangle, and fill it only when they line up along its diagonal.

**Half the bend loses a quarter,** more and more nearly as the bend gets small ([check S3](checks_output.txt)). In Lean: the loss is at most (S/c)²/(nᵢnⱼ) (`ticks_multiply_loss_at_most_square_of_area`).

## 3. What it does for each side

**For relativity: the clock that goes straight counts the most.** Take two events, and a straight path between them of a whole number of ticks. Every other path counts fewer if it bends at all (`clock_on_straight_path_counts_the_most`). [Step two](../4_1_7_1__bent-paths/README.md) had the case where the straight path is a clock that stays at home. Now it may move. So "a clock left alone goes straight" and "a clock left alone goes where its ticks are most" come to the same. Why it should do either isn't shown.

**For quantum theory: near the straight path, arrows nearly agree, if one tick turns them little.** Let one tick move an arrow by at most s. Then the arrows of the straight path and of a bent one to the same end are apart by at most the bent path's loss, times s, over twice its ticks (`arrow_of_path_near_the_straight_one_is_near`). The loss goes by the square of the bend. But both paths are whole ticks long here, so a bent one is always at least one tick short. Its arrow hardly differs when one tick turns an arrow a little, and it is few ticks short. Arrows that nearly agree add up. That turns are as near as the marks between them is taken from [3.3.3.4.33](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_33__paths-follow-clocks/README.md) (`Marks.squaredNorm_turn_sub_turn_le`) and not proved again. That page follows a crowd of contributions beside a clock, and this one compares two roads.

![A curve of ticks against how far a path bends to the side, flat at the top where the path is straight. Under it an arrow for each path: near the middle they point nearly the same way, further out they turn faster and faster](figures/sp2_flat_at_the_top.png)

*Picture:* paths out and back, with the turn at different distances to the side. The picture uses fractions of a tick, to show the shape. The theorem is about whole ticks. The count is flat at its highest point. There the arrows nearly agree. Further out the count falls faster, and the arrows point every which way. That those cancel is known, and not shown here.

**What isn't shown here:** that the arrows further out cancel, so that only the paths near the straight one are left. That is the known reason why big things go straight. It needs a sum over many paths, and here two are compared at a time. It also needs many more ticks than it takes to turn an arrow once round: in whole ticks a bent path is at least one tick short, so with few ticks near and far can't be told apart.

Both results rest on the one line, and the build checks that they do ([both sides](../../../../docs/BOTH-SIDES.md)).

## 4. Next steps

- **Step four, what ticks?** The open question of [the road](../README.md#5-next-steps). All three steps hold for any process whose count no observer disputes. None of them names one.
- **The sum over many paths.** Done for paths with one turn on [4.1.7.3](../4_1_7_3__outer-arrows-cancel/README.md): the arrows further out cancel. With any number of turns, each path counted once, they don't.
- **More directions of space.** The exact line is the same, and any two legs lie in one plane, so by hand it holds there too. It is checked on random paths ([check S5](checks_output.txt)) and not in Lean.

## Assumptions

- Those of [4.1.7.1](../4_1_7_1__bent-paths/README.md#assumptions). Section 1 and section 2 use only one of them, that legs are whole ticks long. Section 3 uses the rest.
- In section 3 the straight path is a whole number of ticks long too. For the arrow, it goes only by the clock's count, so there is no field.
- One line of space, flat, with one speed of light.
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| The straight path has the most proper time; the reversed triangle inequality | Known (Minkowski 1908; textbook) |
| Paths near the one of most or least action have arrows that agree | Known (Dirac 1933, Feynman 1948) |
| The exact line with a loss for each two legs | Known algebra: the square of a sum, written with light readings. The picture of rectangles corner to corner wasn't searched for in print |
| Both, for paths of whole ticks, in Lean without real numbers or choice, on squares and with no square root | Ours, and short |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): five checks in exact fractions, about a second. They test the statements on samples. The proofs are in Lean, except for S5.
- [`figures.py`](figures.py) → [`figures/`](figures/): sp1 and sp2.
- Worked values of the definitions: [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_2__StraightPathHasMostTicks.lean).
