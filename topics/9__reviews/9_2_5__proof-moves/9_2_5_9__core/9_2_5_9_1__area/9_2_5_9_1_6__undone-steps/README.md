# What layer aggregates forget when steps can be undone

**Tree [9.2.5.9.1.6-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_6__UndoneSteps.lean`

> **Names:** some words on this page (aggregate, layer, trade, height, floor, edge, reading) also mean something else in standard
> math, physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

A chain of steps leaves its layer aggregates (page [9.2.5.9.1](../README.md)), and page
[9.2.5.9.1.4](../9_2_5_9_1_4__signature/README.md) showed what the layer aggregates forget: steps of nothing, and the order of neighbours
along one line through the start. This page lets a chain hold undone steps too, and answers the question left open there: is the
*trade* below everything more that is forgotten? **Yes.** Status: working; the main statement is proved in Lean, with no `sorry`,
no axiom of choice and no real numbers. The names are provisional and nothing here is in the move register. Parent:
[9.2.5.9.1 Area and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_6__UndoneSteps.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_6__UndoneSteps.lean).

## 1. The trade

![Left, three steps from one point whose tips lie on one line. Right, two walks: a, undo b, c and c, undo b, a, which leave the same layer aggregates](figures/the-trade.png)

**If the tips of a, b and c lie on one straight line, then a, undo b, c leaves the same layer aggregates as c, undo b, a.**

| Equation | Shape |
|---|---|
| X = Y + s·d, Z = Y + t·d | seen from the tip of b, the tips of a and c lie along one direction d |
| X·Y⁻¹·Z = Y + (s + t)·d + s·t·d·Y⁻¹·d | nothing on the right tells s from t, so the outer two can change places |

X, Y and Z are the slopes 1 + k·a, 1 + k·b and 1 + k·c, multiplied with their directions kept apart. With b the step of nothing
the line runs through the start, and the trade is the old rule: neighbours along one line change places. In Lean:
`take_undo_take_comm` and `undo_take_undo_comm`.

## 2. The answer

**Three things change no layer aggregate: a step of nothing, a step next to its own undo, and a trade. Nothing else is
forgotten.** On a dial that can be divided by, two chains leave the same layer aggregates exactly when one chain folds down to both by these
three (`yield_equal_layer_aggregates_with_undos_iff_common_unwinding`).

The picture is clearest for a chain whose layer aggregates are those of standing still. It comes undone:

![Ten steps, taken and undone, row by row: two trades carry one undone step to the front, where it meets its own step, and then everything cancels in pairs](figures/coming-undone.png)

**The chain never gets longer on the way, and no new step is ever brought in** (`UnwindsTo.no_new_step`; each rule keeps the number
of steps that go somewhere, or lowers it). So a chain of whole-number steps passes only through chains of whole-number steps.

**The layer aggregates see only which tips share a line.** The rules speak of three tips, or two tips and the start, on one line, and of
nothing else: no lengths, no angles. Two sets of steps with the same lines through them forget the same things. If no line holds three
of the points (the start counted as one), then nothing is forgotten but a step next to its own undo, and the steps generate a free
group. This follows from the main statement by hand.

## 3. Why: one height at a time

Walk a chain from its last step to its first. Each stop is a *point*: the layer aggregates of the steps so far, with its leading 1. Call a
point new when it is not a combination of the points before it. There are finitely many new points, and the last of them gives every point
a **height**: how much of the last new point it holds. Points of height 0 are the **floor**.

![Left, the heights of the stops in the ten-step chain: undo w leaves the floor, two edges run off it, take w comes back. Right, the tips of the steps: each pair lies on a line through w](figures/heights-and-lines.png)

The points form a space that is closed under taking the first letter off a word. Taking a letter off multiplies the height by one fixed
step, −w. That one fact gives the rule for every edge of the walk. If an edge takes a and undoes b, from height f to height h, then

  **h·(b − w) = f·(a − w)**

| Edge | What the rule says | Shape |
|---|---|---|
| floor to floor | nothing | stays as it is |
| leaves the floor (f = 0) | b = w | it undoes w |
| comes back (h = 0) | a = w | it takes w |
| off the floor all along | b − w = (f/h)·(a − w) | a, b and w lie on one line, and the heights say how far along |

So "undo w" is on hand from the moment the walk leaves the floor. At every edge off the floor it stands next to "take a" and "undo b", on
one line with them, and a trade carries it past. When the walk comes back it meets "take w", and the two cancel. **Now every point is on
the floor**, which is a smaller space of the same kind. Do it again, until the only point left is the start.

The table is one rule read at its zeros, not four proofs: the only split is whether the walk is on the floor or off it. In Lean the rule is
`Edge.height_rule`, one height is `down_to_floor`, and the whole descent is `closed_walk_unwinds`.

This is the wall of page [9.2.5.9.1.4](../9_2_5_9_1_4__signature/README.md) again. There a reading was chosen to give the first step
slope 0. Here each height comes with its own w, the step whose slope is 0 there.

**What Lean needed beyond the picture.** "New or not" has to be decided, not assumed, since the proof uses no axiom of choice. It is a finite
set of linear conditions, settled by elimination (`solvable_or_not`). A new point is added only when it reads differently from
everything below, so different coordinates always mean different layer aggregates (`add_height`).

## How it was found

1. **Looking for a break first.** Small number systems have the most coincidences, so every short chain was tried on the whole numbers mod 2, 3, 5
   and 7. Mod 2 no line holds three points, so if the answer is yes every chain has to be pinned down, up to cancelling. It was, up
   to six steps.
2. **A triangle of lines looked like a way out.** Three edges can run round a triangle whose sides are different lines, with no trade to hand.
   But at each corner the two labels turn out to agree, so such a walk cancels outright.
3. **That agreement was the proof.** Asking why the labels at a corner agree, with a whole space in place of a triangle, gave the height
   rule.
4. **The first version took a detour.** It put a new step w and its undo into the chain at every edge off the floor, so chains got longer
   before they got shorter, and w need not have been one of the chain's own steps. Written out letter by letter, each detour was a trade
   with an undone w that was already there.

## What is checked

[`checks.py`](checks.py), saved output beside it:

- [`unwind.py`](unwind.py) runs the proof as a program on closed chains of up to 36 steps, over fractions and mod 3, 5 and 101, in two and three
  directions. It tests the height rule at every edge and every trade, and that no chain gets longer or gains a step.
- Every chain up to a set length is grouped by its layer aggregates, and trades and cancellations that never lengthen explain every group: mod 2 up to six
  steps, mod 3 up to four, mod 5 up to three, mod 7 up to two, in the plane; and mod 2 and 3 with three directions.

The second check says a little more than the theorem: two chains with the same layer aggregates are joined with no longer chain in between. Proved is that a
chain with the layer aggregates of standing still never has to get longer.

## Assumptions

- A field where equality can be decided (the fractions, or whole numbers mod a prime), a dial k with an inverse, and finitely many
  directions.
- Whole-number steps are covered by reading them as fractions, since no new step is brought in (by hand).
- Constructive reals are not covered: whether a point is new can't always be decided there.
- By hand only: the free group and "only which tips share a line" in section 2.

## Known vs new

| Here | Status |
|---|---|
| the layer aggregates of a chain with undone steps are a product of elements 1 + k·v and their inverses, where letters don't commute | **known** (Magnus; Fliess and Schützenberger for the series) |
| finite spaces closed under taking a letter off, and heights in them | **known** as state spaces of rational series and minimal realisations |
| equality of two such products can be decided | **known** for all rational expressions in letters that don't commute (Cohn and Reutenauer) |
| a relation of the same form, a·b⁻¹·c = c·b⁻¹·a, for sides of triangles | **known** in another setting: the triangle relations of Berenstein and Retakh, where the letters are free and no line is involved |
| the trade for tips on one line, and that it is everything | **not found stated in print.** The papers near it that were checked don't state it (listed below). The proof is short once the space is in view, so it may be known to people who work with free fields, in other words. Treat it as possibly new, not as new |
| the Lean proof, without choice or real numbers | **ours**; no other formal proof was found |

**Is there a lead?** Yes. The layer aggregates turn out to be a test for "which tips share a line" and nothing more, which ties it to the geometry of
points and lines instead of to lengths.

## Next steps

- **Two chains, no longer one in between.** The checks say it holds; the proof covers a chain against standing still. A picture that may do it: the
  trades tile a surface with six-sided tiles, a, undo b, c, undo a, b, undo c, and two different lines share at most one point, so
  neighbouring tiles share at most one edge.
- **Lines alone.** State and prove in Lean that two sets of steps with the same lines through them have the same chains with equal layer aggregates.
- **Curves** (taken up on page [9.2.5.9.1.7](../9_2_5_9_1_7__steady-curves/README.md)). A straight piece of a curve acts as e^v and not as 1 + v, so
  finitely many heights are not enough there. Once steps are taken in two strides, the layer aggregates can tell which of the two
  swapped steps came first, and turning straight back takes the
  place of w.
- **"Visibly different" points**, so that constructive reals are covered.

## Sources

Consulted online in December 2026 for the points named here, through summaries, not read in full.

- K. Schrempf, "A factorization theory for some free fields" (2017). https://arxiv.org/abs/1712.09102 (leaves unique factorisation in a
  free field open; no generators and relations).
- K. Schrempf, "Linearizing the word problem in (some) free fields" (2017). https://arxiv.org/abs/1701.03378 (seen as a search result).
- A. Berenstein and V. Retakh, "Noncommutative marked surfaces" (2015). https://arxiv.org/abs/1510.02628 (triangle relations).
- "Non-commutative factorizations and finite-dimensional representations of free algebras" (2024). https://arxiv.org/abs/2403.17813
  (polynomials: factors unique up to order and similarity).
- I. Klep and J. Volčič, "Commutators in free skew fields" (2026). https://arxiv.org/abs/2611.13357 (which elements are products of
  commutators; no generators and relations).
- "Discrete signature varieties" (2023). https://arxiv.org/abs/2303.13377 (chains of steps taken only).
- C. Toth, P. Bonnier and H. Oberhauser, "Seq2Tens" (2020). https://arxiv.org/abs/2006.07027 (Lemma B.8; steps taken only).
- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Tropical time series, iterated-sums signatures and quasisymmetric functions" (2020).
  https://arxiv.org/abs/2009.08443 (steps taken only).
- P. M. Cohn, *Free Rings and Their Relations*; P. M. Cohn and C. Reutenauer, on the word problem in free fields; J. Berstel and C. Reutenauer,
  *Rational Series and Their Languages* (from memory).
