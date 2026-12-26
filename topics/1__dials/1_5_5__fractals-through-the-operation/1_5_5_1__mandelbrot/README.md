# The Mandelbrot set through the operation: two dials per step (Nov 30, 2026)

**Tree [1.5.5.1-O](../../../../docs/TREE.md)** · open · 1 Dials › 1.5 Size r, zoom and fractal dials › 1.5.5 Fractals through the operation · round 2 of [1.5.5](../README.md) · also at 1.6 (chaos) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

The goal, set after round 1: widen the operation's scope so that it explains Mandelbrot. Round 1 (Step 5 of
[1.5.5](../README.md#step-5-escape-time-fractals-mandelbrot)) found that the operation's
straight-line maps can't build the set, and that "compose with yourself, then shift, starting at the wall" does. This
round makes that a proper move of the operation and asks how much of the set it then explains, and where it stops.

## Result first

**The operation explains the Mandelbrot set once a step may use two dials: self-compose at dial k, then shift at dial k′.**
In the chart u = (1 + k′s)(1 + k·x) that step is exactly u ↦ u² + c, with

> **c = (k − k′) · s · (1 + k′s).**

With one dial for both moves (k′ = k), c = 0 for every shift and there is no fractal. So the fractal is made by the
*difference* of two dials. Read through the operation, the set's parts become:

- **the wall is the critical point**, and the orbit that starts there decides everything;
- **a bulb's centre** is a shift where the wall's orbit comes back to the wall after p steps (1, 1, 3, 6, 15, 27 centres
  for p = 1 to 6);
- **a bulb** is where the composed slope around the cycle, a product of 2·lift, is under 1;
- **escape** is the orbit reaching the wall of plain addition (k = 0, at infinity), and once |lift| passes 2 it always
  does.

What stays outside: the fine structure of the boundary (dimension 2, Shishikura; whether it is locally connected is
the open MLC conjecture). The operation reads the boundary but makes it no simpler. Every fact about the set here is known
mathematics (Douady and Hubbard); what is ours is the two-dial step, the formula for c, and the readings.

![The Mandelbrot set with its bulbs and centres read through the operation](figures/1-bulbs-and-centres.png)

*Figure 1. The set in the c-plane. Blue: the main cardioid, where |2·lift| = 1 at the fixed point. Orange: the
period-2 disk, where the composed slope 4(c + 1) has size 1. Dots: shifts where the wall comes back to itself after
p = 1 to 6 steps.*

## How we got here

1. Round 1's step "then shift" was a shift by plain addition. Plain addition is the operation at dial 0, so round 1 already
   used two dials (k and 0) without saying so.
2. So we let the shift have its own dial k′ and worked the step out symbolically (M1).
3. One dial for both moves gives nothing (M2), plain addition gives round 1 back (M3).
4. We checked that the set of shifts really is the Mandelbrot set pulled back through c(s) (M6).
5. Then we went part by part: centres (M7, M8), bulbs (M9 to M11), escape (M12).
6. The boundary we left alone, and say why below.

## Step 1. The two-dial step

Write the step as x ↦ (x ∘ₖ x) ∘_{k′} s: compose x with itself at dial k, then compose with the shift s at dial k′.
Self-composition is squaring in lift units (1 + k·(x ∘ₖ x) = (1 + k·x)²). The shift at dial k′ multiplies by
1 + k′s and adds s. Folding the factor 1 + k′s into the chart, u = (1 + k′s)(1 + k·x), turns the whole step into

  u ↦ u² + c,  c = (k − k′) s (1 + k′s).

Check M1 does the algebra in sympy for symbolic k, k′, s, x. Three special cases follow (M2 to M4):

| second dial | c | what happens |
|---|---|---|
| k′ = k (one dial) | 0 | u ↦ u²: no fractal, round 1's bound again |
| k′ = 0 (plain addition) | k·s | round 1's Mandelbrot, with the dial as a zoom |
| shift s = −1/k′ (the k′-wall) | 0 | the wall absorbs: every x lands on −1/k′ and stays |

The step's critical points (M5) are the k-wall, x = −1/k, and, for every x, the shift s = −1/k′. Starting the orbit at
the k-wall is starting it at u = 0, which is exactly the standard Mandelbrot orbit.

## Step 2. The second dial makes the set

![The set of shifts for two dials and for one dial](figures/2-the-second-dial.png)

*Figure 2. Left: k = 1, k′ = ½. The shifts whose orbit from the wall stays bounded. c(s) is two-to-one, folded at
s = −1/(2k′) (white ×), so the picture is two copies of the Mandelbrot set joined there; s = 0 and the k′-wall s = −1/k′
(stars) both land on the main cardioid's centre. Right: k′ = k. Every shift stays bounded and nothing is drawn.*

Check M6 runs the operation's own step and the standard u² + c side by side on 3,000 random shifts; in the saved run they agree on
every one (the check allows 0.2% disagreement, for shifts so near the boundary that 60 steps can't decide).

## Step 3. Centres: the wall comes back to the wall

A bulb of the set has a centre where the critical orbit is periodic: in law terms, where the orbit from the wall
returns to the wall after exactly p steps. Check M7 finds those shifts as roots of f_c^p(0) = 0 (60-digit roots) and
counts the ones of exact period p: **1, 1, 3, 6, 15, 27** for p = 1 to 6. These are the known counts (OEIS A000740).
Check M8 finds the one real period-3 centre at c = −1.7549, the "airplane".

## Step 4. Bulbs: composed slope under 1

Around a cycle the composed slope is the product of the step's slopes, 2u at each point, i.e. 2·lift. A bulb is where
that product is under 1 in size:

- **main cardioid** (M9): on its edge, |2·lift| = 1 at the fixed point;
- **period-2 disk** (M10): the composed slope 2u₁·2u₂ equals 4(c + 1), so the disk is |c + 1| < ¼;
- (M11) inside that disk the wall's orbit settles on the 2-cycle; outside it doesn't.

This is round 1's rule for straight-line fractals (contraction means slope under 1) carried over to the curved step:
the slope now changes along the orbit, so it's the product around the cycle that has to be small.

## Step 5. Escape: reaching the wall at infinity

Each dial's wall is −1/k, so plain addition (k = 0) has its wall at infinity. An orbit "escapes" when it reaches that
wall. Check M12 confirms the known escape radius on 2,000 shifts: once |u| passes 2 the orbit always runs off. So the
Mandelbrot set reads as **the shifts for which the orbit from the k-wall never reaches the k = 0 wall.**

## Step 6. Where it stops: the boundary

The boundary has Hausdorff dimension 2 (Shishikura 1998), and whether it is locally connected (MLC) is open. The
two-dial reading turns every question about the set into the same question about u² + c, so it gives no new grip on
the boundary. We kept this as a bound: the operation explains the set's skeleton (centres, bulbs, escape), not its edge.

## Sharpening the operation (proposed)

Round 1 said the operation's moves are compositions at one dial. This round says: **let each move in a step carry its own
dial.** That is enough for the Mandelbrot set, and one dial per step is provably not (M2). The parameter that makes the
fractal is the dial difference k − k′. It is a small widening (the operation itself is unchanged; only a step may mix dials),
and it matches round 1's other finding that a different dial per map gives the straight-line fractals.

## Open

- Higher self-compositions (x ∘ₖ x ∘ₖ x is the cube in lift units) should give the degree-n "multibrot" sets the same
  way; not checked.
- Matrix dials (2×2, round 1's fern level): does a two-dial step give a known matrix family? Not tried.
- The fold point s = −1/(2k′): is there a law meaning for it beyond "where c(s) turns"? Not found.

## Assumptions

- Dials k, k′ nonzero where a wall −1/k or −1/k′ is used; shifts and values complex.
- M1 to M5 are exact (sympy). M7 and M8 use 60-digit polynomial roots. M6, M9 to M12 are numerical checks on samples
  or grids: M6 on 3,000 random shifts, 60 steps; M11 on 500 values near the period-2 disk, 3,000 steps, with values
  within 0.02 of its edge not judged; M12 on 2,000 values, 200 steps.
- The escape radius, bulb shapes and centre counts are known theorems; the checks only confirm them on samples.

## Known vs new

| claim | status |
|---|---|
| Mandelbrot set, critical orbit, bulbs from multipliers, escape radius 2 | known (Douady and Hubbard 1982, 1984–85; Milnor 2006) |
| period-p centre counts 1, 1, 3, 6, 15, 27 | known (OEIS A000740) |
| boundary dimension 2; MLC open | known (Shishikura 1998) |
| (x ∘ₖ x) ∘_{k′} s is u² + c with c = (k − k′)s(1 + k′s) | new here (a short computation; the reading is ours) |
| one dial per step gives c = 0 (no Mandelbrot set) | new here (bound) |
| wall = critical point, centre = wall returns to wall, escape = reaching the k = 0 wall | new readings of known facts |
| "a step may mix dials" as the sharpening | new proposal |

## Sources

- A. Douady and J. H. Hubbard, "Itération des polynômes quadratiques complexes", C. R. Acad. Sci. Paris 294 (1982),
  123–126; and *Étude dynamique des polynômes complexes*, Publ. Math. Orsay (1984–85).
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Princeton (2006).
- M. Shishikura, "The Hausdorff dimension of the boundary of the Mandelbrot set and Julia sets", Ann. of Math. 147
  (1998), 225–267.
- OEIS A000740.

## Files

- `checks.py`: checks M1 to M12 (a few seconds); saved run in `checks_output.txt`.
- `figures.py`: writes `figures/1-bulbs-and-centres.png` and `figures/2-the-second-dial.png`.
