# How to teach the operation: a note for teachers (very rough DRAFT)

> **DRAFT, Dec 1, 2026.** A first answer to the question "how would you teach this?", left as a rough draft on
> purpose. It has not been tried with a class. The worked examples it leans on are on
> [7.2.9](../topics/7__pure-math/7_2_9__jet-solver/), and several spots below are marked **open**: that is where the
> idea is still fuzzy. Where a standard method already exists, this note points to it instead of retelling it.

## The one idea

Two steps done one after the other make one step, and the operation is the rule for how their sizes combine:

    a ∘ₖ b = a + b + k·ab

Everything else is that sentence seen from different sides. The note's job is to get a student to see it, not to
memorise it.

## An order of ideas (about four lessons)

1. **Two machines y = mx + b.** Students know lines. Feed the output of one line into another: the slopes multiply
   and the intercepts get mixed. Now pick the special lines whose slope is tied to their intercept, m = 1 + k·b. Do
   one, then the other, and the result is again such a line, with intercept a + b + k·ab. That is the operation.
   Picture: [y-mx-b.svg](y-mx-b.svg) (two lines composed in both orders). Fuller account: [0.7](../topics/0__trunk/0_7__slope-intercept/).

2. **The dial k.** Turn it and the operation changes character. At k = 0 it is plain adding. With numbers as percentages
   and k = 1/100 it is compounding: 10% growth then 20% growth is 10 ∘ 20 = 30 + 2 = 32%, not 30%. The extra 2 is
   the growth on the growth. This is the hook most students will already half-know from interest rates.

3. **The corner.** Draw a square of side 1 + k·a by 1 + k·b. Its area is 1 + k(a + b) + k²ab: the two strips are
   the "a + b" and the small corner is the k·ab. Picture:
   [figure 2 of 7.2.9](../topics/7__pure-math/7_2_9__jet-solver/figures/2-product-rule-corner-is-the-law.png). The same
   square is the product rule of calculus, Δ(fg) = fΔg + gΔf + ΔfΔg, and the corner is the only thing that vanishes
   when the step shrinks. So calculus is the operation with the corner thrown away, and finite differences keep it.

4. **The way back, and the wall.** Undoing a step of size a means a step of size −a/(1 + k·a). In percentages: after
   losing 20% you need +25% to get back, not +20%. And losing 100% can't be undone at all: that is the wall,
   a = −1/k. Students find this one vivid, and it is the same wall that makes a numerical solver blow up
   ([figure 5 of 7.2.9](../topics/7__pure-math/7_2_9__jet-solver/figures/5-heat-stability-is-the-wall.png)).

5. **Solving equations by stepping.** A growth law y′ = λy, stepped k at a time, multiplies by 1 + kλ each step:
   compound interest again. Shrink k and you get e^(λt). Step too boldly and you cross the wall. The jet solver on
   7.2.9 does exponential growth, the oscillator, heat and waves with this one move; a class can run
   [`jets.py`](../topics/7__pure-math/7_2_9__jet-solver/jets.py) in plain Python.

## Beside the standard curriculum

Alternative approaches to the standard curriculum are to be expected. Several published ones already
exist, and this note should sit beside them, not claim to be the first:

- **Limits first** (the standard route, e.g. Stewart's *Calculus*): the derivative is a limit, finite steps come late
  as Euler's method.
- **Infinitesimals:** Keisler, *Elementary Calculus: An Infinitesimal Approach* (1976), on Robinson's nonstandard
  analysis; and Thompson, *Calculus Made Easy* (1910), which works with "little bits" informally.
- **Nilpotent infinitesimals:** Bell, *A Primer of Infinitesimal Analysis* (1998), with ε² = 0. That is this note's
  jet at k = 0.
- **Finite differences first:** Graham, Knuth and Patashnik, *Concrete Mathematics* (1994), ch. 2, a discrete calculus
  with falling powers. That is this note's jet at k > 0.
- **Several views of each idea:** Hughes-Hallett and others, *Calculus* (Harvard Calculus Consortium, 1994), the
  "rule of four" (graphs, numbers, formulas, words).
- **Steps and pictures in differential equations:** Blanchard, Devaney and Hall, *Differential Equations*, which teaches
  slope fields and Euler's method alongside formulas.

What this note adds is only a thread through them: the dial k slides one course between the finite-difference view
(k > 0) and the infinitesimal view (k = 0), with compounding and the corner as the picture throughout. As a map onto
the usual courses: lines and composition (algebra), percent and compounding (precalculus), the corner and the
product rule (first-year calculus), stepping and stability (differential equations).

**Open:** whether this is best as one extra unit inside the standard course or as a full alternative path. Not decided.

**Either way, it needs side-by-sides.** Whichever path, the one-idea approach has to be shown next to
many of the textbook's own worked examples, the textbook's method in one column and the operation's in the other. A few
exist on [7.2.9](../topics/7__pure-math/7_2_9__jet-solver/README.md):

| Textbook example | Textbook method | With the operation | Where |
|---|---|---|---|
| Cone tank filling (Stewart §3.9) | related rates: differentiate V(h), solve for dh/dt | write h′ = F(h), one solve | Step 12 |
| y′ = y² | separation of variables | one solve, same series | Step 7 |
| y″ + y = 0 | characteristic equation | each rate steps by its lift 1 + kλ | Step 6 |
| Gaussian integral | square it, switch to polar | same switch; the operation doesn't make it, the person does | Step 11 |
| Plucked string | d'Alembert's formula | one cell per step is exact | Step 13 |

**Now done for a first run: [7.2.10](../topics/7__pure-math/7_2_10__textbook-side-by-side/).** 39 of Stewart's
worked examples, in the book's order from limits to series, each worked both ways, with a check on every answer. The operation
helps on 15, does the same work on 14 and doesn't help on 10. Where it helps it mostly gives a reason (11 of the 15:
the corner behind the product rule, lines composing behind the chain rule, the telescope behind the fundamental
theorem, Euler's method as the operation itself); only 4 are shortcuts (two 0/0 limits in one jet pass, an exact Riemann
sum, the logistic as a line in 1/P). It doesn't help with existence (MVT, convergence), limits at infinity or finding
antiderivatives; there the jet can only check an answer. A few rows, as a taste:

| Stewart | Textbook method | With the operation | Verdict |
|---|---|---|---|
| §2.7 f′ from the definition | expand, cancel h, let h → 0 | the step-k quotient is exactly 2a − 8 + k; drop the corner k | helps (reason) |
| §3.4 chain rule | memorise f′(g(x))g′(x) | tangent lines y = mx + b compose, slopes multiply | helps (reason) |
| §4.4 (tan x − x)/x³ | L'Hôpital three times | one jet pass: 1/3 | helps (routine) |
| §3.9 sliding ladder | implicit differentiation in t | x = 6 + ε, y = 8 + sε: the same arithmetic | same |
| §7.4 partial fractions | split and integrate | can't find it; checks it in one pass | doesn't help |

The page also maps each row to the published alternative that already treats it the operation's way (Thompson's corner,
Keisler's infinitesimals, Bell's ε² = 0, automatic differentiation, *Concrete Mathematics*' falling powers).
**Open:** more chapters (polar, partial derivatives, multiple integrals) and a second textbook.

## When students ask "which method do I use?"

Point them to the standard methods rather than a new list. The short map, with sources, is the "See this, do this"
table on [7.2.9](../topics/7__pure-math/7_2_9__jet-solver/README.md#see-this-do-this-a-map-to-the-standard-methods):
characteristic equations, separation of variables, characteristics for transport, the wave/heat/Laplace
classification of second-order PDEs, Risch's algorithm for whether an integral has a closed form, and Lie's symmetry
method for choosing coordinates. The operation sits underneath them as the stepping rule; it does not replace them.

## Open spots (where the idea is still fuzzy)

- **Open:** a worked-example side by side now exists ([7.2.10](../topics/7__pure-math/7_2_10__textbook-side-by-side/)), but no
  exercises yet, and nothing has been tried with students.
- **Open:** how to get from "a number" to "a jet" (a number that keeps its rates) without losing a class. The
  samples picture (a jet is a few samples k apart) may be the way in; untested.
- **Open:** the contest tricks (substitutions, splits, the Gaussian's polar move) are not folded into the axioms; the
  honest message is that the operation makes the routine part uniform and leaves the creative part creative.
- **Open:** whether the dial k should be taught as a step size, an interest rate or a curvature first. All three are
  true; the order is a teaching choice not yet made.

## Known vs new

All of the mathematics here is known: the circle operation of ring theory (Perlis 1942, Jacobson 1945), compound
interest, finite differences (Boole 1860), Euler's method and its stability region (Dahlquist 1963). What is ours is
only the order of presentation: teaching lines, compounding, the corner, the way back and stepping as one idea.
