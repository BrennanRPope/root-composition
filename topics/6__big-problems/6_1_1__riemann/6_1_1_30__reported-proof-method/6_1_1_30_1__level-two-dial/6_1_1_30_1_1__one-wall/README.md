# One wall forces the operation, with no order-free assumption

**Tree [6.1.1.30.1.1-S](../../../../../../docs/TREE.md)** · solid · 6 Big open problems › 6.1 Riemann hypothesis

**Dec 2, 2026.** The level-2 sketch (6.1.1.30.1) proved that straight-line elements force a + b + k·ab, but it assumed
order doesn't matter. Order does matter in the theory, and the work is not limited to order-free systems, so it went into
the core results as a result about the order-free slice (C88). This page proves a version that drops the order-free
assumption.

Checks: `checks.py` → `checks_output.txt`, **10 of 10 pass** (5 math, 5 polish). Lean:
`lean/Lean_6_1_1_30_1_1__OneWall.lean`, 4 theorems, core Lean 4, no `sorry`, standard axioms only. Figures:
`figures.py`.

## The answer

**Proved, and it needs less than expected: no order-free assumption and no polynomial.** Over any numbers you can
divide (a field), let each element a act as the line y = m(a)·x + a. Ask only three things:

1. **Chaining two elements gives another element's line.** a's line after x's line is the line of the element whose
   intercept is m(a)·x + a.
2. **0 does nothing:** its line is y = x.
3. **At most one wall:** at most one element has slope 0.

Then the slope is 1 + k·a, so the rule is a + b + k·ab (`one_wall_forces_slope`), and order-freeness comes out as a
consequence instead of going in (`one_wall_commutes`). No wall at all gives k = 0, plain addition.

In the core results since Dec 2, 2026, kept beside C88, as the reason the one-number slice is
order-free. That slice is a nice, known slice, not the whole theory. It matters because quantum
mechanics rests on order mattering: measuring position then momentum is not the same as the reverse, so the theory
has to carry that in its ordered compositions.

So on this route the operation is forced by chaining and one wall, and both conditions are needed (figure 2). Order
still matters in the theory: once elements need more than one number, as when two dials mix or values are matrices,
order matters (figure 3). The theorem says where the order-free slice comes from; it narrows nothing.

## The journey

### Step 1. The plan was polynomials

The first plan, offered in the chat, was to ask that the slope be a polynomial and count degrees: chaining gives
m(m(a)·x + a) = m(a)·m(x), the left side has degree d² in a and the right side d, so d ≤ 1. That works for plain
numbers, but it needs polynomial algebra, which core Lean doesn't have.

### Step 2. A shorter route: each tilted line pins a point

Every line with slope u ≠ 1 crosses y = x at exactly one point, c = a/(1 − u), and leaves it where it is. Put that
point into the chaining rule: m(c) = u·m(c), so (1 − u)·m(c) = 0, and since u ≠ 1, m(c) = 0. **The point a tilted line
pins always has slope 0: it is a wall** (`fixed_point_is_wall`; G2). With only one wall allowed, every tilted line pins
the same point c, and solving a = c·(1 − u) gives u = 1 − a/c, which is 1 + k·a with k = −1/c. A line with slope 1 and
a ≠ 0 would slide the wall to c + a, a second wall, so that can't happen either.

![Lines y = (1 + a)x + a for several a, all crossing the dotted diagonal at (−1, −1), with the flat orange line y = −1 through it](figures/fig1-pinned-point.png)

*Figure 1. Every tilted line pins one point, where it crosses y = x (dotted). Chaining forces slope 0 there, so it is a
wall (orange, the element with slope 0); with one wall, every line pins the same point, −1/k.*

This is the picture C05 already had (every element keeps −1/k fixed), read the other way round: there it was a
property of the operation, here it is what forces the operation.

### Step 3. Neither condition can go

- **Drop "one wall".** Slope 1 at 0 and 0 everywhere else is closed under chaining, but every nonzero element sends
  everything to one point (G3; proved in Lean as `many_walls_counterexample`).
- **Drop division.** On the whole numbers, slope (−1)^a is closed and has no wall at all, yet it isn't the operation
  (G4). The tilted element a = 1 would pin x = 1/2, which isn't a whole number, so step 2 can't start. This is why the
  theorem asks for a field.

![Left: the line y = x and four flat lines. Right: lines of slope +1 and −1 alternating, with an open circle at (1/2, 1/2)](figures/fig2-what-the-conditions-rule-out.png)

*Figure 2. What the two conditions rule out. Left: many walls, every nonzero element flat. Right: on whole numbers the
pinned point of a = 1 falls at 1/2, between the numbers.*

### Step 4. Where order comes back

The theorem is about elements labelled by one number, their intercept. Mix two dials and the composite of a line from
each pins a third point, on neither dial, and the two orders give different lines (G5; C06 had the order gap). So
order-dependent systems are what you get when one number per element isn't enough. They stay in the theory: the
quaternion core (0.4.4) and the frames live there.

![Blue lines pinned at −1, green lines pinned at 2, and a red composite line pinning a third point at 4.4](figures/fig3-two-dials.png)

*Figure 3. Mixing dials. b = 3 on dial k = −1/2 first, then a = 2 on dial k = 1: the result (red) pins x = 4.4, on
neither dial. The other order gives intercept 2 instead of 11.*

## Assumptions

- The numbers form a field: every nonzero number can be divided by. The Lean theorems use core Lean's `Field` class.
- Each element is labelled by one number, its intercept, and acts as y = m(a)·x + a.
- 0 does nothing (m(0) = 1), and at most one element has slope 0.
- G1 to G5 are exact rational checks on samples; the general statements are the Lean theorems.

## Known vs new

| Statement | Status |
|---|---|
| Affine maps commute exactly when they share a fixed point | known (elementary affine geometry) |
| One-parameter subgroups of the affine group of the line are translations or maps fixing one point | known (elementary; the affine group ax + b) |
| Chaining plus one wall forces m(a) = 1 + k·a, with order-freeness as a consequence, over any field | elementary; proved here in Lean; likely folklore in this form |
| Whole numbers allow slope (−1)^a, so division is needed | ours, a small example; likely known |
| Reading the order-free slice as what chaining with one wall gives, inside a theory where order matters | ours, a reading |

## Files

- `checks.py` → `checks_output.txt`, writes `data.json`; `figures.py` → `figures/fig1` to `fig3`.
- `lean/Lean_6_1_1_30_1_1__OneWall.lean`.
