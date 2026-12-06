# The speed ruler: from a clock and a ruler read as one value (Dec 6, 2026)

**Tree [4.1.5-S](../../../docs/TREE.md)** · solid · 4 Gravity and spacetime › 4.1 Special relativity · a core result since Dec 6, 06:20, when Brennan widened axiom 2 (see "What it rests on") · claim C122 · also at [0.4.4.1](../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md) (number jobs) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 6, 2026: "Start it", to the question "should we derive the speed ruler from the axioms so the first
speed check (Reality Check target L1) can count? It would be a new core result."

Lean: [`Lean_4_1_5__SpeedRuler.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_4_1_5__SpeedRuler.lean)
(60 theorems, no `sorry`). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **15 of 15
pass** (exact fractions). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

## The answer first

**Update, Dec 6, 2026, 06:20: it is now a core result.** Asked "Should axiom 2 cover a frame's motion?", Brennan
answered "Yes, widen axiom 2". So the one reading below is part of axiom 2, the speed ruler sits in
[AXIOMS.md](../../../docs/AXIOMS.md) heading 2.6, C122 is a theorem row, and Reality Check's L1 and L5 count as derived.
The rest of this page is kept as written before his answer.

**Was the speed ruler derived from the axioms alone? Almost. One reading is needed that the axioms don't state
outright, so nothing was added to the core results, and it waits on Brennan.**

Until today the theory had a ruler it could not account for. Core result 2.6 (C114) said: read the lift
s = 1 + k·a of an element as the Doppler factor squared, and its speed is v = (s − 1)/(s + 1). That formula, and the
moving clock's rate 2D/(D² + 1), were Einstein's and Bondi's, written in. The page called it "a choice of ruler".

Here the ruler comes out as a theorem, from three things:

1. **A frame is a clock and a ruler (axiom 2), and a step it reads is one two-part value** t + x·u: t ticks of the
   clock, x cells of the ruler. The move u is one cell of the ruler, and doing it twice gives u·u = p·u + q for some
   numbers p and q (any two-part values that multiply have this form, C115).
2. **A change to a moving frame is a turn at a cell that can't tell where the frame's zero sits.** By C119 it then
   multiplies by one fixed value z of the plane.
3. **A speed is cells of the ruler per tick of the clock.** That is a definition, the same one the log uses.

From these, in Lean, for every p and q:

- The clock's tick lands on z itself, so the turned clock moves at **v = (ruler part of z)/(clock part of z)**.
- Chaining two changes multiplies their values, so speeds compose as **(v + w + p·v·w)/(1 + q·v·w)**.
- A value's size is x² + p·x·y − q·y², and sizes multiply. So a ray of size zero stays one under every change:
  **its speed is the same in every frame.** Those rays are the plane's walls.

One observed fact then fixes p and q: there is a finite speed c that every frame agrees on, the same both ways.
That is the split plane with p = 0 and q = 1/c², and the rule is Einstein's (v + w)/(1 + v·w/c²). Had no finite
speed been shared, q would be 0 and the rule Galileo's v + w.

![The plane: a clock, a ruler, the walls, and where a tick lands](figures/plane_ruler.png)

*The resting clock's tick points straight up. A change of frame multiplies it by one value and it lands somewhere
on the dashed curve (size one). Its speed is how far along the ruler it lands over how far up the clock. The orange
walls are the rays no change of frame can move off themselves: light.*

## The dial comes back out

The operation was not put in above. It comes out.

Each wall is stretched by a change of frame: the forward wall by plus(z) = x + y/c, the backward one by
minus(z) = x − y/c. Both multiply under chaining (`plus_mul`, `minus_mul`). Their ratio needs no units:

**lift(z) = plus(z)/minus(z), and lifts multiply** (`lift_mul`).

Name a change of frame by one number a, the element of dial k whose slope is that lift, m = 1 + k·a = lift(z). Then
chaining two changes composes their names by the operation, a ∘ₖ b = a + b + k·a·b (`ruler_is_operation`), and

**v = c·(m − 1)/(m + 1) = c·k·a/(2 + k·a)** (`speed_from_lift`, `speed_of_element`).

In slope-intercept letters: the element a on dial k is the line y = mx + b with slope m = 1 + k·a and intercept
b = a, and its slope m is how much more the change stretches the forward wall than the backward one. That is the
old ruler, and it is now a theorem (`speed_is_wall_speed` ties it to C114's `LeaningHelix.Wall.speed`). The wall of
the dial, the element −1/k with slope 0, is the ray on the backward wall: light.

This is what a reviewer warned about, and it holds: the operation alone does not pick out relativity. Any
one-number name for a chained family composes by the operation on some dial (C96), Galileo's included, on dial
zero. All the content is in the ruler, and the ruler comes from the plane.

![Three planes, three rules](figures/three_planes.png)

*Two equal changes chained. On the split plane the result never passes the wall. On the dual plane speeds add. On
the complex plane they run off to infinity at a finite speed, which is a quarter turn of a circle.*

## The clock

A change of frame of **size one** that moves at v has clock part a with a² = 1/(1 − q·v²). The resting frame counts
a of its ticks for each tick of the moving clock (`clock_line`), so the moving clock runs at r = 1/a, and

**r² = 1 − v²/c²** (`clock_rate`).

Such a change keeps the interval t² − x²/c² of every step (`interval_kept`), and its lift is the forward stretch
squared (`lift_is_doppler_sq`): the forward stretch D is Bondi's k, the Doppler factor, and r = 2D/(D² + 1).

Why size one? This is the step where Ignatowski used isotropy (a clock moving left runs like one moving right).
The axioms have something else that does the same job: they assume **no time direction** (the Assumptions line of
[AXIOMS.md](../../../docs/AXIOMS.md), section 1; C27). Take the changes of frame that keep a frame's unit of size.
If they chain, if the time-reverse of one is one, and if the only one that stays at rest is no change at all, then
every one of them has size exactly 1 (`size_one_of_no_time_direction`). The proof is two lines: the time-reverse of
the turn by z is the turn by its mirror (`reverse_is_mirror`), z times its mirror is the plain number size(z)
(`mul_mirror`), and a plain number is a change that stays at rest.

The condition can't be dropped. The changes that leave the forward wall alone (x + y = 1) chain and hold only the
identity at rest, yet one of them has size 3 (`one_wall_family`). Their clock would run at 1 + v: fast one way, slow
the other.

![The clock rate, and what no time direction rules out](figures/clock_rate.png)

## How we got here, misses included

1. **First try: the one-number route.** The Dec 5 survey proposed frames along a line related by one-number
   straight-line maps that chain, which give the operation (C96). That is true and it is the chaining half. But
   it says nothing about what a speed is: a one-number family composes by the operation whatever the frames are
   doing, so no ruler can come from there. A miss worth keeping: the operation is where the ruler ends up, not
   where it starts.
2. **What a speed needs.** Two numbers, a time and a distance. So the frame change has to act on a pair, and the
   pair has to be something the operation runs on. C115's planes are exactly the two-part values that multiply.
3. **What a change of frame is.** C119 already says a turn that can't tell the zero is a multiplication, on any
   set. On the plane that gives straight maps that chain, with nothing more assumed (`frame_change_is_turn`,
   `turn_adds`, `turn_scales`). Ignatowski's linearity and group property both come out of this one step.
4. **A surprise: reciprocity is free, isotropy is not.** With p = 0 the undo of a change runs at exactly −v
   (`undo_reverses`), with nothing assumed. But the clock rate still had a loose end: any family
   (stretch)·(size-one turn) chains just as well and gives the same speeds with a lopsided clock. This is the
   anisotropic relativity of the literature. We looked for what in the axioms could pin it and found "no time
   direction", which is already there.
5. **A second loose end: p.** With p ≠ 0 the two wall speeds differ and the undo runs at −v/(1 + p·v)
   (`undo_speed`). That is not physics: it is how the far clocks are set. Setting them again, t ↦ t + (p/2)·x with
   the ruler left alone, turns any plane into one with p = 0 and leaves the clock's own direction where it was
   (`reset_far_clocks`). So p = 0 is a convention, and only the sign and size of q + p²/4 are observed.
6. **Light as a velocity.** No frame moves at light speed: the wall rays have size zero and are not changes of
   frame. For Reality Check's L1, which asks for a velocity at c, the sheet names a velocity by D and uses the ray
   (D² + 1, D² − 1), which for D > 0 is the size-one turn in other units and at D = 0 is the wall ray itself
   (`ray_is_turn`, `ray_mul`).

## What it rests on, and the one thing that waited

*Settled Dec 6, 06:20: Brennan, "Yes, widen axiom 2". The reading below is now part of axiom 2; the lists under "Until he says yes" no longer hold.*

The theorems are proved. What is not settled is whether steps 1 and 2 above are the axioms or an addition to them.

- C119 is the unflagged part of axiom 6: a turn's rule can't tell where a cell's zero sits, "its turn and its size
  both" (Brennan, Dec 5, "1. yes"). C121 reads the same on a frame's rest (its zero of rate).
- What this page adds is the reading that **a frame's clock and ruler are one two-part value, and that the frame's
  state of motion is part of its own zero.** In plain words: no frame's rest is special, and the rule for changing
  frame can't tell which frame it starts from. That is the **relativity principle**. The axioms' own zero has the
  same form, but the axioms as written speak of a clock's zero of turn and a cell's unit of size, not of motion.

Each earlier reading of own zero was put to Brennan before it was used, so this one is too. Until he says yes:

- nothing is added to [AXIOMS.md](../../../docs/AXIOMS.md)'s axioms or core results; the question is in its
  section 5;
- Reality Check's L1 and L5 stay labelled adapted, though both goals are now proved through these theorems
  (`l1`, `l5` in the answer sheet);
- C122 is a position in [claims.csv](../../../docs/claims.csv), not a theorem row.

If he says yes, this becomes a core result with no flagged axiom under it, and L1 and L5 count.

## For Reality Check

| Target | Before | Now |
|---|---|---|
| L1, light's speed limit | adapted: the ruler read in from Einstein and Bondi | derived (Dec 6, 06:20): the goal is proved through the theorems here, and the reading is part of axiom 2 |
| L5, moving clocks | adapted, goal not proved (no boosts) | derived (Dec 6, 06:20): the goal is proved again, boosts included |
| L2, the interval under boosts | unproven | unproven: boosts on one line now keep the interval and are undone, but the goal asks for boosted histories and a rule for which histories are allowed, and a history on the sheet is a log on the grid |
| L3, three space directions | partly derived | unchanged: these boosts run on one line and commute, so they leave no rotation |

## Assumptions

- **The reading (part of axiom 2 since Dec 6, 06:20, Brennan: "Yes, widen axiom 2"):** a frame's reading of a step is one two-part value of a plane, clock part and
  ruler part, and a change to a moving frame is a rule that commutes with moving the frame's zero by any value of
  that plane. The hypothesis of `frame_change_is_turn` says exactly this.
- **One line only.** One clock and one ruler. Three rulers need more than a plane (boosts in different directions
  don't commute, C11), and nothing here speaks to that.
- **Speed is defined** as the ruler part over the clock part of where the clock's tick lands.
- **Observed, not derived:** that a finite speed is shared by all frames, and its value c. In the plane's letters,
  the sign and size of q (with p = 0). c = 1 is then a choice of units.
- **p = 0 is a convention** about how far clocks are set (`reset_far_clocks`), not an observation.
- **For the clock rate only:** the changes that keep a frame's unit chain, their time-reverses are among them (no
  time direction), and the only one at rest is the identity. These are the hypotheses of
  `size_one_of_no_time_direction`. The first and last say that comparing units is consistent; the middle one is
  the axioms' "no time direction".
- **Numbers are rationals** in Lean, so the sheet's velocities are the ones whose forward stretch D is rational.
  Nothing is checked numerically only; checks.py mirrors the Lean file in exact fractions.

## Known vs new

All of the mathematics here is known. This is a reframing.

- **Known:** relativity without a light postulate. From the relativity principle, straight maps that form a group
  and isotropy, the changes of frame are Lorentz's or Galileo's with one constant left for observation. W. von
  Ignatowski, "Einige allgemeine Bemerkungen zum Relativitätsprinzip", Physikalische Zeitschrift 11 (1910)
  972–976, and "Das Relativitätsprinzip", Archiv der Mathematik und Physik 17 (1911) 1–24; J.-M. Lévy-Leblond,
  "One more derivation of the Lorentz transformation", American Journal of Physics 44 (1976) 271–277; N. D.
  Mermin, "Relativity without light", American Journal of Physics 52 (1984) 119–124. These four citations were
  checked against reference lists on Dec 6, 2026. Frank and Rothe (1911) is usually cited beside Ignatowski; that
  one is from memory and was not checked.
- **Known:** the three two-part number planes as the Euclidean, Galilean and Minkowski planes (I. M. Yaglom, *A
  Simple Non-Euclidean Geometry and Its Physical Basis*, 1979; from memory, not checked). Bondi's k-calculus
  (1964) for the Doppler factor. That the one-way speed of light is a convention about setting clocks
  (Reichenbach; from memory). That dropping isotropy leaves lopsided families (S. Sonego and M. Pin, "Foundations
  of anisotropic relativistic mechanics", Journal of Mathematical Physics 50 (2009) 042902, checked; Bogoslovsky's
  earlier work, from memory).
- **Ours (a reading, not new mathematics):** getting Ignatowski's straight maps and group in one step from "a turn
  can't tell the zero" (C119); the old ruler v = (s − 1)/(s + 1) as the ratio of the two walls' stretches; and "no
  time direction" standing in for isotropy in the clock rate. We have not seen the last one put this way, but in
  one space dimension time reversal and mirror reversal do the same job, so it is unlikely to be new.

## Files

- [`Lean_4_1_5__SpeedRuler.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_4_1_5__SpeedRuler.lean): the proofs.
- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt): the same statements in exact fractions.
- [`figures.py`](figures.py), [`figures/`](figures/): the three pictures.
- The answer sheet: [`RootCompositionRealityCheck.lean`](../../../lean-library/RootCompositionRealityCheck.lean)
  (`l1`, `l5`), and [docs/REALITY-CHECK.md](../../../docs/REALITY-CHECK.md).
