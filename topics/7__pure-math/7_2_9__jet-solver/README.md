# The jet solver: one small algebra for differential equations, with the operation as its step

**Tree [7.2.9-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.2 Analysis and probability · also at 0.1 (the operation) · follows [0.1.7](../../0__trunk/0_1_7__jet-fields/) (jets) and [7.2.1](../7_2_1__calculus/) (calculus)

> **Names:** a **jet** here is one number that keeps every rung of a curve at a point: value, rate, rate of rate, and so
> on (the standard meaning, Ehresmann's). A **rung** of a jet is one of those derivatives, not a hyperoperation rung of
> [0.2.1](../../0__trunk/0_2_1__hyperoperation-ladder/). The **step** k is the operation's dial. The **wall** is where a step's
> slope m = 1 + k·λ is 0. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

![A jet is samples k apart; at k = 0 they merge into value, rate, curvature](figures/1-jet-is-samples.png)

*Figure 1. The same jet at three settings of the dial. A and B: four samples of e^t taken k apart, and the curve through
them; its rungs are difference quotients. C: at k = 0 the samples merge, and the rungs are the derivatives 1, 1, 1, 1.*

**Status: solid.** Dec 1, 2026. Asked by Brennan on a voice call: "a usable algebra ... and geometry ... I can also see
a geometric view of the same thing", "just the tools as simple as they can be". Then, on the same call, a test set: the
contest calculus problems where "you were just kind of trying to show off how many different techniques you knew", and
the Gaussian integral by turning to polar coordinates. Toolkit: [`jets.py`](jets.py) (plain Python, no libraries).
Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **59 of 59 pass** in about 0.4 s, exact
rationals wherever the claim is exact. Lean: [`Lean_7_2_9__JetSolver.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_9__JetSolver.lean),
8 theorems, core Lean only. Claims C33 and C34.

## The result first

**It works, it is small, and it is known mathematics in one place.** The whole kit is one kind of number and six
moves. A jet with step k is a few samples of a curve taken k apart; it adds, multiplies, divides, takes its rate (D),
and sums back (S). One rule, y ← y₀ + S(F(t, y)), then solves any equation y′ = F(t, y): each round fixes one more
rung. With k > 0 that rule is the step-by-step answer (Euler's polygon); with k = 0 it is the Taylor series. Same code,
the dial decides.

**The operation is the step.** One step of rate r has slope m = 1 + k·r (the lift), and on one step the relative rates of a
product combine by r ∘ₖ s = r + s + k·r·s. That is the discrete product rule, with the corner Δf·Δg as the k·r·s term,
and at k = 0 it is calculus's product rule. Brennan's old div-minus inverse turns out to be the implicit (backward)
step: its slope is the lift of the operation's inverse.

**What it explains that it wasn't built for.** (1) Why numerical methods go unstable: an explicit step on a decaying
mode is stable exactly on a disc centred on the operation's wall, and at the wall itself the step erases the mode. (2) Why the
symmetric step keeps a pendulum's energy: it is the only one of the three steps that running time backwards undoes,
which ties straight into the time's-arrow pages. (3) Why the wave equation has a "magic" time step: at the write speed
of [4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/) the stepped answer is exact. (4) Why heat is harder
than waves: with no step in space the time jet of the heat equation can diverge (Kovalevskaya's example), and any
finite space step cures it, so the dial cannot be sent to 0 in every direction at once.

**On the contest problems it is honest work, not magic.** Of the MIT Integration Bee problems tried, the smooth ones
fall to the one move with no trick at all, and checking any printed answer is one move for every problem. The ones
built around a trick (a kink, a jump, a blow-up at an end, the Gaussian's √π) need the human step: a split, or a
change of view. The jets then finish the job, but they do not find the change of view. For the Gaussian, the polar move
is a change of perspective of exactly the operation's kind (e^(−x²)·e^(−y²) = e^(−r²) is the lift turning adding into
multiplying), and the jets can read off its stretch r, but nothing in them suggests making it.

**How many tricks does it fold into one?** Several, honestly counted. The power rule, the product rule (with
Pascal's row for higher rates), the quotient rule, the chain rule, implicit differentiation, related rates, Taylor
series, separation of variables for y′ = y², the characteristic equation for the oscillator, the integrating factor for
growth, and checking any antiderivative: all are the same few jet moves, with no separate recipe. What it does not fold
in: finding closed forms, and the changes of view (substitutions, splits at kinks, polar coordinates). Those stay with
the person. So it lifts calculus from a bag of tricks to one idea for everything that is local and smooth, and leaves
the global, creative moves where they were.

**Is it new? No.** Every piece is in print: Newton's forward differences and the calculus of finite differences, the
falling-factorial product rule, time-scale calculus (Hilger 1988, whose p ⊕ q = p + q + μpq is the operation with the step
as dial, already noted on [7.2.1](../7_2_1__calculus/)), Taylor-mode automatic differentiation (Moore 1966), the
adjoint and symmetric compositions of numerical integrators (Hairer, Lubich and Wanner), stability regions (Dahlquist),
the Courant number, and Kovalevskaya's divergent series. What the page adds is one small, working toolkit where the operation
is the step and k is the only dial, so these become one picture.

**Is it a lead worth following?** As research, a modest one: the honest next question is whether the same kit, with a
separate dial per direction (the idea already raised on [4.4.22](../../4__gravity/4_4__time-study/4_4_22__written-dial/)),
gives a clean, stable way to step PDEs, where the choice of dials is exactly the stability question. As a tool, yes,
right now: it is about 250 lines, it solves the equations below, and it shows its geometry at every step.

## How it came up

On a voice call (Dec 1) Brennan told the history behind the operation: from high school (around 2002) he saw that finite
differences of curves give the power rule geometrically, used Pascal's triangle for the nth derivative of a product,
and had a "mult-add" operator and a "div-minus" inverse. Calculus looked to him like a fractured bag of tricks; he
wanted one algebra, like a ring, where the operations just work, and a system people could use to solve differential
equations. This page builds the smallest version of that on the operation and tests it.

## The steps, including the misses

### Step 1: what was already in the repo

[0.1.7](../../0__trunk/0_1_7__jet-fields/) has jets as R[ε]/(ε^(n+1)) and notes that weight k means ε² = k·ε, two
samples k apart. [7.2.1](../7_2_1__calculus/) has the discrete product rule as a corner square and identifies the operation
at step h with time-scale calculus. [4.4.13](../../4__gravity/4_4__time-study/4_4_13__quantum/) has Cayley steps
(exactly unitary), and [4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/) the exact leapfrog wave at Courant
number 1. [5.4.2](../../5__fields/5_4_2__common-pdes/) solves the linear PDEs by guessing a twist. Nothing in the repo was
a toolkit you could hand an equation to. So the job was to join these into one kit, not to rediscover them.

### Step 2: the number (a jet), and its corner

Take n + 1 samples of a curve k apart and write the curve through them in Newton's form,
f(t) = c₀ + c₁·t + c₂·t(t − k) + c₃·t(t − k)(t − 2k) + ... The rungs are j!·cⱼ: the value, the difference quotient,
the difference quotient of that, and so on. At k = 0 the products t(t − k)... become t^j and this is the Taylor jet
(Figure 1).

Two jets multiply by multiplying their samples, point by point (check J1a). Written in Newton's form, the product of
two basis curves is

    t^(i) · t^(j) = Σₗ C(i, l)·C(j, l)·l!·k^l · t^(i+j−l)

where l counts the steps the two share. At k = 0 only l = 0 survives (the plain Cauchy product); at k > 0 the extra
terms are the corners, each paid for with one power of k. At order 1 this is ε² = k·ε (J1c, Lean `eps_corner`).

![The product rule's corner is the operation](figures/2-product-rule-corner-is-the-law.png)

*Figure 2. A: one step of a rectangle f × g adds two strips and a corner. B: divided by f·g·k, the strips are the two
relative rates and the corner is k times their product: r_fg = r_f ∘ₖ r_g. As k → 0 the corner fades and the rates
add, which is calculus.*

That is where the operation enters: on one step, relative rates of a product combine by the operation with the step as dial
(J3a, Lean `rates_by_law`), and the slope of the step, f(k)/f(0), is the lift m = 1 + k·r (J3b). Brennan's Pascal
triangle is there too: at k = 0 the second rate of a product follows the row 1, 2, 1 (J2d), and at k > 0 the same
rule carries the corner (J2c).

### Step 3: the rate, the sum back, and the power rule made exact

The rate D is (f(t + k) − f(t))/k. In Newton's form it is exactly the power rule:
D t(t − k)···(t − (j−1)k) = j·t(t − k)···(t − (j−2)k), for every step k, not only in the limit (J2a). This is the
geometric finite-difference power rule Brennan noticed in high school, and it is why Newton's form is the right
coordinate system: in it, differencing is as clean as differentiating. The sum back S undoes D (J2b).

### Step 4: dividing, and the wall

Division is solved rung by rung, and rung m divides by the jet's m-th sample. So 1/a exists unless some sample of a
is 0 (J4a, J4b). At k = 0 only the value counts (J4c). Geometrically: a jet has no inverse when one of its sample
points sits on the wall. This turns up again in Step 9, where log x can't be started at x = 0.

### Step 5: exponential growth, one solver, two settings

![Exponential growth: one solver, two settings](figures/3-growth-one-solver-two-settings.png)

*Figure 3. A: solve(y′ = y) at step k multiplies by m = 1 + k each step, the operation's power (Euler's polygon); smaller
steps hug e^t. B: at k = 0 the same code builds the Taylor jet, one rung per round.*

The solver at step k gives samples (1 + kλ)^i exactly (E1a), which is the operation's i-fold power of λ (E1b, the `wpow`
of the Lean base). At k = 0 it gives the rungs λ^j (E1c), and shrinking k gives e^λ with error about 1/N (E1d). This is
the compound-interest picture already on [0.3.4](../../0__trunk/0_3_4__euler-identity/); here it falls out of the
general solver rather than being built by hand.

### Step 6: the harmonic oscillator, and the miss that taught the most

![The oscillator: three steps, one circle](figures/4-oscillator-three-steps.png)

*Figure 4. A: x″ = −x is a single turning rate iω. The explicit step goes off along the tangent and spirals out; the
implicit step spirals in; half a step each way stays on the circle. B: step, then run the same step with time reversed.
Only the symmetric step comes back to 1.*

At k = 0 the solver gives cos 2t's rungs 1, 0, −4, 0, 16, ... (O1). The first try at k > 0 was a miss, and a useful
one: the explicit step adds energy by exactly 1 + k²ω² every step (O2a), because its slope 1 + ikω has modulus above 1
(O2b). Geometrically, each step walks along the tangent and lands outside the circle.

Two repairs come straight from the axioms. The implicit step y(t) = y(t + k) − kλ·y(t + k) has slope 1/(1 − kλ), and
that is the lift of the operation's inverse of −λ (O4b, Lean `backward_is_law_inverse`): Brennan's div-minus is backward
Euler. It spirals in instead (O2c). Half a step forward then half a step back keeps |m| = 1 (O2d), and with exact
rationals the energy stays exactly 1 (O3); after a full turn it lands within 0.004 of the true point while the explicit
run has drifted to radius 1.48 (O5).

Why it works is the time's-arrow point. Run the explicit step and then the same step with time reversed, and you get
1 − k²λ², not 1 (O4c, Lean `forward_reversed`): the explicit step has a built-in direction. The symmetric step is
undone by reversing time (O4d, Lean `symmetric_reversed`). This is known numerics (the symmetric composition of a
method and its adjoint), but here it sits on the same footing as [4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/)'s
reversible write rule.

### Step 7: a nonlinear equation, where the textbook needs a trick

For y′ = y² the textbook separates variables. The solver doesn't need to: its rungs come out j!, the series of
1/(1 − t) (N1), and the ratio of rungs gives radius 1, exactly the time the answer runs off to infinity (N2). For
y′ = t + y², which has no elementary answer, the jet at t = 0.5 matches a fine Runge–Kutta run to 10⁻⁹ (N3). This is
the "one rule instead of a bag of tricks" Brennan wanted, within its range: the series converges only out to the
nearest blow-up.

### Step 8: the heat equation, and stability as the wall

The space part is the same jet with step h: the second difference of sin(qx) is sin(qx) times the rate
λ(q) = −(4/h²)·sin²(qh/2) (H1). Then each mode just decays, one step at a time, by the lift of its own rate.
Symmetric steps solve it at second order: halving h and k cuts the error by about 4 (H2).

![Heat: stability is staying off the wall](figures/5-heat-stability-is-the-wall.png)

*Figure 5. A: the lift of one explicit step for every mode on a 32-point ring. At k = h²/4 the fastest mode's lift is
0: it sits on the wall and the step erases it. Past k = h²/2 it drops below −1 and the run blows up. The symmetric step
never leaves (−1, 1). B: as a function of kλ, the explicit step is stable on a disc centred on the wall kλ = −1.*

This is the explaining-something-it-wasn't-built-for moment. The operation has a wall, the slope m = 0 where a move forgets
everything. For an explicit step that is kλ = −1, and the textbook stability disc |1 + kλ| ≤ 1 is the disc centred on
it (H3a, H3b). Stability is staying within one step of the wall's mirror image; at the wall itself information is lost.
The symmetric step's lift (1 + kλ/2)/(1 − kλ/2) stays strictly inside for every decay rate (H3c), which is why it is
"unconditionally stable". The facts are standard (von Neumann, Dahlquist, Crank–Nicolson 1947); the reading as the
wall is the framework's.

### Step 9: a bound, k → 0 is not always allowed

![Heat needs a finite step](figures/6-heat-needs-a-finite-step.png)

*Figure 6. The size of the time jet's Taylor coefficients for the heat equation with u₀ = 1/(1 + x²). With no space
step they grow like (2j)!/j!, so the series in t converges nowhere. With any space step h they are bounded by
(4/h²)^j/j!, and it converges for all t.*

The time jet of u_t = u_xx is u_t's rungs = the space rungs taken twice as often. The toolkit's own division finds the
space rungs of 1/(1 + x²): (−1)^j (2j)! (H4a). So the Taylor coefficients in t are (2j)!/j!, and the time jet has
radius 0 (H4b): Kovalevskaya's 1874 example, the classic case where a power series solution of a PDE fails. With any
finite space step h every rate is at most 4/h² in size (H4c), and the time jet converges. Kept as a bound on the tool
and on the operation: the k → 0 limit cannot be taken in every direction at once for a parabolic equation.

### Step 10: the wave equation at the write speed

With the time step equal to the space step over c, the stepped wave (leapfrog) is exactly d'Alembert's answer: two
half-bumps, each moving one cell per step (W1). Any other ratio is only approximate. This is Courant, Friedrichs and
Lewy's 1928 observation, already on [4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/) as "light at write
speed"; the solver just inherits it.

### Step 11: the contest test, and the Gaussian

![Contest integrals and the Gaussian's polar move](figures/7-contest-and-gaussian.png)

*Figure 7. A: problems from the MIT Integration Bee 2013 qualifying round, numbered as there. Green: done by the one
move. Orange: done after a human split. Red: needed a human change of view first. B: e^(−x²)·e^(−y²) = e^(−r²) turns
squares into rings; each ring has area 2πr·dr.*

Brennan asked for the kind of contest problems where everyone shows off different techniques. An integral is the
equation F′ = f with F = 0 at the start, so the solver's one move applies: put a jet of x on each piece, take f of it,
sum back with S, read the end, carry on. The elementary functions are themselves one more small equation each
(exp′ = exp, log′ = 1/x, and so on), solved by the same rule. The problems (MIT Integration Bee 2013, qualifying
round, as numbered there):

- **#4** ∫₁¹¹ (x³ − 3x² + 3x − 1) dx = 2500: exact (C1).
- **#11** ∫₀^π sin²x cos²x dx = π/8: to 10⁻¹², no double-angle identity needed (C2).
- **#5** ∫₀² √(12 − 3x²) dx = π√3: works, but crawls (errors 10⁻³, then 10⁻⁴), because the curve stands straight up at
  x = 2, where a jet has no rate. The textbook's circle (a trig substitution) is exact (C3).
- **#2** ∫₋₁³ e^|x| dx = e³ + e − 2: exact, but only after a person splits at the kink x = 0 (C4).
- **#14** ∫₀²⁵⁶ (x − ⌊x⌋)² dx = 256/3: exact after splitting at every jump (C7).
- **#9** ∫₀¹ log x dx = −1: the jet can't start at x = 0, the toolkit refuses with "sample on the wall"; after the change
  x = e^(−u) it is exact (C5).
- **#12** ∫₀⁴⁴¹ π sin(π√x)/√x dx = 4: stuck at x = 0 the same way; after x = u² it is exact (C6).
- **Checking answers**, #3, #13, #17, #18, #19: one move for every problem. Differentiate the printed answer as a jet
  and compare every rung with the integrand (C8). Checking is uniform; inventing the closed form is not.

**The Gaussian.** The jets get ∫ e^(−x²) dx = √π as a number directly, to 10⁻¹² (C9a), with no trick. They do not say
why it is √π. The classic route squares the integral and turns to polar coordinates: e^(−x²)·e^(−y²) = e^(−(x² + y²)),
then rings of radius r and width dr, area 2πr·dr. The jets can do each part of that: the stretch of the polar map,
dx dy = r dr dθ, is read off the rate rungs (C9b), and the radial integral ∫ r e^(−r²) dr = 1/2 makes I² = π (C9c).
The first move, squaring, is the operation's own bridge: adding exponents inside is multiplying outside, the lift. The
second move, turning to polar, is a change of perspective in exactly the sense of the README's tagline, and the
law's polar reading ([0.7](../../0__trunk/0_7__slope-intercept/)) is where the repo already draws it. But the honest
answer to "does the toolkit make the coordinate change natural?" is no: it can verify and finish a change of view, and
it never proposes one. That choice stays with the person, which is what made those contests fun.

### Step 12: related rates, a cone filling with water

![A cone filling](figures/8-cone-related-rates.png)

*Figure 8. A: water poured at 2 m³/min into a cone-shaped tank, radius 2 m and height 4 m. The surface is a plane
slicing the cone, a disc of radius h/2. B: the jet at depth 3 m (blue) against the exact depth curve (grey).*

Brennan remembered a contest problem about filling a cup, with a plane cutting it. The classic version (Stewart's
textbook) is this cone. In the textbook it is "related rates": write V in terms of h, differentiate both sides with the
chain rule, solve for dh/dt. For the jets it is just an equation: the level rises at the inflow spread over the slice,
h′ = Q/(πh²/4), and one solve at h = 3 gives the rate 8/(9π) ≈ 0.283 m/min (R1) and the next rung, how fast that rate
is slowing, which matches the exact curve h = (24t/π)^(1/3) (R2). At the empty start the slice has no area, so the
jet's sample sits on the wall and the rate is infinite; turned round, as time per unit depth, the jets integrate cleanly
and the tank is full at 8π/3 ≈ 8.38 minutes (R3). Related rates is not a separate trick here: it is the solver.

### Step 13: the three simplest PDEs, each against its known solution

![Transport, heat and wave](figures/9-three-simplest-pdes.png)

*Figure 9. A: transport, a tent sliding along; exact at one cell per step, smeared at half a cell. B: heat, a hot spot
spreading; each wiggle decays by its step's lift, and the dotted heat kernel lies on top. C: wave, a plucked string;
at the write speed the stepped string is d'Alembert's answer exactly, reflections and all.*

Brennan asked for all three. The same pattern does each one: the space part is the jet with step h, which gives each
wiggle its own rate, and time is stepped by that rate's lift.

- **Transport** u_t + c·u_x = 0. With the time step equal to one cell over c, the tent slides 20 cells exactly
  unchanged (P1a). At half that step it still slides and keeps its total, but smears to about half its height (P1b):
  the step's lift has |m| < 1 for every wiggle, the numerical diffusion every textbook warns about.
- **Heat** u_t = u_xx. A hot spot (the heat kernel at t = 0.5) stepped symmetrically to t = 1.5 matches the heat kernel
  to 2·10⁻⁴ and keeps its total heat to rounding (P2).
- **Wave** u_tt = c²u_xx. A string plucked a quarter of the way along, released from rest and stepped 30 times at the
  write speed, is exactly d'Alembert's two half-shapes, reflected off the fixed ends (P3). This is
  [4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/)'s self-writing log: when the log is written one cell per
  step, the speed of light is the write speed, and the stepped wave is the true wave, not an approximation of it.

The two exact cases, transport and wave, are both "one cell per step" (Courant number 1). Heat has no such speed, and
that is the same fact as Step 9's bound: heat spreads at every speed at once, so no finite step is exact.

## See this, do this: a map to the standard methods

Brennan asked for a standard workflow, "when you see this, do this", and said that where one already exists we should
point to it rather than rebuild it. Most of it does exist. Each row below names what you see, the standard method
(known, with a source), and where the jets and the operation slot in. Nothing in the first two columns is ours.

| You see | Standard move (known) | Where the jets and the operation fit |
|---|---|---|
| y′ = F(t, y) with a starting value | Taylor series, Euler and Runge–Kutta steps (Hairer, Nørsett and Wanner 1993) | `solve`: one call, Taylor at k = 0, Euler at k > 0 |
| a long run, a stiff or a reversible system | implicit or symmetric steps (Hairer, Lubich and Wanner 2006) | backward step = the operation's inverse; symmetric step reversible (C33) |
| quantities tied by a shape (related rates) | write the relation, differentiate (Stewart, *Calculus* §3.9) | write it as y′ = F and `solve` (Step 12) |
| linear, constant coefficients | characteristic equation | each rate's step is its lift m = 1 + kλ (Steps 5, 6) |
| ∫ of an elementary function | Risch's algorithm decides whether an elementary antiderivative exists (Risch 1969; Bronstein 2005) | jets give the number and check any answer; they don't find closed forms |
| a kink, a jump or an endpoint singularity | split the interval, substitute | not folded in: the person's move (Step 11) |
| a symmetry (rotation, scaling, a shift) | Lie's method: find the symmetry on jet space, change to coordinates where it becomes a shift (Olver 1986; Bluman and Kumei 1989) | the operation is such a symmetry, and its log coordinate ln(1 + k·a)/k turns ∘ₖ into + (known: the formal group log). The Gaussian's polar move is this with rotation |
| a u_xx + 2b u_xy + c u_yy | classify by b² − ac: wave (hyperbolic), heat (parabolic), Laplace (elliptic), then use each canonical form (Strauss 2008, ch. 1) | wave and transport: exact at one cell per step; heat: needs a finite space step (Steps 9, 13). The three-way split by a discriminant is the same kind of split as the repo's Δ = k² − 4d (a parallel only, not a theorem) |
| u_t + c·u_x = 0, or any first-order PDE | characteristics | Courant 1 rides the characteristic exactly (P1a) |
| a linear PDE on an interval | separation of variables, Fourier series | each wiggle steps by its own lift (P2) |

The one question Brennan asked that these methods answer best is "which dial or coordinates to use": Lie's symmetry
method is exactly that, and it already works on jets. So the honest map is: the jets and the operation are the stepping
layer under the standard methods, and Lie symmetries are the published answer to choosing coordinates. A tool that
reads a symmetry off an equation and hands back the operation's dial for it is the piece that would be new; it is not built.

## What this means

- **One algebra, one solver, one dial.** The pieces Brennan wanted joined are joined: the power rule is exact in
  Newton's form, the product rule is the operation, the inverse is div-minus, and the same code moves from finite steps to
  calculus as k goes to 0.
- **The operation's wall is the stability boundary.** That is the result here most worth remembering, because it is a
  reading of a known fact that nobody would build the operation to explain.
- **Two bounds, kept.** The dial can't be sent to 0 in every direction at once (heat). And the toolkit does not find
  changes of view: kinks, jumps, end singularities and polar coordinates still need the person.

## What's open

- **Per-direction dials for PDEs.** Give space and time their own step (k_t, k_x) and ask which pairs keep every mode
  off the wall; for heat that is the known k_t ≤ k_x²/2, for waves the Courant number. Is there one rule for choosing
  them from the axioms? (Ties to [4.4.22](../../4__gravity/4_4__time-study/4_4_22__written-dial/), where the dial is written by
  the log.)
- **Steps that move.** An adaptive step is a dial that changes as you go. Whether the operation's way of changing a dial
  gives a good adaptive rule has not been tried.
- **Higher orders in Lean.** Only order 1 is proved; the falling-factorial product and the exact power rule are checked
  in Python.

## Assumptions

- Jets are polynomials in Newton's form over a field (Fractions, floats or complex numbers in the code); the Lean
  theorems hold over any commutative ring (order-1 identities) or field (the steps).
- The elementary functions of a jet (exp, log, sqrt, sin, cos, atan) are found at k = 0 from their own small equations
  and assume the curve is smooth at the jet's point and, for log and sqrt, positive there. At k > 0 they act on each
  sample.
- The cone tank, transport, heat-kernel and plucked-string checks use the textbook set-ups named in the text; the heat
  kernel check is numerical (2·10⁻⁴), the transport and plucked-string checks are exact rationals.
- `integrate` assumes the integrand is smooth on each piece; splits at kinks and jumps are chosen by hand.
- Stability is proved in Lean for real rates (Dec 1, 2026, claim C34, `JetSolver.stable_iff`, `JetSolver.heat_top_wall`, `JetSolver.heat_top_edge`, `JetSolver.heat_top_blowup`, `JetSolver.heat_top_calm`): −2 ≤ kλ ≤ 0 is the interval centred on the wall, and the heat equation's top wiggle λ = −4/h² is erased at k = h²/4 and blows up past h²/2. The complex disc (the oscillator) and Kovalevskaya's divergence at k = 0 (claim C39) are checked numerically only.
- The heat and wave checks use a periodic ring of cells. The heat convergence check (H2) and the oscillator drift (O5)
  are numerical; everything marked exact is checked with exact rationals.
- The contest problems were read from the MIT Integration Bee 2013 qualifying-round answer sheet; a few were hard to
  read from the PDF text, and one (#6) is left out because its reading didn't give the printed answer.

## Known vs new

| Claim | Status | Sources |
|---|---|---|
| Newton's form, forward differences, exact power rule for falling factorials | known | Newton; Boole 1860; Jordan 1939; Graham, Knuth and Patashnik, *Concrete Mathematics* |
| Product of falling factorials Σ C(i,l)C(j,l)l! x^(i+j−l); discrete product rule with the corner | known | *Concrete Mathematics* §2.6, §5 |
| Relative rates at step μ combine by p + q + μpq | known | Hilger 1988; Bohner and Peterson 2001 (already on 7.2.1) |
| Taylor-series solution of ODEs by recursive jet arithmetic | known | Moore 1966; Corliss and Chang 1982; Griewank and Walther 2008 |
| Backward Euler is the adjoint of forward Euler; symmetric compositions are time-reversible | known | Hairer, Lubich and Wanner, *Geometric Numerical Integration*, II.3–II.4 |
| Backward step's slope is the lift of the operation's inverse (div-minus) | reframing | the algebra is one line; the reading is ours |
| Stability disc of the explicit step centred on the operation's wall; the wall erases a mode | reframing | von Neumann; Dahlquist 1956; the wall reading is ours |
| Crank–Nicolson is unconditionally stable for heat | known | Crank and Nicolson 1947 |
| Leapfrog wave exact at Courant number 1 | known | Courant, Friedrichs and Lewy 1928 (already on 4.4.20) |
| The "see this, do this" map: classification of second-order PDEs, characteristics, separation of variables, Risch, Lie symmetry methods and canonical coordinates | known | Strauss 2008; Risch 1969; Bronstein 2005; Olver 1986; Bluman and Kumei 1989 |
| Related rates as one ODE solve; upwind transport exact at Courant 1 and diffusive below it | known | Stewart, *Calculus*; Courant, Friedrichs and Lewy 1928 |
| Heat equation's time series diverges for 1/(1 + x²) | known | Kovalevskaya 1874 |
| One kit where the operation is the step and k the only dial, from Euler's polygon to Taylor series | new as packaging | no new theorem |

## Sources

- MIT Integration Bee, 2013 qualifying round with answers: https://math.mit.edu/~yyao1/pdf/qualifying_round_2013_answers.pdf
- S. Hilger, *Ein Maßkettenkalkül mit Anwendung auf Zentrumsmannigfaltigkeiten*, PhD thesis, Würzburg 1988; M. Bohner and A. Peterson, *Dynamic Equations on Time Scales*, Birkhäuser 2001.
- R. E. Moore, *Interval Analysis*, Prentice-Hall 1966; G. Corliss and Y. F. Chang, "Solving ordinary differential equations using Taylor series", ACM TOMS 8 (1982).
- E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer 2006.
- G. Dahlquist, "Convergence and stability in the numerical integration of ODEs", Math. Scand. 4 (1956).
- J. Crank and P. Nicolson, Proc. Cambridge Phil. Soc. 43 (1947).
- R. Courant, K. Friedrichs and H. Lewy, Math. Ann. 100 (1928).
- S. Kovalevskaya, "Zur Theorie der partiellen Differentialgleichungen", J. reine angew. Math. 80 (1875).
- G. Dahlquist, "A special stability problem for linear multistep methods", BIT 3 (1963) (stability regions).
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed., Springer 1993.
- J. Stewart, *Calculus*, §3.9 Related Rates (the cone tank example).
- R. H. Risch, "The problem of integration in finite terms", Trans. AMS 139 (1969); M. Bronstein, *Symbolic Integration I*, 2nd ed., Springer 2005.
- P. J. Olver, *Applications of Lie Groups to Differential Equations*, Springer 1986; G. W. Bluman and S. Kumei, *Symmetries and Differential Equations*, Springer 1989.
- W. A. Strauss, *Partial Differential Equations: An Introduction*, 2nd ed., Wiley 2008.
- R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley 1994.

## Files

- [`jets.py`](jets.py): the toolkit. `Jet` (add, multiply, divide, `at`, `samples`, `rungs`), `D`, `S`, `solve`,
  the elementary functions, `integrate`, and the operation's steps `forward`, `backward`, `symmetric`, `law`, `law_inv`.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): 59 checks, J (the algebra), E (growth),
  O (oscillator), N (nonlinear), H (heat), W (wave), C (contest integrals and the Gaussian), R (the filling cone),
  P (transport, heat and wave against their known solutions).
- [`figures.py`](figures.py) → `figures/1` to `figures/9`.
- [docs/TEACHING-NOTE.md](../../../docs/TEACHING-NOTE.md): a very rough draft of how to teach the operation, built on this page.
- Lean: [`lean-library/FusedAlgebra/Topics/Lean_7_2_9__JetSolver.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_9__JetSolver.lean).
