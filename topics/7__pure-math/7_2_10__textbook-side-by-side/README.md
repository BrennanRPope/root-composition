# The textbook side by side: Stewart's worked examples, the textbook's way and the operation's

**Tree [7.2.10-W](../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.2 Analysis and probability · also at 0.5 (known math in the axioms) · follows [7.2.9](../7_2_9__jet-solver/) (the jet solver) and the [teachers' note](../../../docs/TEACHING-NOTE.md)

> **Names:** as on [7.2.9](../7_2_9__jet-solver/): a **jet** is a number that keeps its rates, the **step** k is the
> law's dial, a **rung** is one derivative (not a hyperoperation rung), the **wall** is where a slope m = 1 + k·λ is 0,
> and the **corner** is the k·ab term of the operation (the ΔfΔg of the product rule). See
> [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

![Verdict map: 39 examples by chapter, coloured helps, same, doesn't help](figures/1-verdict-map.png)

**Status: working.** Dec 1, 2026. Brennan, in the jet task's thread: "I think either way, the unification of variables
will still need a side by side on many of the worked examples in textbooks", and "Yes" to running it from Stewart's
worked examples. He also expects "alternative approaches to [the] standard curriculum", so this page points to the
published ones rather than inventing another. Code: [`sbs.py`](sbs.py) (the operation's side, one function per example, on
the toolkit [`jets.py`](../7_2_9__jet-solver/jets.py)). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **39 of 39 pass**, the whole file in under 0.1 s; each check works the
textbook's answer independently and compares it with the operation's. Exact rationals wherever the answer is exact.

## The result first

**Of 39 worked examples, taken in Stewart's order from limits to series, the operation helps on 15, does the same work on 14,
and doesn't help on 10.**

- **Where it helps, it mostly helps by giving a reason, not by saving work.** 11 of the 15 are reasons: why the
  product rule has the form it has (the corner), why the chain rule multiplies (tangent lines y = mx + b compose), why
  logarithmic differentiation adds (the operation at k = 0), why the fundamental theorem holds (a telescope, exact at every
  step), why a linear first-order equation's answers are a straight line in the starting value. Only 4 are shortcuts:
  a 0/0 limit in one jet pass instead of rationalising (§2.2) or three rounds of L'Hôpital (§4.4), a Riemann sum in
  closed form with no Σi² formula (§5.1), and the logistic equation solved as a line in 1/P (§9.4).
- **It helps most in chapters 3 and 9:** the rules of differentiation and differential equations. Those are the two
  places where the textbook is really talking about one step composed with another.
- **It doesn't help with existence, infinity or finding antiderivatives.** The ten misses are the squeeze theorem,
  sin θ/θ, the closed-interval method, the mean value theorem, a limit at infinity of e^x/x², substitution, trigonometric
  substitution, partial fractions, an improper integral and the ratio test. Each is kept: together they draw the edge of
  the operation as a teaching tool. In four of them (§5.5, §7.1, §7.3, §7.4) the jet can still check the answer in one pass;
  it can't find it.
- **Same work is the honest middle.** Implicit differentiation, related rates, optimisation, Newton's method and series
  multiplication come out the same: the jet does them mechanically, but a student who knows the textbook rule is doing
  the same arithmetic.

## How to read the tables

Each row is one worked example. The problem is restated in our own words; the section is Stewart's (*Calculus: Early
Transcendentals*, 8th ed.). Example numbers are left out on purpose: editions renumber them, and we did not check them
against a copy, so where we recall an example as Stewart's own, only the problem is the same, not the wording.

- **H, helps**: the operation gives a reason the textbook only states, or turns a trick into a routine (marked *reason* or
  *routine*).
- **S, same**: the same work in other clothes.
- **N, doesn't help**: the operation has nothing to add; the textbook's method stands.

The last column points to a published alternative curriculum that already treats the example the way the operation's column
does (see [Existing alternatives](#existing-alternatives-to-the-standard-curriculum)). A dash means none we know of.

## The side by side

### 2 Limits and derivatives

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E01 | 2.2 | lim x→1 (x − 1)/(x² − 1) | factor, cancel: 1/2 | put x = 1 + ε; both sit on the wall to depth 1; strip ε: 1/2 | S | Keisler |
| E02 | 2.2 | lim t→0 (√(t² + 9) − 3)/t² | multiply by the conjugate: 1/6 | one jet pass: √(9 + ε²) = 3 + ε²/6, so 1/6 | H routine | AD |
| E03 | 2.3 | lim x→0 x² sin(1/x) | squeeze: \|·\| ≤ x² → 0 | no jet at 0 (1/x divides on the wall) | N | – |
| E04 | 2.6 | lim x→∞ (3x² − x − 2)/(5x² + 4x + 1) | divide by x²: 3/5 | put x = 1/u, clear u², read at u = 0: 3/5 (the same move) | S | Keisler |
| E05 | 2.7 | f(x) = x² − 8x + 9, f′(a) from the definition | expand, cancel h, let h → 0: 2a − 8 | at step k the quotient is exactly 2a − 8 + k; the k is the corner; drop it (figure 2) | H reason | Thompson, GKP |
| E06 | 2.8 | f(x) = √x from the definition | rationalise: 1/(2√x) | the step-k quotient is 1/(√(a + k) + √a), the same rationalising | S | – |

![The derivative from the definition: the quotient is a line in k](figures/2-definition-corner.png)

*Figure 2. E05. A: secant lines over steps k = 2.5 and 1.2, and the tangent. B: the exact quotient 2a − 8 + k is a
straight line in the step; the shaded strip is the corner, and the derivative is the line's value at k = 0. A student
can see the answer before any limit is taken.*

### 3 Differentiation rules

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E07 | 3.1 | d/dx xⁿ | binomial expansion, limit | at step k, x³ gives 3a² + 3ak + k²: every term past the first is a corner. Falling powers x(x − k)(x − 2k) have no corner: D x⁽ⁿ⁾ = n x⁽ⁿ⁻¹⁾ exactly at every k | H reason | GKP |
| E08 | 3.1 | the function equal to its own rate | define e by lim (eʰ − 1)/h = 1 | at step k it compounds: samples (1 + k)ⁱ; shrink k and (1 + k)^(1/k) → e. Compound interest is the hook | H reason | – |
| E09 | 3.2 | d/dx (x eˣ) | product rule | Δ(fg) = fΔg + gΔf + ΔfΔg exactly; the last term is the operation's corner, gone at k = 0 | H reason | Thompson, Keisler |
| E10 | 3.2 | y = (x² + x − 2)/(x³ + 6), y′(1) | quotient rule: 3/7 | divide jets: 3/7. Over one step, 1/g's rate is the operation's inverse −r/(1 + kr) of g's | S | AD |
| E11 | 3.3 | lim θ→0 sin θ/θ | area squeeze: cos θ ≤ sin θ/θ ≤ 1 | the jet of sin already assumes sin′ = cos, which is what this limit proves: circular | N | – |
| E12 | 3.4 | F(x) = √(x² + 1) | chain rule: x/√(x² + 1) | the tangent lines y = mx + b of the inner and outer functions compose, and slopes multiply: 2/√5 at x = 2 | H reason | Keisler, AD |
| E13 | 3.5 | tangent to x² + y² = 25 at (3, 4) | implicit differentiation: −3/4 | x = 3 + ε, y = 4 + sε; make the ε rung 0: s = −3/4 | S | Bell |
| E14 | 3.6 | y = x^¾ √(x² + 1)/(3x + 2)⁵ | take logs, differentiate | relative rates add: ¾ + ½ − 3 = −7/4 at x = 1. That is the operation at k = 0; at step k they compose by r + s + krs | H reason | – |
| E15 | 3.9 | 10 ft ladder, bottom out at 1 ft/s, 6 ft from the wall | differentiate x² + y² = 100 in t: 3/4 ft/s down | x = 6 + ε, y = 8 + sε: s = −3/4 | S | – |
| E16 | 3.10 | √(x + 3) near 1; √3.98, √4.05 | tangent line: 1.995, 2.0125 | the order-1 jet is the tangent line y = mx + b: same numbers | S | – |

### 4 Applications of differentiation

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E17 | 4.1 | extremes of x³ − 3x² + 1 on [−½, 4] | closed interval method: max 17, min −3 | the jet confirms f′(0) = f′(2) = 0; finding where f′ = 0 is algebra | N | – |
| E18 | 4.2 | mean value theorem for x³ − x on [0, 2] | c = 2/√3 | existence is not the operation's business. (Stepped, the step rates average exactly to 3, and some are above, some below) | N | GKP |
| E19 | 4.4 | lim x→0 (tan x − x)/x³ | L'Hôpital three times: 1/3 | one pass: tan x − x = x³/3 + ⋯ and x³ both sit on the wall to depth 3; divide: 1/3 (figure 3) | H routine | AD |
| E20 | 4.4 | lim x→∞ eˣ/x² | L'Hôpital twice: ∞ | with x = 1/u, e^(1/u) has no jet at u = 0 | N | – |
| E21 | 4.7 | 2400 ft of fence, a river on one side; most area | A = x(2400 − 2x), A′ = 0: x = 600, 720 000 ft² | the jet gives A′(600) = 0 and A″ = −4; solving A′ = 0 is the same | S | – |
| E22 | 4.8 | Newton's method, x³ − 2x − 5 = 0 from 2 | xₙ₊₁ = xₙ − f/f′: 2.0945514815 | each step goes to the zero of the order-1 jet (the tangent line); the jet supplies f and f′ together | S | AD |
| E23 | 4.9 | a = 6t + 4, v(0) = −6, s(0) = 9 | antidifferentiate twice | sum back twice: t³ + 2t² − 6t + 9 | S | – |

![One jet pass versus three rounds of L'Hôpital](figures/3-one-pass-limit.png)

*Figure 3. E19. A: the jet of tan x − x and of x³; both are 0 for three rungs, and the answer is the ratio of the first
rungs that aren't. B: the textbook's three rounds, each needing a new derivative.*

### 5–6 Integrals and their uses

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E24 | 5.1 | area under x² on [0, 1] by right sums | Σi² = n(n + 1)(2n + 1)/6, then n → ∞: 1/3 | x² = x(x − k) + kx in falling powers, and the sum back at step k = 1/n is exact: Rₙ = 1/3 + k/2 + k²/6. The overshoot is all corner (figure 5) | H routine | GKP |
| E25 | 5.3 | d/dx ∫₀ˣ √(1 + t²) dt | FTC part 1 | D(S(a)) = a exactly, at every step: the sum and the difference telescope | H reason | GKP, Keisler |
| E26 | 5.5 | ∫ x³ cos(x⁴ + 2) dx | u = x⁴ + 2: ¼ sin(x⁴ + 2) | the jet gives the number on [0, 1], (sin 3 − sin 2)/4, but not the antiderivative | N | – |
| E27 | 6.2 | volume of a ball of radius r by slices | π∫(r² − x²)dx = 4πr³/3 | the same integral, summed back exactly | S | – |

![Riemann sums are exact sums back at step k](figures/5-riemann-exact.png)

*Figure 5. E24. A: the right sum with five strips is exactly 11/25. B: its overshoot over 1/3 for many n lies on
k/2 + k²/6, the corners, which vanish at k = 0.*

### 7 Techniques of integration

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E28 | 7.1 | ∫ x sin x dx | by parts: sin x − x cos x | by parts is the product rule backwards; at a step it keeps a corner (summation by parts, checked exactly). Picking u and dv is still the person's. The jet checks the answer in one pass | S | GKP |
| E29 | 7.3 | ∫ √(9 − x²)/x² dx | x = 3 sin θ: −√(9 − x²)/x − arcsin(x/3) | can't find it; checks it in one pass | N | – |
| E30 | 7.4 | ∫ (x² + 2x − 1)/(2x³ + 3x² − 2x) dx | partial fractions: ½ln x + ⅒ln(2x − 1) − ⅒ln(x + 2) | can't find it; checks it in one pass | N | – |
| E31 | 7.7 | ∫₁² dx/x with n = 5 | trapezoid 0.695635, midpoint 0.691908 | the same sums, exactly; and the trapezoid rule on y′ = λy is the operation's symmetric step (1 + kλ/2)/(1 − kλ/2), the reversible one of 7.2.9 | H reason | – |
| E32 | 7.8 | ∫₁^∞ dx/x² | limit of 1 − 1/b: 1 | the jet gives 1 − 1/b for each b; b → ∞ is analysis | N | – |

### 9 Differential equations

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E33 | 9.2 | Euler's method, y′ = x + y, y(0) = 1, h = 0.1 | three steps: y(0.3) ≈ 1.362 | each step is the line y → (1 + h)y + hx; three lines composed give 1.362 exactly, the same as the solver at k = h. Euler's method is the operation | H reason | Blanchard–Devaney–Hall |
| E34 | 9.3 | dy/dx = x²/y², y(0) = 2 | separate: y = (x³ + 8)^⅓ | one solve gives the rungs 2, 0, 0, 1/12, 0, 0, −1/288 with no separating; the closed form still needs it | S | AD |
| E35 | 9.4 | logistic, r = 0.08, K = 1000, P(0) = 100 | partial fractions: P(40) ≈ 731.6 | in u = 1/P it is a line: u′ = −ru + r/K, and one exact step is u → u/m + (1 − 1/m)/K (figure 4) | H routine | – |
| E36 | 9.5 | y′ + 3x²y = 6x² | integrating factor: y = 2 + Ce^(−x³) | every answer is a line in the start, y = m·y₀ + b with m = e^(−x³); the integrating factor builds m. Checked exactly: the jets for y₀ = 1, 2, 3 are evenly spaced | H reason | – |

![The logistic and a linear equation: answers that are lines](figures/4-ode-answers-are-lines.png)

*Figure 4. E35 and E36. A: the logistic curve, with one exact step per year. B: the same points in u = 1/P lie on a
straight line against e^(−rt). C: the linear equation's answers for five starting values; at every x they are an
affine function of y₀.*

### 11 Series

| # | § | Problem | Textbook | With the operation | | Also in |
|---|---|---|---|---|---|---|
| E37 | 11.2 | Σ 5(−2/3)ⁿ⁻¹ | a/(1 − r) = 3 | the partial sums walk along the line s → 5 − (2/3)s; the sum is its fixed point b/(1 − m) = 3 (figure 6) | H reason | – |
| E38 | 11.6 | does Σ n³/3ⁿ converge? | ratio test: → 1/3 < 1, yes | no part in a convergence test | N | – |
| E39 | 11.10 | eˣ sin x to x⁵ | multiply series: x + x² + x³/3 − x⁵/30 | multiply jets: the same | S | AD |

![A geometric series is the fixed point of a line](figures/6-geometric-fixed-point.png)

*Figure 6. E37. The partial sums of the geometric series as a cobweb on the line s → 5 − (2/3)s. The sum is where the
line meets s = s.*

## The steps, including the misses

**Choosing the examples.** The brief was Stewart's worked examples in order, by chapter. We took a few from each of
chapters 2 to 7, 9 and 11, picking the examples a first-year course actually spends time on and making sure each
chapter had a mix, so the count isn't tilted toward the operation by the choice. Chapters 1 (functions), 8 (further
applications) and 10 (parametric and polar) are left out; 10 would add little beyond chapter 3, and chapter 1 is
pre-calculus.

**The first pass was too generous.** On the first marking, linear approximation (E16) and Newton's method (E22) were
marked as helps, because the order-1 jet *is* the line y = mx + b, the repo's own picture. On a second reading that is
a nice link, not help: the student does exactly the same arithmetic either way. Both went to S. The rule we settled on:
H only if the operation gives a reason the textbook asserts, or replaces a trick with a routine.

**A circular one (E11).** sin θ/θ → 1 looked like a jet limit at first. It isn't: the jet of sin is built from
sin′ = cos, and sin′ = cos is what this limit is used to prove. The textbook's area squeeze stays.

**A miss in the checks (E32).** The first run of the improper-integral check failed: the jet integrator took pieces
three units wide near x = 1, where 1/x² has its pole one unit away, and the Taylor jets on each piece diverged. With
pieces a quarter wide it passes. That is the same lesson as the wall: a jet only reaches as far as the nearest place
the function breaks.

**One that turned out better than expected (E35).** The logistic equation looked like an S row (the jet solver gives
its series, the textbook gives the closed form). Then 1/P turned it into a straight line, and the exact one-year step
(the Beverton–Holt map) into the line u → u/m + (1 − 1/m)/K. The substitution is known (it is the Bernoulli-equation
substitution), so this is a reframing, but it is the operation's own move: find the
coordinate in which the step is y = mx + b.

**The pattern across the 39.** Read down the verdict map: chapter 3 is mostly blue, chapter 7 mostly orange. The operation
is a statement about one step followed by another. Where the textbook's topic is composing steps (the rules of
differentiation, Euler's method, linear equations, sums), the operation explains it. Where the topic is finding a closed form
or proving something exists, it has nothing to say.

## Existing alternatives to the standard curriculum

The maintainer expects alternative approaches to the standard curriculum. They exist, and each one already covers some rows
above the way the operation's column does. This page points to them; it doesn't replace them.

- **Thompson, *Calculus Made Easy* (1910).** Draws the product rule as a growing rectangle and throws away the small
  corner as "of the second order of smallness" (the chapter on sums, differences, products and quotients). That is
  E05 and E09 exactly, a century early.
- **Keisler, *Elementary Calculus: An Infinitesimal Approach* (1976; free online edition 2nd ed.).** Limits replaced by
  infinitesimals and the standard part, on Robinson's nonstandard analysis. Covers E01, E04, E09, E12, E25 in the
  infinitesimal style: our k = 0.
- **Bell, *A Primer of Infinitesimal Analysis* (1998).** Nilsquare infinitesimals, ε² = 0: the order-1 jet at k = 0.
  Implicit differentiation (E13) is a one-line computation there.
- **Dual numbers and automatic differentiation.** Clifford's dual numbers (1873); forward-mode automatic
  differentiation (Wengert 1964; Griewank and Walther, *Evaluating Derivatives*, 2008). Every "one jet pass" in the
  table (E02, E10, E12, E19, E22, E34, E39) is forward-mode AD. Not a curriculum, but taught in numerical courses.
- **Finite (discrete) calculus.** Boole, *A Treatise on the Calculus of Finite Differences* (1860); Graham, Knuth and
  Patashnik, *Concrete Mathematics* (2nd ed. 1994), §2.6, with falling powers, the exact power rule and summation by
  parts. That is our k > 0, and covers E05, E07, E18, E24, E25, E28.
- **Blanchard, Devaney and Hall, *Differential Equations*.** Euler's method and slope fields alongside formulas: E33.

What none of them does is slide one course between the finite view (GKP) and the infinitesimal view (Keisler, Bell)
with a single dial, and tie the corner, compounding and the stability wall together. That thread is all that is ours.

## What this means

- **For the teachers' note:** the operation earns a place as the reason behind the rules of differentiation and behind
  stepping methods for differential equations. It should not be sold as a faster way to do integrals or limits at
  infinity: on those it is no help, and a class would notice.
- **For the theory:** the misses bound the operation in a useful way. It is a law of composition. Anything that needs
  existence (MVT, convergence), the behaviour at infinity, or a clever change of variable lies outside it, unless the
  change of variable is one that turns the step into a line (E35, E36), which is the operation's own move.

## What's open

- **More examples.** 39 is a run, not the whole book. Chapters 10 (parametric and polar: is a polar curve's slope a
  composition of two lines?), 14 (partial derivatives: one dial per direction, as asked on 7.2.9) and 15 (multiple
  integrals: the Gaussian's polar move) are the natural next ones.
- **Example numbers.** Checking each row against a copy of the 8th edition and adding the example numbers.
- **Exercises and a class.** Nothing here has been tried with students.
- **A second textbook.** Running the same comparison on a book with a different order (Spivak, or Apostol) would show
  whether the 15/14/10 split depends on Stewart's choices.

## Assumptions

- The examples are restated in our own words from the standard examples of each Stewart section (8th ed., Early
  Transcendentals); example numbers were not checked against a copy.
- The verdicts (H, S, N) are judgements, made by the rule above (H only for a reason the textbook asserts or a trick
  replaced by a routine). The checks test the answers, not the verdicts.
- The operation's side uses the jet toolkit of 7.2.9 and its assumptions: jets are polynomials in Newton's form; the
  elementary functions at k = 0 assume the function is smooth at the jet's point (and positive there for log and sqrt);
  `integrate` assumes smoothness on each piece and pieces shorter than the distance to the nearest singularity.
- Exact rational checks: E01, E04, E05, E07, E08, E09 (corner), E10, E13, E15, E17, E18, E19, E21, E23, E24, E25, E27,
  E28 (summation by parts), E31, E33, E34, E35 (the 1/P line), E36, E37, E38, E39. Numerical (floats, stated
  tolerance): E02, E06, E09 (2e), E12, E14, E16, E22, E26, E28 to E30 (antiderivative checks), E32, E35 (P(40)).
- E03, E11 and E20 check the textbook's answer and that the jet has no value there (a division on the wall); they test
  the bound, not a law-side answer.

## Known vs new

| Claim | Status | Sources |
|---|---|---|
| Every worked example's answer | known | Stewart, *Calculus*, the sections named |
| 0/0 limits by Taylor jets; forward-mode AD | known | Clifford 1873; Wengert 1964; Griewank and Walther 2008 |
| Product rule with the corner discarded | known | Thompson 1910 |
| Infinitesimal calculus without limits | known | Keisler 1976; Bell 1998 |
| Falling powers, exact discrete power rule, exact Riemann sums, summation by parts | known | Boole 1860; Graham, Knuth and Patashnik 1994, §2.6 |
| Trapezoid rule on y′ = λy has slope (1 + z/2)/(1 − z/2) | known | the trapezoidal rule's stability function; Dahlquist 1963 |
| Logistic is linear in 1/P; Beverton–Holt is its exact discretisation | known | Bernoulli's substitution; Beverton and Holt 1957 |
| A linear first-order equation's solution map is affine in the start | known | superposition |
| A geometric series is the fixed point of an affine map | known | standard |
| The 15 / 14 / 10 count on this run, and the pattern (helps with composition, not with existence, infinity or closed forms) | new as a comparison | our judgement on this run; no theorem |

## Sources

- J. Stewart, *Calculus: Early Transcendentals*, 8th ed., Cengage 2016 (sections cited in the tables; problems restated in our words).
- S. P. Thompson, *Calculus Made Easy*, Macmillan 1910.
- H. J. Keisler, *Elementary Calculus: An Infinitesimal Approach*, Prindle, Weber and Schmidt 1976 (2nd ed. 1986, free online edition).
- J. L. Bell, *A Primer of Infinitesimal Analysis*, Cambridge 1998 (2nd ed. 2008).
- W. K. Clifford, "Preliminary sketch of biquaternions", Proc. London Math. Soc. 4 (1873).
- R. E. Wengert, "A simple automatic derivative evaluation program", Comm. ACM 7 (1964).
- A. Griewank and A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM 2008.
- G. Boole, *A Treatise on the Calculus of Finite Differences*, Macmillan 1860.
- R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley 1994.
- P. Blanchard, R. L. Devaney and G. R. Hall, *Differential Equations*, Brooks/Cole.
- R. J. H. Beverton and S. J. Holt, *On the Dynamics of Exploited Fish Populations*, HMSO 1957.
- G. Dahlquist, "A special stability problem for linear multistep methods", BIT 3 (1963).

## Files

- [`sbs.py`](sbs.py): the operation's side, one function per example (E01 to E39), on [`jets.py`](../7_2_9__jet-solver/jets.py).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): one check per example, the textbook's answer
  against the operation's, with the verdict tally.
- [`figures.py`](figures.py) → `figures/1` to `figures/6`.
- [docs/TEACHING-NOTE.md](../../../docs/TEACHING-NOTE.md): the draft teachers' note this page extends.
