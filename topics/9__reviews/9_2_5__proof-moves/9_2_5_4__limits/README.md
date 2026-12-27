# Limits in moves: a number as shrinking brackets of fractions (Dec 12, 2026)

**Tree [9.2.5.4-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_4__Limits.lean`

## What this is

How the Root Composition Language takes a limit, without real numbers underneath. Started Dec 12, 2026.
A number the fractions can't hit exactly is given by its brackets, and two candidate moves carry a
bound from every bracket to the number. First use: e. Status: working. Parent: [9.2.5 Proof moves](../README.md).
Lean: [`Lean_9_2_5_4__Limits.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4__Limits.lean), core Lean only, no `sorry`. The gap it fills is listed on
[docs/LEE-YANG-BOUNDS.md](../../../../docs/LEE-YANG-BOUNDS.md).

![e as brackets: lower cuts climb, upper cuts come down, the gap falls like 1/(N!·N)](figures/brackets.png)

## The picture

Picture e on the number line. At step 1 you only know it is between 2 and 3. At step 2, between 2.5 and 2.75. Each
step gives a lower fraction that only climbs and an upper fraction that only comes down, and the gap between them
shrinks as far as you like (left). e is the one place every bracket covers. Nothing infinite is stored: at any step
it is just two fractions, in keeping with the finite, rational core whose real models are its limit. The staircase
(1 + 1/n)ⁿ climbs underneath every upper cut, so it is under e too (grey squares). The gap falls like 1/(N!·N)
(right), so by step 10 the bracket pins e to seven places.

## Why our own limits and not Mathlib's

Question (Dec 12, 2026): Mathlib probably has limits, but would a derivation of our own be more efficient, and do
Mathlib's limits rely on real numbers? Mathlib does have them, and they do rely on the reals:
`Filter.Tendsto` lives on topological spaces and Mathlib's real numbers are themselves built as Cauchy sequences of
fractions. This page goes the other way, for three reasons:

- **It keeps the core finite and rational.** A bracket is two fractions at every step; nothing here assumes the real
  line. The reals only come in as the model: every bracket names one real number (nested intervals), and that reading
  is where the reals meet the language. It is stated, not proved, here, because core Lean has no reals.
- **The bounds are shorter.** The two moves are one line each, because the order is defined by cuts. Through
  Mathlib a bound on a limit goes through filters (`le_of_tendsto'` with `Filter.Eventually`), which is longer to
  read for the bound proofs Lee–Yang needs.
- **It runs in this library.** The core library is core Lean only, so Mathlib's limits would mean the Mathlib build
  on the Mac for every bound.

**What it costs.** Everything Mathlib already has for the reals has to be built again as brackets: adding and
multiplying numbers, exp, log and cos at a fraction, and integrals and Gamma. Each is a bracket construction plus a
proof that its gap shrinks. If that grows too large for a piece (Gamma and integrals are the likely ones), the fallback
is to prove that piece in Mathlib on the Mac and keep the bracket version as its statement over fractions.

## How it is built

- **A number is its brackets** (`Bracket`): lower cuts lo n that only climb, upper cuts hi n that only come down,
  lo n ≤ hi n, and for every ε > 0 a step where hi n − lo n ≤ ε. A fraction q is the number whose cuts are all q
  (`ofRat`).
- **Order** (`Bracket.Le`): x ≤ y when every lower cut of x sits under the upper cut of y. `le_trans` is the one
  theorem that uses the narrowing (if x stood above z by a gap g, look at a step where y's bracket is narrower than g),
  and it is what makes this an order on numbers rather than on lists of cuts.

## The moves (candidates)

| Move | Interface | Familiar name |
|---|---|---|
| **yield upper bound of limit by every lower bracket end** | takes a number x and a fraction q with x.lo n ≤ q for every n; returns x ≤ q | a limit keeps a bound every term keeps (Mathlib `le_of_tendsto'`, `ciSup_le`) |
| **yield lower bound of limit by every upper bracket end** | takes a number x and a fraction q with q ≤ x.hi n for every n; returns q ≤ x | a limit keeps a floor every term keeps (Mathlib `ge_of_tendsto'`, `le_ciInf`) |

Each is one line, and that is the point: once a number is its brackets, a bound on every cut is a bound on the
number. This is the step the bounds round was missing ("every finite cut" to "the function"). They are the same
action in opposite directions, kept as two moves like **yield squared norm of sum at most square of summed norm bounds** and **yield floor by reverse
triangle**. Mathlib's versions live on its real numbers; these work on brackets of fractions in core Lean, so they are
not copies under the move set 2.0 rule.

## First use: e

The brackets are the ones page [0.3.1](../../../0__trunk/0_3_1__e/) already proved: s N = 1/0! + … + 1/N! climbs,
u N = s N + 1/(N!·N) comes down, and every staircase sits under every u N. Here they become a number, `e`, and:

| Result | How | Lean |
|---|---|---|
| e ≤ 3 | yield upper bound of limit by every lower bracket end, from s N < 3 | `e_le_three` |
| (1 + 1/n)ⁿ ≤ e for every n ≥ 1 | yield lower bound of limit by every upper bracket end, from the staircase under every u N | `stair_le_e` |
| 2.7182818 ≤ e ≤ 2.7182819 | one move each way, plus a kernel check of s 10 and u 10 | `e_seven_places` |

Page 0.3.1 said: "core Lean has no real numbers or limits. The last step, 'so the staircase and the sums close on one
number, e', is the completeness of the real line." With brackets that last step is a definition plus `le_trans`, and
the facts about e are stated about the number itself.

## What comes next

- **exp, log and cos at a fraction: done Dec 12, 2026** on [9.2.5.4.1](9_2_5_4_1__exp-log-cos/README.md). exp and
  cos at every fraction, log(1 + x) for 0 ≤ x ≤ 1, with 1 + x ≤ eˣ and log(1 + x) ≤ x, all by the two moves above.
- **Adding and multiplying numbers: done Dec 12, 2026** on [9.2.5.4.2](9_2_5_4_2__arithmetic/README.md).
- **Equality of numbers: done Dec 12, 2026** on [9.2.5.4.3](9_2_5_4_3__equality/README.md).
- **The series product: done Dec 12, 2026** on [9.2.5.4.4](9_2_5_4_4__series-product/README.md): exp (a + b) = exp a · exp b and exp x · exp (−x) = 1.
- **sin, and cos² + sin² = 1: done Dec 12, 2026** on [9.2.5.4.5](9_2_5_4_5__sin/README.md).
- **log for every fraction y > 0: done Dec 12, 2026** on [9.2.5.4.6](9_2_5_4_6__log/README.md), one series past 2 and below 1.
- **π as a number: done Dec 12, 2026** on [9.2.5.4.7](9_2_5_4_7__pi/README.md): the Machin brackets of page 0.3.2 close.
- **i: done Dec 12, 2026** on [9.2.5.4.8](9_2_5_4_8__i/README.md): the quarter turn that steps cos's and sin's sign patterns is i, and e^(it) = cos t + i sin t on brackets.
- **Angle addition: done Dec 13, 2026** on [9.2.5.4.9](9_2_5_4_9__angle-addition/README.md): step 1 of 4 toward cos (π/2) = 0.
- **cos and sin of a number: done Dec 13, 2026** on [9.2.5.4.10](9_2_5_4_10__cos-of-a-number/README.md): step 2 of 4 toward cos (π/2) = 0. cos X and sin X for any number X, with cos² + sin² = 1 and angle addition for numbers.
- **Gregory's sum is the angle of 1 + ix: done Dec 13, 2026** on [9.2.5.4.11](9_2_5_4_11__arctan-angle/README.md): step 3 of 4 toward cos (π/2) = 0. For 0 ≤ x ≤ 1/5, cos and sin of twice Gregory's sum are (1 − x²)/(1 + x²) and 2x/(1 + x²), by short steps and angle addition.
- **cos (π/2) = 0: done Dec 13, 2026** on [9.2.5.4.12](9_2_5_4_12__cos-half-pi/README.md): step 4 of 4. cos (π/2) = 0, sin (π/2) = 1, cos π = −1 and sin π = 0 for the number π: π is the turning point of cos.
- **Euler's identity: done Dec 13, 2026** on [9.2.5.4.13](9_2_5_4_13__euler-identity/README.md): e^(iπ) + 1 = 0 at the number π. exp's series at i·s, for s near π and taken far enough, is within any ε of −1.
- **The integral: step 1 of 5 done Dec 13, 2026** on [9.2.5.4.14](9_2_5_4_14__integral/README.md): the area under a curve with a slope bound, by left sums over halving boxes; candidate move yield area equal by antiderivative; area under x and x² from 0 to 1 is 1/2 and 1/3. Next: the rules, curves whose values are numbers, out to infinity, Gamma.
- **The rules of the integral: step 2 of 5 done Dec 13, 2026** on [9.2.5.4.15](9_2_5_4_15__integral-rules/README.md): areas add, scale, keep order and split at any point (four candidate moves); the split uses one grid with an edge at the split point.
- **Curves whose values are numbers: step 3 of 5 done Dec 13, 2026** on [9.2.5.4.16](9_2_5_4_16__number-curves/README.md): a run of fraction curves with one slope bound and a halving gap; its area by antiderivatives (candidate move **yield area of number curve equal by antiderivatives**); first check ∫₀^X e^(−t) dt = 1 − e^(−X).
- **Out to infinity: step 4 of 5 done Dec 13, 2026** on [9.2.5.4.17](9_2_5_4_17__to-infinity/README.md): areas out to farther ends that settle within a shrinking tail; the area out to infinity as a number (candidate move **yield area to infinity equal by tail bound**); first check ∫₀^∞ e^(−t) dt = 1.
- **Gamma at whole numbers: step 5 of 5 done Dec 13, 2026** on [9.2.5.4.18](9_2_5_4_18__gamma/README.md): the product rule on number curves (candidate move **yield close antiderivative of product**, integration by parts read backwards); Γ(n + 1) = n! and Γ(n + 2) = (n + 1) Γ(n + 1). Fractional s is open (it needs t^s and the blow-up at 0).
- **Rules for number curves: step 1 of 4 toward Γ at fractions, done Dec 13, 2026** on [9.2.5.4.19](9_2_5_4_19__number-curve-rules/README.md): split at a point, add, scale and order for areas under number curves (four candidate moves). Road: Γ(p/q) = q ∫₀^∞ u^(p−1) e^(−u^q) du, whole powers only.
- **The chain rule: step 2 of 4 toward Γ at fractions, done Dec 13, 2026** on [9.2.5.4.20](9_2_5_4_20__chain-rule/README.md): candidate move **yield close antiderivative along rising curve**; e^(−u^q) as a number curve; ∫₀^X q u^(q−1) e^(−u^q) du = 1 − e^(−X^q).
- **Γ at fractions: step 3 of 4, done Dec 13, 2026** on [9.2.5.4.21](9_2_5_4_21__gamma-at-fractions/README.md): Γ(p/q) = q ∫₀^∞ u^(p−1) e^(−u^q) du as a number for every fraction; check q = 1 gives n!.
- **Γ(s + 1) = s · Γ(s): step 4 of 4, done Dec 13, 2026** on [9.2.5.4.22](9_2_5_4_22__gamma-step/README.md): by parts at every fraction, out to infinity; new candidate move yield area to infinity equal by shrinking bound.
- **Γ(kp/kq) = Γ(p/q), done Dec 13, 2026** on [9.2.5.4.23](9_2_5_4_23__gamma-same-fraction/README.md): Gamma depends only on the fraction, so Γ(2/4) = Γ(1/2); new candidate move yield area equal scaled area by scaled antiderivative rises.
- **Powers t^(p/q), done Dec 13, 2026** on [9.2.5.4.24](9_2_5_4_24__fraction-powers/README.md): q-th roots by halving, power rules at fractions; new candidate move yield equal nonnegative numbers by equal positive powers.
- **Negative powers t^(−p/q), done Dec 14, 2026** on [9.2.5.4.25](9_2_5_4_25__negative-powers/README.md): one over a number, and the rules for negative powers.
- **Box areas, done Dec 14, 2026** on [9.2.5.4.26](9_2_5_4_26__box-areas/README.md): the area under heights that are numbers, from floor and ceiling boxes; rising times falling always has one.
- **Number curves and box areas agree, done Dec 14, 2026** on [9.2.5.4.27](9_2_5_4_27__curve-boxes/README.md): a curve's area sits between any floor and ceiling box sums of its values.
- **Γ's t-form on [α, β], done Dec 14, 2026** on [9.2.5.4.28](9_2_5_4_28__gamma-t-form/README.md): substituting t = u^q, the t-area is q times the u-area.
- **Γ's t-form out to infinity, done Dec 14, 2026** on [9.2.5.4.29](9_2_5_4_29__gamma-t-form-to-infinity/README.md): the blow-up near t = 0 bounded, and Γ(s) = ∫₀^∞ t^(s−1) e^(−t) dt at every fraction s.
- **e and t to the power of a number, done Dec 14, 2026** on [9.2.5.4.30](9_2_5_4_30__power-of-a-number/README.md): e^X for any number X, and t^s = e^(s·log t) for any number s, with t^0 = 1 and t^(s + r) = t^s·t^r. Next: e^(log t) = t, then Γ's integral for any s.
- **log as the area under 1/x, done Dec 14, 2026** on [9.2.5.4.31](9_2_5_4_31__area-log/README.md): the area under 1/x from a to b equals log b − log a, so the area log and the series log are one log; scaling the x-axis keeps the area, which gives log(xy) = log x + log y. This is the geometric route, which the project prefers. Next: e^(log t) = t.
- **e^(log t) = t, done Dec 14, 2026** on [9.2.5.4.32](9_2_5_4_32__exp-of-log/README.md): the area under 1/x sits between an inner and an outer box, e sits above its tangent line, and a telescope along [1, t] closes e^(log t) onto t for every fraction t > 0, so t^1 = t. Next: Γ's integral for any s.
- **Γ(s) for every number s, done Dec 14, 2026** on [9.2.5.4.33](9_2_5_4_33__gamma-of-number/README.md): the height is t^s (rising) times e^(−t)/t (falling), one shape for every s with no split at s = 1; halving shells near 0 and unit pieces far out telescope, so the area out to both ends settles. It does not depend on σ, and Γ(1) = 1. Candidate moves yield area over joined intervals equal sum of areas and yield rising falling area at most corner box (in move review round 2 the first merged into the split-at-point move and the second became the field `RisingFalling.height_at_most_corner`). Next: Γ(s + 1) = s·Γ(s) for every s.
- **Γ(s + 1) = s·Γ(s) for every number s, done Dec 14, 2026** on [9.2.5.4.34](9_2_5_4_34__gamma-step-of-number/README.md): the region under the curve (t^s, e^(−t)) cut across gives Γ(s + 1), cut down gives s·Γ(s); on each piece the two cuts differ by a thin strip, the strips stack into one box that shrinks to 0, and the corners vanish at both ends. Candidate moves yield successive cross product sum at most twice end product and yield power times exp area by parts (generalized in move review round 2 to yield area by parts, for any rising curve times any falling curve).
- **Angle area = Gregory's sum, done Dec 14, 2026** on [9.2.5.4.35](9_2_5_4_35__angle-area/README.md): the area under 1/(1 + s²) from 0 to x, for 0 ≤ x ≤ 1, is squeezed between the areas under Gregory's polynomials 1 − s² + s⁴ − …, which are Gregory's partial sums. Step 1 of 5 toward Γ(1/2)² = π.
- **Area by substitution and π/4, done Dec 14, 2026** on [9.2.5.4.36](9_2_5_4_36__area-by-substitution/README.md): candidate move yield equal area by substitution (bend the line by g; the area under f over the bent pieces is the area under f(g u)·g'(u)); turning the slope by c keeps the angle area exactly; three turns give A(1) + A(1/239) = 4·A(1/5), so the area under 1/(1 + s²) from 0 to 1 is π/4. Step 2 of 5 toward Γ(1/2)² = π.
- **Half the square, done Dec 14, 2026** on [9.2.5.4.37](9_2_5_4_37__half-square/README.md): candidate move yield area of rising falling equal by antiderivative (a rule Φ whose rises sit between the corner boxes is the area); the area under A(x)·e^(−x²) from 0 to R is A(R)²/2, with A the bell's area, and each row along y = x·s has area e^(−x²)·A(x). Step 3 of 5 toward Γ(1/2)² = π.
- **Swap the order, done Dec 14, 2026** on [9.2.5.4.38](9_2_5_4_38__swap-order/README.md): candidate moves yield equal iterated areas by swapping order (one grid of cells added by rows or by columns gives the same area) and yield area of box heights monotone in heights; the wedge 0 ≤ y ≤ x ≤ R added both ways gives (1 − e^(−R²))·π/4 ≤ A(R)² ≤ π/4. Step 4 of 5 toward Γ(1/2)² = π.
- **Γ(1/2)² = π, done Dec 14, 2026** on [9.2.5.4.39](9_2_5_4_39__gamma-half-square/README.md): candidate move yield square of area to infinity equal by shrinking bound (when the squares of the areas out to each end close in on Y, the square of the area to infinity is Y); the bell's area out to infinity squared is π/4, so Γ(1/2) · Γ(1/2) ≈ π. Step 5 of 5.
- **The root of a number and Γ(1/2) = √π, done Dec 14, 2026** on [9.2.5.4.40](9_2_5_4_40__root-of-number/README.md): the q-th root of any number X ≥ 0 from the fraction roots of its two bracket ends; its q-th power is X and it is the only such number ≥ 0, so Γ(1/2) = √π.
- **The Stirling step, done Dec 15, 2026** on [9.2.5.4.41](9_2_5_4_41__stirling-step/README.md): candidate move yield partial sum
  at most geometric series by termwise bound; (n + ½)·log(1 + 1/n) − 1 between 1/(3(2n + 1)²) and 1/(12n) − 1/(12(n + 1))
  for every n ≥ 1 (Robbins, 1955), the first rung of the bound ladder toward Lee–Yang.
- **Stirling's formula with remainder, done Dec 15, 2026** on [9.2.5.4.42](9_2_5_4_42__stirling-remainder/README.md): candidate
  the falls added up by yield aggregate bound by stepwise bound at dial 0; C + 1/(12n + 1) ≤ log n! − (n + ½)·log n + n ≤ C + 1/(12n)
  for every n ≥ 1, C the number the gaps settle on (rung 3 of the Lee–Yang bound ladder).
- **C = log √(2π) through Gamma, done Dec 15, 2026** on [9.2.5.4.43](9_2_5_4_43__stirling-constant/README.md) (the
  shared end: Wallis ratios pinning π give e^(2C) = 2π) and [9.2.5.4.44](9_2_5_4_44__half-gamma-steps/README.md):
  candidate move yield cross moment bound by completed square (bell recipe); the bell's moments, Γ at the half steps, and the squeeze
  at n = κ² pin π (rung 4 of the Lee–Yang bound ladder).
- **Wallis' integrals, done Dec 15, 2026** on [9.2.5.4.45](9_2_5_4_45__wallis-sine-powers/README.md): the reciprocal
  rule as a recipe of the chain rule move; the quarter circle walked by the half-angle slope gives the sine power areas as
  fraction curve areas, with I₀ = π/2, I₁ = 1 and the reduction. Kept beside the Gamma route as the source of its move;
  both routes are kept, each as the source of its own rules.
- **sinh(z)/z rises, done Dec 17, 2026** on [9.2.5.4.46](9_2_5_4_46__sinh-over-argument/README.md): candidate move
  yield power sum monotone in argument for nonnegative coefficients; y · sinh x ≤ x · sinh y for 0 ≤ x ≤ y, with sinh a
  bracket of fractions (rung 5 of the Lee–Yang bound ladder).
- **Γ with a rate, done Dec 17, 2026** on [9.2.5.4.47](9_2_5_4_47__gamma-with-rate/README.md): settings of yield
  equal area of scaled curve and scaled area (rising-falling and outward areas) and of yield equal area by substitution
  (linear map); the area under t^(s−1) e^(−ct) is c^(−s) Γ(s) (stage 6a of rung 6, Beta moments).
- **B(a, b) as a number, done Dec 17, 2026** on [9.2.5.4.48](9_2_5_4_48__beta-of-number/README.md): no new move;
  halving shells near 0 and doubling shells far out, through one shell builder shared with Γ (stage 6b of rung 6).
- **Rows equal columns for a rising-times-falling surface, done Dec 17, 2026** on [9.2.5.4.49](9_2_5_4_49__swap-rising-falling/README.md):
  a setting of yield equal iterated areas by swapping order for every such surface on a rectangle, with a
  two-direction telescope (stage 6c, part 1, of rung 6).
- **B(a, b)·Γ(a + b) = Γ(a)·Γ(b), done Dec 17, 2026** on [9.2.5.4.50](9_2_5_4_50__beta-times-gamma/README.md):
  rows of one surface are pieces of Γ(a), columns pieces of Γ(a + b), pinned between pieces and whole numbers and
  pushed out to the quarter-plane through products of shell steps (stage 6c, part 2, finishing rung 6).
- **Watson's lemma with its error, done Dec 17, 2026** on [9.2.5.4.51](9_2_5_4_51__watson-error/README.md):
  a curve held within K·t^(λ+N−1)·e^(−xt) of its first N power terms has its area out to infinity held within
  K·x^(−(λ+N))·Γ(λ+N) of their Γ sum, for every x above 0 (candidate **yield area to infinity within dominating
  area to infinity**; rung 7).
- **The far end's sum, done Dec 17, 2026** on [9.2.5.4.52](9_2_5_4_52__exp-tail/README.md): the area under e^(−t)
  from X out to infinity is e^(−X), for every fraction X ≥ 0 (settings only; the far ends' sums of rung 7).
- **Constructive reals, equal brackets glued into one number, done Dec 17, 2026** on [9.2.5.4.53](9_2_5_4_53__constructive-reals/README.md):
  the quotient of brackets by equality is a commutative ring with plain `=`, so the library's complex record works
  over numbers (groundwork for rungs 8 to 10). The one `bracket_ring` tactic now lives on page 9.2.5.4.3.
- **Complex numbers from the constructive reals, done Dec 20, 2026** on [9.2.5.4.54](9_2_5_4_54__complex-from-constructive-reals/README.md):
  constructive reals on the choice-free fractions, complex numbers as a commutative ring with inverses wherever the
  size is apart from zero, and the complex numbers as exactly the maps of the plane that keep a quarter turn; free
  of choice.
- **Falling, convex weights on a turning arrow, done Dec 27, 2026** on
  [9.2.5.4.55](9_2_5_4_55__falling-convex-weights/README.md): weigh the shadows of an arrow turned step by step by weights that
  bend up and fall to 0, and the total is never negative; the whole-step form of rung 12, over any commutative ring with a
  notion of not negative.
- **Falling, concave weights on a turning arrow, done Dec 27, 2026** on
  [9.2.5.4.56](9_2_5_4_56__falling-concave-weights/README.md): with weights that fall to 0 and bend down, the weighted total
  is zero only when the arrow has length 1. This is Pólya's theorem (1918) behind the Lee–Yang curves with a up to 1, in
  whole steps; the next item is the curve form.
- **The same for curves, done Dec 27, 2026**: e to a complex number and the bend of eˣ
  ([9.2.5.4.57](9_2_5_4_57__exp-of-complex/README.md)), the log of any positive number
  ([9.2.5.4.58](9_2_5_4_58__log-of-number/README.md)), the area under a falling weight times a wave
  ([9.2.5.4.59](9_2_5_4_59__weighted-area/README.md)), a falling, concave weight that starts above 0 and its cosine area with zeros only on the line
  ([9.2.5.4.60](9_2_5_4_60__cosine-area-off-the-line/README.md)), and (1 − xᵖ)ᵃ as such a weight for every p ≥ 1 and a from 0 to 1
  ([9.2.5.4.61](9_2_5_4_61__one-minus-power-weight/README.md)).
- **Integrals** as brackets of lower and upper sums, then Gamma. This is the larger piece.

## Assumptions

- Numbers are brackets with climbing lower cuts and falling upper cuts; a number given only by a sequence that wobbles
  must first be put in brackets.
- The order compares numbers, not bracket lists: two different brackets for e are equal as numbers (each ≤ the other).
- Nothing is checked only numerically; the seven places are kernel checks of two fractions.

## Known vs new

| Claim | Status |
|---|---|
| Nested intervals define a number; limits keep bounds | known (Bolzano, Cauchy, Weierstrass, Cantor; any analysis text) |
| e between Σ 1/k! and that plus 1/(N!·N) | known (page 0.3.1) |
| Brackets of fractions as the language's limit, with the two moves, in core Lean with no reals | reframing (ours) |

No new mathematics.

## Files

- [`figures.py`](figures.py) draws [`figures/brackets.png`](figures/brackets.png); its printout is in
  [`figures_output.txt`](figures_output.txt).
