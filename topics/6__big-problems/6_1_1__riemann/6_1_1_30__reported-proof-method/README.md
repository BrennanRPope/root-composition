# The reported Riemann proof's method, beside the operation

**Tree [6.1.1.30-S](../../../../docs/TREE.md)** · solid · 6 Big open problems › 6.1 Riemann hypothesis

> **Names:** "height" on this page is the height of a formal group at a prime, not the height s of a rung law;
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**Dec 2, 2026.** A working draft explaining a reported proof of the Riemann hypothesis is useful to the research for
its method. This page compares that method with Root Composition, and asks whether an elegant solution through the
theory might be worth pursuing. It is a comparison for the research, not a new attempt at the hypothesis, which the
repo already treats as proved by choice (docs/AXIOMS.md, section 4).

The paper: *The Alpöge–Claude proof of the Riemann hypothesis explained for the Riemann zeta function*, working
draft, 21 November 2026, at https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper.pdf . Its author
line names three AI models writing at the behest of Michael O. Rubinstein. By its own account it is unfinished: its
key inequality, (M), is quoted from a Lean development and not proved in the draft.

Checks: `checks.py` → `checks_output.txt`, **15 of 15 pass** (10 math, 5 polish). Figures: `figures.py`. Shared exact
series: `series.py`. No Lean file; every number here is exact rational arithmetic or sympy.

## The answer

**Not a lead, and I see no elegant route through the theory.** The proof touches the operation in exactly one
place, and there the two sit one rung apart on a ladder that the operation can't climb:

- **The touch.** The proof's engine (its step 3) is the formal group of an elliptic curve with complex
  multiplication. a ∘ₖ b = a + b + k·ab is a formal group too, the simplest one. So the comparison the main chat
  guessed at is right as far as it goes.
- **The gap.** Formal groups at a prime p come in heights. The operation is height 1 (or height infinite at k = 0,
  or when p divides k). The proof needs height 2, which the curve has at the primes p ≡ 3 mod 4, and only there do
  its derivatives pile up powers of p (figures 2 and 3).
- **Why no dial closes it.** Every associative polynomial rule x + y + (higher terms) is x + y + c·xy (G10, and a
  known theorem). So the operation is the whole family of polynomial one-variable formal groups, and none of them
  reaches height 2. The page [2.5](../../../2__shapes/2_5__number-theory-geometries/README.md) found the same ladder
  on Nov 29 (its check E3); this comparison shows that the proof's engine lives exactly on the rung beyond it.
- **The rest of the proof** (zeros to primes, theta series on lattices, the inequality (M), the √x balance) has no
  contact with the operation that I could find.

What we keep is a sharp bound: the operation's derivatives carry no information about primes beyond those dividing
k (G8, G9), so a Chebyshev-style argument of this kind can't run on it.

![The proof's six steps; step 3 in orange](figures/fig4-proof-pipeline.png)

*Figure 4. The proof's steps as the paper's Part I gives them. Orange: where the operation touches, as known math.
Grey: no contact found.*

## The journey

### Step 1. Getting the paper (a partial miss, kept)

The sandbox refused a direct download of the PDF, so I read it through a web reader. That reader returned Part I
(the paper's own plain-English overview, sections I.0 to the start of I.5) word for word, and only a machine summary
of the rest, which disagreed with the verbatim text in several places. So everything below rests on Part I. Parts II
and III (the detailed proofs and the quoted statements) were not read, and nothing here depends on them.

### Step 2. What the method is, in plain words

1. **Zeros to primes.** A zero off the critical line would make a smoothed count of prime powers, G(x), too big on
   long stretches [Y, Y^(3/2)]. So it is enough to show G(x) ≤ x^(1/2 + ε) there.
2. **Chebyshev's idea.** If a nonzero whole number is divisible by many primes, the logs of those primes add up to
   at most the log of the number. Build numbers that the primes you want to count must divide, bound their size, and
   you bound the count. Chebyshev and Erdős did this with n! and the central binomial coefficient.
3. **The repair: smooth exponents.** n! stalls the method because the power of p in n! has floors in it (Legendre's
   formula). The paper swaps n! for the derivatives of the lemniscate sine, a function on the curve y² = 1 − x⁴ with
   complex multiplication by the Gaussian integers. At the primes p ≡ 3 mod 4 (inert) the curve's formal group makes
   the power of p grow along a straight line, n·p/(p² − 1), with no floors. At the primes p ≡ 1 mod 4 (split) nothing
   piles up.
4. **Theta series.** To get every prime and control the size, the derivatives become theta series over lattices
   (of linear maps between lattices of a CM field), and their size is measured with a Gaussian norm.
5. **The inequality (M).** Divisibility set against size. Quoted from a Lean development.
6. **Balance.** Repeating the construction m times leaves two errors, x/m and m; taking m ≈ √x gives the exponent
   one half.

### Step 3. Checking the paper's own example

Before comparing, I recomputed the paper's worked example from scratch (G1 to G5). It holds: the derivatives
A_n = sl⁽ⁿ⁾(0) are whole numbers, vanish unless n ≡ 1 mod 4, and A₁₇ = 21,224,560,896 carries 3⁶, 7², 11¹ and no 5
or 13, exactly as the paper's table says. Up to n = 241 every inert prime below 60 stays within 2.63 of the smooth
line, and every split prime below 60 never divides any A_n at all.

![Left: Legendre's staircase for the power of 3 in n!, the lemniscate's powers of 3 following the line 3n/8. Right: the gap from the line for p = 3, 7, 11 stays between −1 and 2.6](figures/fig1-staircase-vs-ramp.png)

*Figure 1. Why the paper swaps n! for curve derivatives. Left: n! climbs in jumps (grey staircase); the lemniscate's
powers of 3 (orange dots) follow the straight line 3n/8. Right: for the inert primes 3, 7 and 11 the gap from the
line stays bounded.*

### Step 4. The touch: both are formal groups

A formal group is a rule for adding two small quantities that is associative and starts as plain addition. The
operation is one: its logarithm is log(1 + k·a)/k, which turns a ∘ₖ b into plain addition. The lemniscate's addition
is another: its logarithm is the integral of 1/√(1 − u⁴). Over the real or complex numbers every one of these looks
the same, because the logarithm turns each into plain addition. They differ only in how they treat a prime p, and
that is measured by the height: add a quantity to itself p times and see which power survives when you work mod p.

I computed it for both (G6, G7). For the operation, the p-fold sum starts with aᵖ when p doesn't divide k (height 1)
and vanishes mod p when it does (height infinite). For the lemniscate it starts with t⁹ at p = 3 and t⁴⁹ at p = 7
(height 2), and with t⁵ and t¹³ at the split primes 5 and 13 (height 1).

![Three rungs: height infinite (additive, the operation at k = 0), height 2 (the lemniscate at inert primes), height 1 (the operation, and the lemniscate at split primes)](figures/fig3-height-ladder.png)

*Figure 3. The ladder of one-variable formal groups at a prime. Blue: the operation's rungs. Orange: the rung the
proof's engine stands on.*

### Step 5. Can any setting of the dial reach height 2?

This is where an elegant route would have to come from. I asked sympy for every symmetric polynomial
x + y + (terms in xy) up to degree 5 that is associative: the only answer is x + y + c·xy (G10). The general statement
is a known theorem. So inside polynomials the operation is everything there is, and it stops at height 1. The
lemniscate's addition, X ⊕ Y = (X√(1 − Y⁴) + Y√(1 − X⁴))/(1 + X²Y²), needs square roots, and the paper's own model
series at an inert prime, X + X^(p²)/p + X^(p⁴)/p² + …, is the logarithm of a Lubin–Tate group of height 2, whose
rule is not a polynomial either. No dial setting turns one into the other.

### Step 6. What the operation's derivatives carry

The method lives on derivatives at 0 picking up primes. The operation's exponential, (e^(kt) − 1)/k, has n-th
derivative k^(n−1) (G8). For whole-number k the only primes that ever divide it are those of k, and they account for
its whole size (G9). The proof's numbers grow like n log n while the inert primes divide them in a pattern that counts
primes; the operation's numbers carry no such pattern.

![Powers of p in the n-th derivative: rising lines for the lemniscate at inert p = 3, 7, 11; flat at zero for split p = 5, 13 and for the operation](figures/fig2-inert-split-operation.png)

*Figure 2. The lemniscate's derivatives gain powers of p only at inert primes. At split primes, and for the
operation's exponential at every prime not dividing k, the line stays flat at zero.*

### Step 7. The other steps

Theta series on lattices, the inequality (M) and the √x balance have nothing in them that the operation produces or
explains. The Riemann page (6.1.1) does use a theta series, but Jacobi's, in the classic route from θ to ζ, not
theta lifts on lattices of linear maps; and Gaussian integers come up in the repo only in passing. I count both as
shared names, not contacts.

## What would an elegant route look like?

Would an elegant solution through the theory be worth pursuing? Here is what one would have to
be, and why I don't see it:

- It would need a version of the operation that is height 2 at the primes p ≡ 3 mod 4. In one variable that means
  leaving polynomials, so it would no longer be a ∘ₖ b with a dial setting; it would be an elliptic curve's addition,
  which is exactly what the paper already uses.
- Matrix or two-component versions of the operation over commutative numbers (like the Gaussian integers) should
  stay height 1, since they are still multiplicative in kind. I expect this from the known theory but did not check it.
- Even with height 2 in hand, the proof's hard part is the size bound and the inequality (M), which come from theta
  series and a Lean development, not from the composition rule.

So the honest reading is that the proof stands one rung above the operation, and its hard work happens in places the
theory doesn't reach. I would not pursue it.

## Assumptions

- Only Part I of the paper was read word for word; Parts II and III were not. The description of steps 4 to 6 is the
  paper's own overview, not checked against its proofs.
- The paper's correctness is not assessed here. The repo treats the hypothesis as proved, by the project's choice.
- G4, G5 are checked numerically up to n = 241 and primes below 60; G6 and G7 for the primes and dial values listed;
  G10 for polynomials up to degree 5 (the general statement is the known theorem cited below).
- "Height" is computed as the lowest power whose coefficient in the p-fold sum is a p-adic unit, which is the standard
  definition for these groups.

## Known vs new

| Statement | Status |
|---|---|
| Chebyshev's divisibility method; Legendre's formula for v_p(n!) | known (Chebyshev 1852; Legendre 1808) |
| Lemniscate derivatives are integers with the inert/split split | known; the paper cites Deuring for the dichotomy |
| Formal groups at a prime are sorted by height; the multiplicative group is height 1, the additive height infinite, a supersingular elliptic curve height 2 | known (Lubin–Tate 1965; Honda 1970; Silverman, *The Arithmetic of Elliptic Curves*, ch. IV) |
| The only polynomial one-variable formal groups are x + y + c·xy | known (standard; see [these notes](https://www2.math.uni-wuppertal.de/~ruelling/GRK-Retreat2024/Introduction%20to%20formal%20group%20laws-Pengcheng.pdf)) |
| The operation sits at heights 1 and infinite, height 2 is the first rung beyond | known math; the placement is the repo's, page 2.5 (E3) |
| The reported proof's engine stands exactly on that height-2 rung, so the operation can't play its role | ours, a reading; new only as a comparison |

## Files

- `series.py`: exact series (lemniscate sine, its logarithm, composition, valuations).
- `checks.py` → `checks_output.txt`, writes `data.json`.
- `figures.py` → `figures/fig1` to `fig4`.
