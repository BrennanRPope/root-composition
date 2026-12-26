# The Fourier transform from the operation (it is the Mellin transform, read on the log ruler; mod a prime it is the quantum Fourier transform relabelled)

**Tree [7.2.11-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.2 Analysis and probability · also at 0.7 (the line picture: slopes multiply) · builds on [0.1.1](../../0__trunk/0_1_1__axioms/README.md) (the lift, C02) and [1.2.5](../../1__dials/1_2_5__growth-dial/README.md) (each curve's own clock, C40)

> **Names:** the **log ruler** is τ(a) = ln(1 + k·a)/k, the reading that turns the operation into adding (1.2.5
> calls the matching growth curve's reading its "own clock"; it is not axiom 2's local clocks). A **wave** is a
> character in the sense of Fourier analysis (a map that turns the operation into multiplication), not a wave on the
> lattice of the time study. The **wall** is −1/k, where the slope 1 + k·a is 0. "Transform" always means the integral
> or sum against waves. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

*Dec 3, 2026.* Question: does the repo cover the Fourier transform? It is fairly universal, and it is about shape,
the view of things and perspectives, so it belongs here. A check found that the repo didn't cover it: "Fourier" showed
up on about forty pages, always as a textbook tool, never derived. So this page derives it, with a section on the
quantum version.

The Fourier transform's connections can also be shown in the shape of our operation. The picture below does that. Every element a is a line y = m·x + b with slope
m = 1 + k·a and intercept b = a ([0.7](../../0__trunk/0_7__slope-intercept/README.md)), and all of them turn about the
one point (−1/k, −1/k). That fan of lines is the operation's shape, and each view on this page reads something off it:
the slope (the lift), the log of the slope (the log ruler), a wave on that log (the transform), the flat line (the
wall, a horizon), the slopes counted mod a prime (the quantum version), and the fan opening into parallel lines as
k → 0 (ordinary Fourier).

![A fan of lines through one point, the operation's elements, with the flat red line as the wall; round it seven boxes linked by arrows: the lift, the log ruler, waves and the Fourier or Mellin transform, convolution to product, the wall as a horizon, the mod-13 cycle and the quantum Fourier transform, and the k = 0 limit](figures/f0-connections-map.png)

## The result first

**The operation carries its own Fourier transform, and it is a known one: the Mellin transform.** Nothing new is
assumed. Everything follows from the lift, 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b) (C02, axiom 1).

1. **The view that makes it plain (the log ruler).** Read every element by τ(a) = ln(1 + k·a)/k. Then
   τ(a ∘ₖ b) = τ(a) + τ(b): the operation is plain adding, on the side of the wall that holds 0. The wall itself is
   infinitely far away on that ruler, a horizon (Step 1's picture).
2. **Waves (proved in Lean).** For any map φ that turns multiplication into multiplication, χ(a) = φ(1 + k·a) turns
   the operation into multiplication: χ(a ∘ₖ b) = χ(a)·χ(b). With φ(m) = m^(iω/k) the waves are
   χ_ω(a) = e^(iω·τ(a)), plain waves on the log ruler.
3. **The convolution rule (proved in Lean for weighted points, checked for the integral).** Combining two shapes by
   the operation (every point with every point, by ∘ₖ) is a convolution, and the transform turns it into a plain
   product of the two transforms.
4. **It is the Mellin transform (checked).** Read on the slope m = 1 + k·a, the transform is
   (1/k)·∫ f·m^(s − 1) dm at s = −iω/k, the Mellin transform. At k = 0 it is the ordinary Fourier transform.
5. **The finite cousin, and the quantum version (proved in Lean for 7 and 13, checked for every prime below 60).** At
   k = 1 on whole numbers mod a prime p, adding 1 turns the operation into multiplication mod p. The p − 1 elements
   off the wall form one cycle of p − 1 steps. The transform built on it is the discrete Fourier transform after
   relabelling by the discrete log, and its unitary form is the quantum Fourier transform, relabelled. As maths that
   is solid. Reading it as quantum amplitudes uses complex amplitudes, which in this repo rest on axioms 6
   and 7 (now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15) ([AXIOMS.md](../../../docs/AXIOMS.md)), so that reading is partly unproven.

**One miss on the way, kept because it is about shape.** The first test shapes didn't fade at the wall, and the
integrals wouldn't settle. The wall is infinitely far on the log ruler, so a shape that is still nonzero there has
infinite weight. Anything you transform has to fade before the horizon (Step 6).

## The steps

### Step 1: find the view where the operation is adding (F1, Lean `CircleOp.slope_of_circK_equal_product_of_slopes`)

The lift says the slopes m = 1 + k·a multiply. A logarithm turns multiplying into adding, so
τ(a) = ln(1 + k·a)/k turns ∘ₖ into +. That is the whole trick, and it is one step of the lift. Two things fall out
at once:

- **Only one side of the wall.** ln needs 1 + k·a > 0, the side holding 0. That side is closed under the operation
  (two positive slopes multiply to a positive slope). The other side isn't: two negative slopes give a positive one.
- **The wall is a horizon.** As a approaches −1/k, τ runs off to −∞. Equal steps on the log ruler crowd toward the
  wall on the a line, like ticks on a slide rule (picture below).

![The a line at k = 0.5, with ticks one log-ruler step apart crowding toward the wall, and the same ticks evenly spaced on the log ruler](figures/f1-log-ruler.png)

F1 checks τ(a ∘ₖ b) = τ(a) + τ(b) for k = −0.8, −0.3, 0.2, 0.5 and 2, worst miss 1.8e-14. "The view of things
and perspectives" is meant literally here: the operation and plain adding are the same thing seen on two rulers.

### Step 2: waves (Lean `wave_op`, `wave_zero`, `wave_inverse`, `wave_pow`)

![One wave of the operation drawn against a, chirping faster toward the wall, and the same wave against the log ruler, a plain cosine](figures/f2-one-wave-two-views.png)

A Fourier transform is built from waves: maps that turn the group's operation into multiplication. Lean proves, over
any commutative ring, that χ(a) = φ(1 + k·a) is such a wave whenever φ(x·y) = φ(x)·φ(y). It is 1 at 0, χ(a)·χ(b) = 1
when b undoes a, and n steps of a give χ(a)ⁿ. With φ(m) = m^(iω/k) (real powers aren't in core Lean, so this choice
lives in the checks) the wave is e^(iω·τ(a)). Against a it chirps faster and faster as it nears the wall. Against the
log ruler it is a plain cosine (picture).

### Step 3: the even weighting (F2, Lean `step_stretches`, `weight_kept`)

To add up a shape fairly, the weighting has to look the same after sliding by any element. Sliding by a stretches
every short length h by the slope 1 + k·a (`step_stretches`), so the weight that survives is h/(1 + k·x): written
without division, (new length)·(1 + k·x) = h·(1 + k·(a ∘ₖ x)) (`weight_kept`). In calculus terms the weighting is
da/(1 + k·a), which is dτ, even steps on the log ruler. F2 slides a test shape by b = −0.9, 0.7 and 3 and gets the
same total to 4e-16.

### Step 4: the convolution rule (F3, Lean `transform_conv`)

![Two shapes f and g and their convolution under the operation, lopsided toward large a; the transform of the convolution lies on top of the product of the two transforms](figures/f3-convolution-rule.png)

The operation's convolution of f and g puts weight f(a)·g(b) at a ∘ₖ b, for every pair. In a it comes out lopsided
(picture, left), because steps stretch away from the wall. Lean proves the rule for weighted points (finite lists of
point and weight): against any wave, the transform of the convolution is the product of the two transforms
(`transform_conv`, and `transform_conv_wave` for the waves of Step 2). A point of weight 1 at 0 transforms to 1
(`transform_delta`). For smooth shapes F3 computes the convolution directly in a, with the even weighting, and the
rule holds at ω = 0, 0.8, 2 and 4 to a relative 3e-5 (the convolution is sampled at 3001 points). The picture on the
right computes on the log ruler, where the convolution is the plain one.

### Step 5: it is the Mellin transform; at k = 0 it is Fourier's (F4, F5)

Put m = 1 + k·a. The weighting da/(1 + k·a) becomes dm/(k·m) and the wave becomes m^(−iω/k), so the transform is
(1/k)·∫ f·m^(s − 1) dm with s = −iω/k: Mellin's transform (1896), on the line Re s = 0. F4 computes it both ways at
k = 0.5 and ω = 0.8 and gets 1.737432 − 0.575598i twice. F5 turns the dial toward 0: the gap to the ordinary Fourier
transform of a Gaussian falls 7.6e-2, 7.8e-3, 7.8e-4 at k = 0.1, 0.01, 0.001, ten times smaller for each tenfold
step. So the whole dial of transforms meets Fourier's at k = 0, as the whole dial of growth curves meets e^t there
(1.2.5).

### Step 6: the miss, and the horizon (F6)

![Weight of a shape as the integral reaches closer to the wall: the shape that doesn't fade keeps climbing in a straight line; the one that fades settles](figures/f4-horizon-miss.png)

The first numeric try used plain Gaussians, which are small but not zero at the wall a = −2. The checks didn't agree:
the even weighting test was off by about 0.4%, and the convolution rule missed by 10% at ω = 0. The cause wasn't
rounding. The weighting 1/(1 + k·a) blows up at the wall, so a shape that is still nonzero there has infinite weight:
its integral, cut off ε from the wall, climbs like (f(wall)/k)·ln(1/ε) forever (red line; F6 measures the slope
0.01008 against f(wall)/k = 0.01008). Multiplying the test shapes by (1 + k·a)², so they fade at the wall, fixed
every check (green line).

This is the horizon of Step 1 showing up in the arithmetic. On the log ruler the wall is at −∞, and "fades at the
wall" just means "fades at infinity", which every Fourier transform needs. It is known (Mellin transforms need the
right decay at m = 0), but it is the clearest picture on this page of the wall as a place you never reach.

### Step 7: the finite cousin, mod a prime (F7, Lean `lift_mod13`, `wall_mod7`, `wall_mod13`, `cycle_mod7`, `cycle_mod13`)

![Mod 13 at k = 1: the twelve elements off the wall on one cycle, each step by 1 moving one place round, the wall 12 in the middle; the phases of the operation's transform and of the standard quantum Fourier transform, the same columns reordered](figures/f5-finite-cousin-mod13.png)

At k = 1 the operation works on whole numbers mod a prime p too. Adding 1 turns it into multiplication mod p (Lean
checks every pair mod 13, `lift_mod13`). The element p − 1 is the wall: it absorbs everything (`wall_mod7`,
`wall_mod13`). The other p − 1 elements form one cycle: mod 13, repeating ∘ 1 runs 0, 1, 3, 7, 2, 5, 11, 10, 8, 4, 9,
6 and back to 0 after twelve steps (`cycle_mod13`; mod 7, repeating ∘ 2 does the same in six, `cycle_mod7`). These
are the powers of a primitive root, shifted by 1. Lean checks 7 and 13 by computation. That every prime has such a
cycle is the primitive-root theorem (Gauss), cited, not proved here. F7 checks every prime below 60.

The step count around the cycle is a discrete log ruler, and the waves are the p − 1 multiplicative (Dirichlet)
characters mod p, read on 1 + a. F8 and F9 check, mod 13, that they turn the operation into multiplication, are
orthogonal, and turn the operation's convolution into a product (worst miss 2.5e-13). Lean's `transform_conv` covers
this too, since it holds for any wave and any finite list of points.

### Step 8: the quantum version (F10)

The quantum Fourier transform is the discrete Fourier transform, scaled to keep lengths, acting on amplitudes. Scale
the transform of Step 7 the same way: F10 finds it unitary (miss 2e-15), and equal to the standard quantum Fourier
transform on 12 states once the basis is relabelled by the discrete log (state |a⟩ goes to |log a⟩), with miss 0.
In the picture the two phase patterns are the same columns in a different order.

So the operation's quantum Fourier transform is the ordinary one with a relabelling, and nothing more. The relabelling
is the discrete log, which is hard for ordinary computers and is exactly what Shor's algorithm (1994) finds with a
quantum Fourier transform. That is a nice tie: the transform built on the operation is the one Shor's discrete-log
algorithm runs on. It adds no new power, though.

## What this means

- **One move covers several transforms.** Fourier (k = 0), Mellin (k ≠ 0), the Dirichlet-character transform mod p
  (k = 1 on a finite field) and the quantum Fourier transform (its unitary form) are one construction: waves read on
  the slope 1 + k·a. That is a unification, and every piece of it is known.
- **The wall is a horizon.** The log ruler puts the wall infinitely far away. Shapes must fade there, and in the
  finite case the wall p − 1 sits outside the cycle entirely.
- **It is one step of the lift.** Every nonzero dial is plain multiplication in other units (C03), so a transform
  existing is expected. The page's value is the view: one picture of how perspective changes the shape of the same
  wave.

## What's open

- **Imaginary dials (a hunch, untested).** Rotations are the operation at dial 2i (C45). There the log ruler should
  read an angle, and the transform should become a Fourier series on the circle. Not checked.
- **The continuous transform in Lean.** The log ruler as an exact match between the operation and adding, the
  integral transform, its inversion and the Mellin identity need real numbers and integrals: a Mathlib build. Mathlib
  has the Mellin transform (`mellin`) and the Fourier integral, so the bridge would borrow them.
- **Now a core result, derived (Dec 3).** What is central to mathematics belongs in the core results, so docs/AXIOMS.md lists the Lean-proven part (waves, the convolution rule, the kept weighting, the mod-p cycle) among the core theorems, derived from axiom 1 through the lift, with a credit note to Weil and Mellin. The integral and Mellin readings stay checked numerically, and the quantum amplitude reading stays out, unproven (axioms 6 and 7).

## Assumptions

- **Lean, over any commutative ring:** waves need φ(x·y) = φ(x)·φ(y), and φ(1) = 1 where a wave's value at 0 is used.
  `wave_inverse` takes an element b with a ∘ₖ b = 0 as given. The convolution rule is for finite lists of weighted
  points. The finite cycles are checked by computation for p = 7 and p = 13 only.
- **Checked numerically, not proved:** the log ruler (F1), the even weighting for integrals (F2), the convolution
  rule for integrals (F3), the Mellin identity (F4), the k → 0 limit (F5), the horizon divergence (F6), the cycle for
  every prime below 60 (F7), and the mod-13 transform, characters and quantum version (F8 to F10).
- **Shapes must fade at the wall** (Step 6). Every integral check uses shapes multiplied by (1 + k·a)².
- **Unproven:** reading Step 8 as quantum amplitudes uses complex amplitudes, which rest on axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15.
  The maths of Steps 1 to 8 uses complex numbers only as numbers.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| ln(1 + k·a)/k turns a + b + k·ab into adding | known | the q-logarithm (Tsallis 1988; Nivanen, Le Méhauté and Wang 2003); Box and Cox 1964 |
| Characters, invariant measure and the convolution theorem on a group isomorphic to (ℝ, +) | known | Fourier analysis on locally compact abelian groups (Weil 1940; Pontryagin duality) |
| The transform is the Mellin transform | known | Mellin 1896; Titchmarsh, *Introduction to the Theory of Fourier Integrals* (1937) |
| Mod p, a + b + ab is multiplication after adding 1; the units are cyclic | known | the circle operation of ring theory (Jacobson 1945); primitive roots (Gauss 1801) |
| The waves mod p are Dirichlet characters | known | Dirichlet 1837 |
| Its unitary form is the quantum Fourier transform relabelled by the discrete log | known | Shor 1994 (discrete log by quantum Fourier transform) |
| Shapes must fade at the wall, which is a horizon on the log ruler | known (Mellin decay at 0), our picture | |
| One construction, waves read on the slope 1 + k·a, covering all four transforms along the dial | reframing | this page |

Not to be confused with the **q-Fourier transform** of Umarov, Tsallis and Steinberg (2008), which is nonlinear and
is not the transform built from the q-sum's characters (added to the naming collisions).

## Sources

- H. Mellin, "Über die fundamentale Wichtigkeit des Satzes von Cauchy für die Theorien der Gamma- und der
  hypergeometrischen Functionen", Acta Soc. Sci. Fennicae 21 (1896).
- A. Weil, *L'intégration dans les groupes topologiques et ses applications* (1940).
- E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals* (1937).
- P. W. Shor, "Algorithms for quantum computation: discrete logarithms and factoring", FOCS 1994.
- C. Tsallis, "Possible generalization of Boltzmann–Gibbs statistics", J. Stat. Phys. 52 (1988).
- S. Umarov, C. Tsallis and S. Steinberg, "On a q-central limit theorem consistent with nonextensive statistical
  mechanics", Milan J. Math. 76 (2008) (the q-Fourier transform, a different object).
- Mathlib: `mellin` (Mathlib.Analysis.MellinTransform) and the Fourier integral, for a future Mathlib build.

## Files

- [`checks.py`](checks.py) and [`checks_output.txt`](checks_output.txt): F1 to F10, about 20 s (numpy, scipy).
  Run through `python3 tools/run_checks.py topics/7__pure-math/7_2_11__fourier-from-the-operation/checks.py`.
- [`figures.py`](figures.py) and [`figures/`](figures/): the six pictures (numpy, matplotlib).
- Lean: [`Lean_7_2_11__FourierBridge.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_11__FourierBridge.lean),
  sixteen theorems in core Lean, in the library build.
