# Does the whole Born rule fall out of the operation? (Nov 30, 2026)

**Tree [3.3.1-O](../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability

**Not proved in Lean.** Brennan, Nov 30: "the next thing i want to look at is see if
we can ... have the born square fall out of the law ... born square in its entirety not just pieces of it."

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **7 of 7 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

## The result first

**Partly, and further than before. The operation supplies every structural piece of the full Born rule: amplitudes multiply along a
path (the lift is a homomorphism), alternatives add (k = 0), the turn that mixes outcomes is the operation at the dial i, and those
three together force chance = |amplitude|² for complex amplitudes, any number of outcomes and any basis a turn reaches. Complex
amplitudes are taken as given. What else is assumed is one plain-sounding rule: an outcome's chance depends only on that
outcome's own amplitude. That rule can be weakened to "no signalling through the shared rotation", which today's Bell page
already has. The half turn falls out too, once "opposite settings exclude each other" is given, which is a fact about spin, not
about the operation.**

The maths behind each step is known (Aaronson 2004, Gleason 1957, Busch 2003, Galley and Masanes 2017, Kochen and Specker 1967).
What is ours is seeing that the operation alone supplies the pieces those arguments need, and one correction to our own earlier page.

![fig3](figures/3-deterministic-rotation-and-ledger.png)

*Figure 3, panel C is the ledger: where each piece of the full Born rule comes from. Red is what is still assumed.*

## Where we started

Two earlier pages had pieces of this.

- [`../../4__gravity/4_4__time-study/4_4_2__one-equation/4_4_2_2__born/`](../../4__gravity/4_4__time-study/4_4_2__one-equation/4_4_2_2__born/README.md) (Nov 28) and
  [`../3_2__spin-i-tie/3_2_5__born-needs/`](../3_2__spin-i-tie/3_2_5__born-needs/README.md) (Nov 29) tried chance = |amplitude|^q and showed that any
  turn that mixes the two readings keeps total chance at 1 only for q = 2. born-needs said "the operation alone fixes q = 2".
- [`../../1__dials/1_9__vortex-temperature/`](../../1__dials/1_9__vortex-temperature/README.md) (Nov 30) got Bell's −cos(a − b) and 2√2 from one shared rotation
  composed at the dial i, but took two inputs from quantum mechanics: the half turn (A2) and the Born square (A3).

The weak spot in the earlier pages: they only ever tried powers. Why should the chance be a power of the amplitude at all?
That is where this round started.

## Try 1: symmetry alone (Gleason's route). A miss, and it corrects our earlier page

Gleason's theorem says that if chances add up over every set of exclusive outcomes and depend only on the outcome, they are the
Born rule. It needs three or more outcomes. With two outcomes it fails, and the operation's turns are two-outcome turns. So we built a
rule that is not the square and tried to break it:

    chance(x) = x² + 0.2·(2x² − 1)·4x²(1 − x²)        ("the wiggle rule")

**T1:** it stays between 0 and 1, the two chances add to 1 on every state, real or complex, and after every turn by the operation at
the dial i. It differs from x² by up to 0.077. So symmetry and "chances add to 1 after every turn" cannot tell it from the
Born square (figure 1, panels A and B).

That means born-needs' line "the operation alone fixes q = 2" was right only inside the power family. The wiggle rule passes the very
test that page used. This is a negative result that bounds an earlier claim, so it stays on the page.

## Try 2: composition (the operation's own job). This is what works

The operation's lift is a homomorphism: 1 + k(a ∘ₖ b) = (1 + ka)(1 + kb) (proved in the Lean library as `CircleOp.slope_of_circK_equal_product_of_slopes`;
checked again here to 10⁻¹⁵). Two steps composed by the operation have the product of their amplitudes. Plain probability says the chance of
two independent steps in a row is the product of their chances. If both are true, the chance rule f must satisfy

    f(x · y) = f(x) · f(y)

**T2:** the square and any power pass this to 10⁻¹⁶. The wiggle rule fails by 0.10, a mix (x² + x⁴)/2 fails by 0.016, and a
rule that also looks at the phase fails by 0.69 (figure 1, panel C). This is Cauchy's functional equation: the only continuous
non-negative solutions on the complex numbers are |z|^q, and the phase drops out on its own.

**T3:** then one mixing turn picks the power. |cos θ|^q + |sin θ|^q = 1 for every turn only at q = 2 (drift 0.41 at q = 1,
0.29 at q = 3; figure 2, panel A). This is born-needs' result, now with the power family earned instead of assumed.

Put together: amplitudes multiply (law), alternatives add (law at k = 0), turns mix (law at dial i), chances of independent
steps multiply and chances of exclusive outcomes add to 1 (plain probability). Out comes chance = |ψ_j|² for every outcome j,
complex ψ, any number of outcomes, in any basis a turn reaches. Interference comes with it, because the square is taken of the
sum over histories.

![fig1](figures/1-symmetry-misses-composition-catches.png)

*Figure 1. A: the Born square and the wiggle rule. B: both add to 1 after every turn, so try 1 can't tell them apart. C: chance
of two steps composed by the operation minus the square of one step's chance. The square gives 0 everywhere; the wiggle rule fails.*

## Try 3: what if the chance can look at the other amplitudes too?

Try 2 leaned on one assumption: an outcome's chance depends only on its own amplitude. Drop it and the rule

    chance_j = |ψ_j|^q / Σ_k |ψ_k|^q

passes everything in try 2 for every q: always between 0 and 1, adds to 1 by construction, factorises for independent systems
(10⁻¹⁶), survives every turn. So that assumption is load-bearing.

What kills it is the shared rotation from the Bell page. Alice and Bob share an entangled pair; Bob turns his side by the operation at
the dial i; Alice's chances must not move (no signalling). **T4:** for q = 2 they don't move (10⁻¹⁶). For every other q they
do: by 0.013 at q = 1 and 0.010 at q = 3 (figure 2, panel B).

A miss on the way: the first pair tried was in its own natural basis (one amplitude per row), and there no q signals, because
Bob's turn rescales both of Alice's rows by the same factor. Signalling only shows on a pair that isn't lined up that way. The
check uses such a pair.

So "chance depends only on the outcome's own amplitude" can be weakened to "only on its own amplitude, up to one overall
normalising factor", with no-signalling doing the rest. That is still an assumption, but a smaller one, and the second half of it
is something the Bell page already showed the shared rotation respects.

![fig2](figures/2-one-turn-and-no-signalling.png)

*Figure 2. A: total chance after one mixing turn for powers q; only q = 2 stays at 1. B: with the normalised rule, how much
Bob's turn moves Alice's chance, for each q; zero only at q = 2.*

## Try 4: a deterministic hidden rotation

The maintainer has asked for a deterministic hidden rotation under the probability. Give the system a hidden angle λ and read + when
the setting is within 90° of λ.

**T5:** with λ uniform the chance falls in a straight line, 1 − D/π (Bell's 1964 local curve), missing the Born curve by
0.105. Weight λ by its projection on the preparation, density ∝ cos λ on the half circle, and the chance becomes exactly
cos²(D/2), Born with the half turn (sampled, worst miss 0.0006). This is Kochen and Specker's 1967 model (figure 3, A and B).

The square here is not put in as a square. The weight is linear in the projection, and the square appears from integrating it
over a half circle: (1 + cos D)/2 = cos²(D/2). **T6:** in the operation's terms, if a is the operation's element whose lift at the dial i is
the turn from preparation to setting, the chance is 1 − Im(a)/2, an affine function of a.

But the weight cos λ is put in by hand, so this route does not derive the Born rule; it moves the question to "why that weight".
For two systems a local hidden rotation like this is capped at 2, not 2√2 (Bell; the Bell page's local contrast), so this
route can only explain single systems.

## The half turn

**T7:** given the Born square, a setting's amplitude angle is c·D. If opposite settings (180°) must exclude each other, as for
spin, the smallest c is 1/2: the half turn. If perpendicular settings (90°) exclude each other, as for photon polarisation,
c = 1 and there is no half turn. So the half turn comes from what is being measured, not from the axioms. Once the Born square is
in, the Bell page's input A2 is replaced by the plain fact that spin-up and spin-down along one axis are exclusive.

## What this does to the Bell page

The vortex Bell page's two quantum inputs become:

- A3, the Born square → the operation's composition + plain probability + "own amplitude, up to normalisation" + no-signalling.
- A2, the half turn → "opposite settings exclude each other".

Neither replacement is taken from quantum mechanics, but neither comes from the axioms either.

## What's still open

1. **Why the chance looks only at its own amplitude** (or why no-signalling holds). This is the assumption Gleason, Busch,
   Zurek and the reconstructions all carry in some form. The operation doesn't supply it. [3.3.3.4.8](../../../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_8__split-far-away-squares-here/README.md) gets the squares without it, from a write order nobody can read, with the arrows and two other givens put in.
2. **Why the hidden weight is cos λ** in the deterministic picture. This is Bohmian "quantum equilibrium" in miniature
   (Valentini). A concrete test with tools already in the repo: does the vortex crowd's own motion relax a hidden phase to that
   weight? Not tried here.

## Assumptions

- H1: an outcome's chance depends only on its own amplitude (try 2), or, weaker, only on its own amplitude up to a common
  normalisation, plus no-signalling (try 3).
- H2: chances of independent steps in a row multiply (product rule of probability).
- H3: chances of exclusive outcomes add to 1 and stay at 1 under the operation's turns.
- H4: the chance rule is continuous (Cauchy's equation needs some regularity).
- Modeling: two outcomes' amplitudes are the two real coordinates of the plane the dial-i turn acts on; a turn reaching another
  basis is the operation at dial i acting there.
- Try 4 assumes the cos λ weight; T7 assumes the chance has the form cos²(cD).
- Everything here is checked numerically, not in Lean. A Lean version would need the reals, which core Lean lacks; the needed
  steps (Cauchy's equation, 2·2^(−q/2) = 1 ⇒ q = 2) are standard in Mathlib.

## Known vs new

| Item | Status | Who |
|---|---|---|
| Two-outcome frame functions need not be the square (Gleason fails in dimension 2) | known | Gleason 1957; textbook |
| Gleason restored in dimension 2 when chances are additive over fuzzy outcomes | known | Busch 2003; Caves, Fuchs, Manne, Renes 2004 |
| Multiplicative continuous chance rules are powers (Cauchy) | known | Cauchy 1821; Aczél 1966 |
| Only the 2-norm survives non-trivial mixing | known | Aaronson 2004 |
| Changing the Born rule breaks no-signalling or related principles | known | Galley and Masanes 2017, 2018; Barnum 2003; Valentini 1991 (signalling out of equilibrium) |
| Projection-weighted hidden variable reproduces cos²(D/2) for one system | known | Kochen and Specker 1967; Bell 1966 |
| Envariance and decision-theory derivations of Born | known (related routes, not used) | Zurek 2003; Deutsch 1999; Wallace 2012 |
| Reconstructions from operational axioms | known (related) | Hardy 2001; Masanes and Müller 2011; Chiribella, D'Ariano, Perinotti 2011 |
| The operation's lift, k = 0 and the dial i supply the multiplicativity, addition and mixing those arguments need | **new here** (a reading) | this page |
| born-needs' "the operation alone fixes q = 2" holds only within powers; the wiggle rule passes its test | **new here** (correction to our own page) | T1 |
| The Born curve for a direction measurement is affine in the operation's element: 1 − Im(a)/2 | **new here** (a reading of a known identity) | T6 |

## Does it open a lead?

**A small one.** On its own merits this closes the Born square as an input from quantum mechanics: the operation plus plain
probability gets all of it, with one structural assumption left that is the same one every known derivation carries. It is
not new mathematics. The lead worth following is open item 2: whether the vortex crowd's own deterministic motion relaxes a
hidden phase to the cos λ weight. That is a concrete test with the repo's tools, and a yes would put H1 inside the operation's
dynamics for single systems.
