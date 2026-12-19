# The shape space: dimension, the operation's k and roundness p

**Tree [2.2.11-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

> **Names:** some words or symbols on this page (wall) also mean something else elsewhere.
> [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) lists them.

*Nov 30 2026.* Follows [2.2.10](../2_2_10__cube-simplex-sphere/). after 2.2.10 chained
two dials (k, then p): "Let's think of it more like two dials, if we can, instead of chaining them", then "I almost don't
know if it might be a space instead of a 2D map. The space meaning that you've got your hyper dimensional runs in one
direction You've got your K in one, D in the other." Checks: `checks.py` → `checks_output.txt` (**8/8 pass**, numpy
only, 0.2 s). Pictures: `figures.py` → `figures/fig1`–`fig3`. Notation: a ∘ₖ b = a + b + k·ab, read as y = mx + b.

## The answer first

1. **It is a space, and one formula fills it.** Every point (n, k, p) is the shape
   |x₁|ᵖ ∘ₖ |x₂|ᵖ ∘ₖ … ∘ₖ |xₙ|ᵖ ≤ 1. The three axes act at once, not in sequence: p is how each axis is measured
   (roundness), k is how the axes combine (the operation), n is how many there are (fig 1, fig 2).
2. **The landmarks are lines running along n** (P1). The sphere is (k, p) = (0, 2); the cross-polytope is (0, 1), and
   its corner is the simplex; the cube is two whole faces of the space, k = −1 and p → ∞. On those cube faces the space
   collapses: once the axes are independent, roundness stops mattering (P4).
3. **The two dials really are two** (P3): k and p bend the shape in different directions everywhere tried, so every
   shape in between can be reached by moving in any direction, not only along one track.
4. **How moves compose differs by axis** (P2, P5, fig 3).
   - **n composes by the operation, exactly.** Adding a dimension is one law step on the running total:
     s → (1 + k·xᵖ)·s + xᵖ, which is y = mx + b with m = 1 + k·xᵖ and b = xᵖ.
   - **p composes by one fixed rule:** a p move is x → x^r at every point of the space, and r's multiply.
   - **k composes only by its endpoints.** A k move depends on where it starts, and two k moves don't commute (0.4%
     off), so no choice of coordinate makes the k axis a clean group. Any loop in the space still brings a shape back
     to itself, so there is no twist (no holonomy).
5. **The sphere bound carries over.** The sphere is the one line p = 2, k = 0 (P6). On any other line of fixed p,
   fitting k to the sphere gets worse as n grows: 0% at n = 2, then 5.2%, 22% and 41% at n = 3, 10 and 100 for p = 1,
   and 2.0%, 9.0% and 24% for p = 1.5 (P7). This replaces 2.2.10's chained route: the sphere is a point of the space,
   with the operation (at k = 0) combining squares.
6. **"D" read as roundness p, not the plane law's d** (P8). The plane law (a + b + k·ab)/(1 − d·ab) gives, in 2D,
   exactly the region of k + d, so there d is the same knob as k. From 3D on it is a different way to combine axes
   (its ruler is arctan or artanh), but still never x², so it can't play roundness. If Brennan meant d, it is a fourth
   axis beside k, not a replacement for p.

## How we got there

**Step 1, from chain to space.** 2.2.10 ran the operation's k from cube to simplex, then the power p from simplex to sphere.
The maintainer pushed back on the chaining. Putting the power inside the axioms (|xᵢ|ᵖ ∘ₖ …) makes both act on every shape at
once, and the dimension count n becomes the third axis because each new axis is one more law step.

**Step 2, place the landmarks** (P1, fig 1). Sampling 20,000 points in n = 2, 3 and 5 put the cross-polytope, sphere,
corner simplex and cube exactly where expected. The corner simplex sits at the same point as the cross-polytope, because
it is one corner of it; the regular simplex with its own symmetry is not in this family (it needs face-power, 2.2.4).

**Step 3, check that the dials are two.** If k and p moved the shape the same way, the "map" would be a line drawn
twice. The derivatives of the ruler in k and in p are independent at every test point (P3). The weakest spot is far
out at k = 2, p = 0.7, where the shapes are thin crosses.

**Step 4, a guess that half failed.** We expected moves along k to compose by the operation, since k is the operation's own dial.
They don't: a k move from k to k′ is the axis map x → ((1 + kx)^λ − 1)/k′ with λ = ln(1 + k′)/ln(1 + k), which depends
on k itself, and two such moves don't commute (P5). The operation shows up on a different axis instead: n. That is the
surprise of this round: **the operation runs along the dimension axis**, not the k axis.

**Step 5, the sphere along n** (P7, fig 3). With p fixed away from 2, the best k keeps the sphere's diagonal in each
dimension, but the 2D slice drifts off the circle, inside for p < 2 and outside for p > 2, and the drift grows with n.

![The n = 2 slice](figures/fig1-slice-n2-grid.png)

*Figure 1. The n = 2 slice. Left to right is k, bottom to top is p. Blue is the cube (k → −1 or p → ∞), orange the
cross-polytope (its corner is the simplex), red the sphere. Every other square is a shape in between.*

![The space](figures/fig2-the-space.png)

*Figure 2. The space. The sphere and cross-polytope are lines along n; the cube is two blue faces.*

![Sphere miss and moves](figures/fig3-sphere-miss-and-moves.png)

*Figure 3. Left: on lines of fixed p ≠ 2 the sphere fit gets worse with dimension; p = 2 is exact. Right: how a move
along each axis composes.*

## Assumptions

- Shapes are taken with |xᵢ|, so they are symmetric under sign flips; the operation reads probabilities only in the corner.
- k ranges over (−1, ∞) and p over (0, ∞); k = −1 and p = ∞ are limits.
- "No clean group along k" rests on a numeric commutator (P5) and the fact that all members of a one-parameter group
  of axis maps commute. "Sphere only at (0, 2)" uses that for n ≥ 3 a ruler that gives the sphere must be x²
  (Cauchy's equation on the sphere), with a grid check (P6).
- The sphere miss is measured on the 2D slice along its diagonal, with k fitted to the full diagonal in n dimensions.
- All checks are numeric; nothing here is in Lean.

## Known vs new

- **Known:** ℓᵖ balls; Orlicz balls (one sum, a ruler per axis); quasi-arithmetic sums; one-parameter groups commute.
- **In the repo already:** the roundness dial p (2.3.1), face-power (2.2.4), the operation's cube-to-simplex dial (2.2.10),
  the plane law (dial map, 1.1.1).
- **New here (small):** the three-axis family with the landmarks as lines; the finding that the operation composes along
  the dimension axis while k composes only by endpoints; the sphere bound along n on every fixed-p line; d equals k in
  2D for these regions.

## Open

- Put the regular simplex in the space (a face-power version of k).
- Whether d earns a fourth axis from 3D on, and what lives there.

## Files

- `checks.py` → `checks_output.txt`: P1–P8.
- `figures.py` → `figures/fig1-slice-n2-grid.png`, `fig2-the-space.png`, `fig3-sphere-miss-and-moves.png`.
