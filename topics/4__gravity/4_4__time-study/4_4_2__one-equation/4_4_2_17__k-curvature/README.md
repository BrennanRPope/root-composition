# Is the operation's dial k a curvature?

**Tree [4.4.2.17-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Status: Not peer reviewed. No claim of unification.** Follows `../4_4_2_16__curvature-start`. Checks: `python3 -I checks.py` (5 of 5 pass). Figure: `python3 -I figures.py` → `figures/kc1_k_curvature.png`.

## The result first
**Yes, in the operation's own geometry.** The operation's chain, A(u) = (e^(ku) − 1)/k, the shadow of the time helix, bends by exactly k. Fully Wick-rotated, it is a circle of radius 1/|k| centred on −1/k. As k → 0 it straightens into plain addition, the flat case. Whenever the chain grows, its curvature falls toward zero and never reaches it: a limit at zero.

1. **Flat is k → 0 (K1).** The operation x + y + kxy becomes x + y, and the chain becomes the straight line A = u. This is a contraction, like a growing sphere becoming a plane.
2. **Full Wick rotation gives a circle (K2).** At Wick angle 90°, the chain is a circle of radius 1/|k| centred on −1/k. So the −1/k point is the centre, the origin of the hypersphere picture, and the curvature is |k|.
3. **Other angles give spirals (K3).** With k = |k|e^(iθ), the chain spirals round −1/k with curvature |k| sin θ · e^(−|k| cos θ · u). sin θ sets the bending and cos θ the growth. At every point, curvature times distance from −1/k equals sin θ.
4. **Limit at zero (K4).** Whenever the chain grows (cos θ > 0), its curvature shrinks exponentially. It is positive at every step and zero only in the limit. The one exception is θ = 0, no Wick rotation, which is straight from the start.
5. **Match with the cosmology pages (K5).** In an accelerating universe the curvature share also falls toward zero without reaching it. A round sphere has curvature radius equal to its size, which on the operation's spiral means θ = 90°: the fully Wick-rotated case, where the tie held on the round 1 page.

![kc1](figures/kc1_k_curvature.png)

*kc1. (a) The chain at |k| = 1 for four Wick angles: a circle round −1/k at 90°, spirals between, straight at 0°. (b) Shrinking k flattens the circle into a line. (c) Curvature along the chain falls toward zero and never reaches it, like the cosmic curvature share while expansion speeds up.*

## Data
No data contradict a limit at zero. Every measurement puts Ω_k within about 0.002 of zero. DESI + CMB lean slightly open (2.1σ); that is about the sign, not the limit.

## Known vs new
- Known: the operation x + y + kxy is the multiplicative group shifted by 1/k, and contracts to addition as k → 0 (a group contraction, Inönü–Wigner type); the circle and log-spiral shapes of e^(ku); curvature dilution under acceleration.
- New here: reading the operation's k as the curvature, −1/k as the centre (origin) of the hypersphere picture, and flat as a limit the universe approaches but never reaches.

## Does it open a lead?
It gives a clean picture rather than a new test. The operation's dial now has a geometric meaning: k bends the chain, −1/k is the centre, and flat is the k → 0 limit. It agrees with every curvature measurement, and the one real test is still the sign, closed vs open.

## Files
`checks.py`, `checks_output.txt`, `results.json`, `figures.py`, `figures/kc1_k_curvature.png`, `SHA256SUMS`.
