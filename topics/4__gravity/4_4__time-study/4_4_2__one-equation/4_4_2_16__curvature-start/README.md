# curvature, round 2. Which start does the operation pick?

**Tree [4.4.2.16-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not peer reviewed. No claim of unification.** Follows `../4_4_2_15__curvature-miss`. Checks: `python3 -I checks.py` (8 of 8 pass). Figure: `python3 -I figures.py` → `figures/cs1_curvature_start.png`.

## The result first
**The operation's own sign rule picks the start that hides curvature.** Round 1 read the tie Λ = 3/L² as the condition at the universe's moment of rest, so space is closed with Ω_k ≈ −e^(−2dN). How big dN is depends on how the start is weighted. The weight that would make curvature visible (Hartle–Hawking) is the one the operation calls unstable, and it gives too much curvature anyway. The weight the operation accepts (tunneling) gives curvature far too small to see.

1. **The weight is the horizon entropy (S1).** The Wick-rotated universe, a 4-sphere, has action −24π²/Λ, exactly minus the horizon entropy. Hartle–Hawking weights a start by e^(+entropy), tunneling by e^(−entropy).
2. **Only closed space stands still (S2).** With the same Λ, closed, flat and open de Sitter all solve Friedmann, but only closed stops. Flat, the cusp, never stands still, so this reading allows near-flat but never exactly flat.
3. **Flat is a knife edge while expansion slows (S3).** A miss from flat grows by about 10¹³ from nucleosynthesis to now.
4. **The operation's sign picks tunneling (S4).** In the operation's terms Hartle–Hawking is the blow-up sign: its weight grows without bound as the start gets emptier, like the mixed signs that never settle on the sign page. Flipping k and E together, the operation's one symmetry, gives the bounded weight, which is tunneling. This is a reading, not a proof. The Hartle–Hawking vs tunneling question is still argued in the literature.
5. **Both weights are extreme (S5).** On the plateau, Hartle–Hawking pins the start to the least inflation allowed, within a billionth of an e-fold. Tunneling pushes it as far up the plateau as it goes. Neither lands in round 1's visible window without tuning.
6. **The operation's slope is the Starobinsky plateau (S6).** The operation's smallest conformal slope, √(2/3), is exactly the exponent of Starobinsky's R + R² inflation in the Einstein frame. That's the same conformal-factor math as the helix-entropy page. It fits Planck 2018 (n_s = 0.964 at N = 55) but sits 3σ low against ACT DR6 + Planck + DESI (0.9743 ± 0.0034).
7. **The Planck-only hint (S7).** Planck alone hints at Ω_k = −0.044, about the size Hartle–Hawking's least-inflation start would leave (|Ω_k| of order 0.06, an order-of-magnitude estimate). Planck + BAO rule out both by over 20σ.
8. **A pull toward flat (S8).** While expansion speeds up, |Ω_k| shrinks, since d ln|Ω_k|/d ln a = 2q. Inflation did this early; dark energy does it now. Since acceleration began at z ≈ 0.63, curvature has shrunk 23%. When space is 10 times bigger it will be 1.5% of today's. Flat is a balance point only while the universe accelerates.

![cs1](figures/cs1_curvature_start.png)

*cs1. (a) Only closed space has a moment of rest. (b) Where each starting weight lands: Hartle–Hawking at the least-inflation edge, ruled out; tunneling at many e-folds, invisible. (c) The plateau with the operation's slope √(2/3) against Planck and ACT.*

## The hypersphere view
`python3 -I hypersphere.py` → `figures/cs2_hypersphere.png` and `hypersphere_checks.txt` (2 of 2 pass).

![cs2](figures/cs2_hypersphere.png)

*cs2. (a) Looking down the hypersphere in polar coordinates: angle is place, distance from the origin is the size of space. The origin is the no-boundary point where imaginary time starts. The purple disc is imaginary time; the red circle is the waist, the moment of rest where the operation's tie holds; blue circles are real time at equal steps. Green is a patch of fixed size, which covers less of each circle as space grows, so it looks flatter. (b) The same universe from the side: half a 4-sphere (imaginary time) joined to growing real time, the Hartle-Hawking shuttlecock.*

- **H1:** in imaginary time the size grows from zero at the origin as L sin(τ/L) and reaches L with zero speed at the waist, where real time takes over as L cosh(t/L). They join smoothly, so the start is a smooth point with no edge, not a bang.
- **H2:** a fixed patch on a circle of radius a bulges by ℓ²/(8a). Ten times more space means a ten times flatter patch.
- **What the picture says:** the origin is not a place in space. It is where imaginary time begins, and nothing in space sits at the centre. The operation's tie belongs to the red circle. Today is a far outer circle, so a patch our size looks flat. The curvature miss came from applying the red circle's rule to an outer one.

## Known vs new
- Known: Hartle & Hawking (1983) and Vilenkin's tunneling (1984) wave functions; the de Sitter action equal to minus the entropy; Starobinsky inflation (1980) and its √(2/3); acceleration driving Ω_k to zero; the Planck-only closed hint (Planck 2018 VI; Di Valentino, Melchiorri & Silk 2019); the Lorentzian path integral giving the tunneling sign (Feldbrugge, Lehners & Turok 2017), disputed by others.
- New here: the operation's settling rule (one sign, k·E) as the thing that decides between the two weights, and the operation's conformal slope as the plateau exponent.

## Does it open a lead?
For curvature, no: it closes the chase. The operation's own sign hides curvature below what can be measured, so curvature can't confirm or kill the reading. Two things stay alive. The √(2/3) plateau is now tested by the tilt n_s, and newer data lean against it at 3σ. And the idea of forces keeping it flat is real while the universe accelerates.

## Files
`checks.py`, `checks_output.txt`, `results.json`, `figures.py`, `figures/cs1_curvature_start.png`, `hypersphere.py`, `hypersphere_checks.txt`, `figures/cs2_hypersphere.png`, `SHA256SUMS`.
