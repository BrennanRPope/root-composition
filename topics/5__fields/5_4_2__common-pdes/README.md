# Common PDEs in Fused Mult-Add Algebra

**Tree [5.4.2-S](../../../docs/TREE.md)** · solid · 5 Fields, matter, heat, flow › 5.4 Waves, PDEs and solitons

Nov 24, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the page on claude.ai, so it can be read without access to that page. Written Nov 24, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (1) aren't copied; a line in brackets marks where each one was.

One recipe derives the heat, wave, Laplace, Schrödinger and transport equations' closed forms, and the five equations differ in a single choice: the rule P(a, b) = 0 in step 3. The formulas that come out (plane waves, the heat kernel, d'Alembert's formula, harmonic functions, the free Schrödinger kernel) are all textbook; I found no new closed form. What the framework adds is one geometric picture behind all of them, a helix that fades, slides or spins, plus one lead worth testing: soliton solutions of nonlinear equations are mult-add with weighted corners (section 8). Notation follows [Euler's identity through mult-add](../../0__trunk/0_3_4__euler-identity/README.md): a ⊕ b = a + b + ab, the lift 1 + a, and e^z = 1 + E(z) with E(z) the limit of (z/n)^⊕n.

## The one recipe

1. **Guess one twist.** Try u = e^(ax + bt) = 1 + E(ax + bt), with a and b still unknown.
2. **Step it.** Give each direction its own tiny pocket. The exponential turns the step into a mult-add square, and every derivative lands in a corner as a factor: ∂x becomes a, ∂t becomes b (section 1).
3. **Read the rule.** The PDE becomes a polynomial rule P(a, b) = 0. This is the only step where the equations differ.
4. **Make it a helix and run time as a walk.** Take a = ik, so space is a helix of tightness k. Time is then the n-fold mult-add of bt/n, the same walk as in the Euler doc. If b points straight inward (negative real), each step shrinks the helix: it fades. If b points sideways (imaginary), each step turns it: it spins, and a spinning helix looks exactly like one sliding along (a barber pole).
5. **Add twists.** Because the equation is linear, sums of twists are solutions. Choose the weights to match the starting shape or the edges.

Every closed form below is step 5 applied to the helix from step 4.

## 1. Why derivatives become multiplication

**The exponential bridge.** E turns plain addition into mult-add:

```latex
E(p + q) = E(p) \oplus E(q)
```

Lifted, this is e^(p+q) = e^p · e^q. Multiply the two compounding sequences factor by factor: (1 + p/n)(1 + q/n) = 1 + (p + q)/n + pq/n². The extra corner pq/n² is so small that n times it still vanishes, so both sides have the same limit. (The rigorous step is the standard compound-interest lemma: if n·c\_n → z then (1 + c\_n)ⁿ → e^z.)

**A pocket.** Take a step h so small that h² = 0 while h itself is not 0 (the dual numbers). In the cube picture, any corner that uses h twice is empty. Every layer of (kh/n)^⊕n past the first holds h² or more, so E(kh) = kh exactly, and by the bridge:

```latex
E(k(x+h)) = E(kx) \oplus kh = E(kx) + kh + kh\,E(kx)
```

Lifted: e^(k(x+h)) = e^(kx) + k·e^(kx)·h. **The derivative of e^(kx) is k times itself: differentiating became multiplying.** It sits in the h-corner of the square built from kx and kh.

**Two pockets make a square.** Give x the pocket h and t the pocket τ, with h² = τ² = 0 but hτ ≠ 0. For u = e^(ax + bt), the bridge splits the step into a mult-add of ah and bτ:

```latex
ah \oplus b\tau = ah + b\tau + ab\,h\tau
```

The square's four corners carry 1, a, b and ab: u\_x = a·u, u\_t = b·u, and the far corner holds the mixed partial u\_xt = ab·u. A second derivative in one direction takes two different pockets h₁ and h₂ there; their corner holds a², so u\_xx = a²·u.

**The rule.** A linear PDE with constant coefficients is a polynomial P in ∂x and ∂t. On a twist each ∂x becomes a and each ∂t becomes b:

```latex
P(\partial_x, \partial_t)\, e^{ax + bt} = P(a, b)\, e^{ax + bt}
```

So the twist solves the PDE exactly when P(a, b) = 0. That every solution is a sum of such twists is a real theorem (Ehrenpreis and Palamodov, 1960s), not just a hope.

## 2. Five equations, five choices of rule

| Equation | Step 3: rule P(a, b) = 0 | Step 4: with a = ik | What one twist does |
| --- | --- | --- | --- |
| Transport: u\_t + c·u\_x = 0 | b = −ca | b = −ick, sideways | spins at rate ck, so slides at speed c |
| Wave: u\_tt = c²·u\_xx | b² = c²a² | b = ±ick, sideways | slides both ways at speed c |
| Heat: u\_t = u\_xx | b = a² | b = −k², inward | fades at rate k² |
| Schrödinger: i·ψ\_t = −ψ\_xx | b = ia² | b = −ik², sideways | spins at rate k², so slides at speed k |
| Laplace: u\_xx + u\_yy = 0 (b for y) | a² + b² = 0 | b = ±k, real | fades at rate k away from an edge |

&#91;embedded content: one twist under heat, wave, Schrödinger and Laplace\]

Heat shrinks the helix where it stands; wave and Schrödinger move it at full size; Laplace shrinks it with distance instead of time.

Read down the step 4 column and the whole family is one picture. Inward means fade, sideways means spin. Transport and wave spin every twist at a rate proportional to k, so all twists slide together and shapes keep their form. Schrödinger spins at k², so tight twists slide faster and shapes spread. Heat uses the same k² as Schrödinger, a quarter turn away: it shrinks where Schrödinger turns.

The rule curves are conic sections, which is where the textbook names come from: two crossing lines for the wave (hyperbolic), the zero-radius circle a² + b² = 0 for Laplace (elliptic), a parabola for heat (parabolic).

## 3. Heat: a twist fades at rate k²

**Steps 1 to 4.** The rule b = a² with a = ik gives

```latex
u(x, t) = e^{ikx - k^2 t}
```

a helix along x whose radius shrinks like e^(−k²t). Twice as tight fades four times as fast, which is why heat smooths sharp wiggles first.

**Time as a walk, proven.** Split space into steps Δx and time into steps Δt = Δx²/2. The simplest heat rule replaces each value by the average of its two neighbours. On the twist e^(ikx) the two neighbours are mirror images, so their average is the shadow on the real line: one step multiplies the twist by cos(kΔx). One time step is one mult-add of the amount cos(kΔx) − 1, and n = 2t/Δx² steps give

```latex
\big(\cos(k\Delta x) - 1\big)^{\oplus n} \to E(-k^2 t) \quad \text{as } \Delta x \to 0
```

Proof: 1 − cos y = 2 sin²(y/2), and sin x / x → 1 (fact 3 of the Euler doc), so n·(1 − cos kΔx) = (4t/Δx²)·sin²(kΔx/2) → k²t. The compound-interest lemma, proved with the same Bernoulli bounds as step 2 of the Euler doc, finishes it. The fading rate k² is the limit of a walk whose steps point straight in. Check with k = 2, t = 0.3:

| Δx | Steps n | cos(2Δx)ⁿ | e^(−1.2) |
| --- | --- | --- | --- |
| 0.5 | 2 | 0.2919 | 0.3012 |
| 0.1 | 60 | 0.2988 | 0.3012 |
| 0.01 | 6,000 | 0.30117 | 0.30119 |

**The heat kernel is the cube.** Start with all the heat at one point and run the averaging rule. Each step sends half left and half right, so every n-step path is a corner of the n-cube, coordinate j being 1 if step j went right. A corner in layer m ends at position (2m − n)Δx, and layer m holds C(n, m) corners, the Pascal counts. So the heat after n steps is Pascal's row n divided by 2ⁿ, and as n grows with t = nΔx²/2 fixed, that row becomes the bell curve:

```latex
G(x, t) = \frac{1}{\sqrt{4\pi t}}\, e^{-x^2/(4t)}
```

| Position x | Pascal row 400, as a density | G(x, 0.5) |
| --- | --- | --- |
| 0 | 0.39869 | 0.39894 |
| 0.5 | 0.35195 | 0.35207 |
| 1.0 | 0.24207 | 0.24197 |
| 2.0 | 0.05405 | 0.05399 |

(Δx = 0.05, n = 400, so t = 0.5.) The same kernel is step 5 with every twist weighted equally: G = ∫ e^(ikx − k²t) dk / 2π. Completing the square slides the bell sideways into the complex plane and leaves the area under e^(−tk²), which is √(π/t). That area is a 2D bell cut into rings of area 2πr·dr, giving π, then a square root.

**Closed forms.** On the whole line, u(x, t) = ∫ G(x − s, t)·f(s) ds for a starting profile f. On a rod of length L with both ends held at 0, the mirror helices e^(±ikx) add to a flat sine, and only k = nπ/L fits:

```latex
u(x,t) = \sum_{n \ge 1} b_n \sin\!\left(\tfrac{n\pi x}{L}\right) e^{-(n\pi/L)^2 t}
```

## 4. Wave and transport: the empty corner

**Steps 1 to 4.** The rule b² = c²a² factors as (b − ca)(b + ca) = 0, so the wave equation is two transport equations at once. b = −ca gives e^(a(x − ct)), and adding over a gives any shape sliding right; b = +ca gives shapes sliding left:

```latex
u(x,t) = F(x - ct) + H(x + ct)
```

A twist e^(ik(x − ct)) is a helix spinning at rate ck, which is the same as sliding at speed c without fading.

**The empty corner, the framework's cleanest derivation.** Step along the light-cone directions ξ = x − ct and η = x + ct, each with its own pocket. The wave operator becomes a pure mixed partial:

```latex
\partial_t^2 - c^2 \partial_x^2 = -4c^2\, \partial_\xi \partial_\eta
```

So the wave equation says one thing: **the corner of the step square is empty.** Changes along ξ and along η combine by plain addition, with no ab term, so u is a function of ξ plus a function of η. That is the formula above.

It holds for finite steps too. Take any parallelogram whose sides run along the two light-cone lines, with corners A, B, C, D in order. Then

```latex
u(A) + u(C) = u(B) + u(D)
```

Proof: integrate u\_ξη = 0 over the parallelogram. The fundamental theorem of calculus, once per direction, leaves the four corners with alternating signs. This is the mult-add square with its corner set to zero: the far corner is the two side changes added, nothing more.

**d'Alembert's formula** (checked symbolically). With starting shape f and starting speed g, the two slides share the work:

```latex
u(x,t) = \frac{f(x - ct) + f(x + ct)}{2} + \frac{1}{2c} \int_{x - ct}^{x + ct} g(s)\, ds
```

On a string of length L with fixed ends, the mirror helices again add to sines, now turning in time instead of fading:

```latex
u(x,t) = \sum_{n \ge 1} \sin\!\left(\tfrac{n\pi x}{L}\right)\left(A_n \cos\tfrac{n\pi c t}{L} + B_n \sin\tfrac{n\pi c t}{L}\right)
```

## 5. Laplace: the wave turned a quarter turn

**Steps 1 to 4.** The rule a² + b² = 0 gives b = ±ia, so u = e^(a(x + iy)) = e^(az) with z = x + iy, or the same with z̄ = x − iy. Adding over a gives any function of z, and the real part of any such function is a solution: x² − y² from z², x³ − 3xy² from z³, e^x·cos y from e^z (all checked).

**Same empty corner, with i.** Put ct = iy in the wave equation and it becomes Laplace's. The light-cone lines x ± ct become x ± iy:

```latex
\partial_x^2 + \partial_y^2 = 4\, \partial_z \partial_{\bar z}
```

Laplace's equation says the z, z̄ corner is empty, so a solution is a function of z plus a function of z̄. On a disc or any region without holes, the real solutions are exactly the real parts of functions of z. Wave and Laplace are one zero-corner rule; i decides whether the light cone lies in the plane or is turned out of it.

**Picture.** The twist e^(ikz) = e^(ikx)·e^(−ky) is a helix along an edge whose radius dies off like e^(−ky) as you move away. Tight wiggles on a boundary fade within about one wavelength, at rate k rather than heat's k².

**Closed form on a disc.** On the unit disc the twists are Re zⁿ = rⁿ cos nθ and Im zⁿ = rⁿ sin nθ, and weighting them by the boundary values f gives Poisson's formula (checked harmonic):

```latex
u(r,\theta) = \frac{1}{2\pi}\int_0^{2\pi} \frac{1 - r^2}{1 - 2r\cos(\theta - \varphi) + r^2}\, f(\varphi)\, d\varphi
```

At the centre, r = 0, it says u is the average of f around the circle: the mean-value property.

## 6. Schrödinger: heat with its step turned a quarter turn

Units: ħ = 1 and mass ½, so the free equation is i·ψ\_t = −ψ\_xx.

**Steps 1 to 4.** The rule b = ia² with a = ik gives

```latex
\psi(x,t) = e^{ikx - ik^2 t}
```

The same k² as heat, multiplied by i: instead of shrinking the helix, it turns it. Tight twists spin fast and never fade.

**The Euler walk, proven.** One small time step multiplies a twist by 1 − ik²·t/n, a mult-add of the sideways step −ik²t/n. So each mode evolves by

```latex
\left(\tfrac{-ik^2 t}{n}\right)^{\oplus n} \to e^{-ik^2 t} - 1
```

which is the theorem of the Euler doc with θ = −k²t, already proven there with the error bound 3θ²/(2n). Heat is the same walk with steps pointing straight in; Schrödinger's steps point sideways, so it circles. Check with k = 2, t = 0.5, so θ = −2:

| n | (1 − 2i/n)ⁿ |
| --- | --- |
| 10 | −0.4773 − 1.1191i |
| 100 | −0.4243 − 0.9278i |
| 1,000 | −0.4170 − 0.9111i |
| limit e^(−2i) | −0.4161 − 0.9093i |

**The free kernel** (checked symbolically, with √i = e^(iπ/4)). Replace t by it in the heat kernel:

```latex
K(x,t) = \frac{1}{\sqrt{4\pi i t}}\, e^{i x^2/(4t)}
```

The bell has become a chirp: its phase turns faster and faster away from the centre. Its total is the Cornu (Euler) spiral: walking along ∫ e^(is²) ds traces a spiral whose end-to-end span is √π, the bell's area, turned 45°.

**In a box** of width L: ψ = Σ c\_n sin(nπx/L)·e^(−i(nπ/L)²t). A bundle of twists near tightness k moves at speed 2k, twice the speed of a single twist, so wave packets spread.

## 7. Where the recipe stops

- **Variable coefficients.** With a coefficient that depends on position, like u\_t = (D(x)·u\_x)\_x, a step no longer just multiplies a twist: what it does depends on where you stand. Solutions need special functions (Bessel, Hermite, Airy) or numerics.
- **Nonlinear equations.** Products of twists mix tightnesses, e^(ax)·e^(a′x) = e^((a+a′)x), so sums of solutions stop being solutions and step 5 fails.
- **Shapes.** Closed forms need edges the twists can fit: lines, intervals, rectangles, discs, spheres. Irregular regions need numerics.
- **Rigor of the sums.** Single twists and the time walks are proven above. Adding infinitely many twists (the integrals and series) needs Fourier analysis for convergence; I used the standard results there, not new proofs.

## 8. A lead worth testing: solitons are mult-add with weighted corners

Two famous nonlinear equations still have closed forms, and both run the bridge E backwards: take a log.

**Burgers' equation** u\_t + u·u\_x = ν·u\_xx becomes the heat equation under u = −2ν·(log φ)\_x (the Cole–Hopf change). Two shock fronts that merge come from

```latex
\varphi = 1 + e^{\eta_1} + e^{\eta_2}, \qquad \eta_j = a_j x + \nu a_j^2 t
```

That is the mult-add square of e^(η₁) and e^(η₂) with its corner removed. Keeping the corner, (1 + e^(η₁))(1 + e^(η₂)), fails (checked: it leaves a residual near 0.67).

**The KdV equation** u\_t + 6u·u\_x + u\_xxx = 0 has two solitons that pass through each other, u = 2·(log τ)\_xx with

```latex
\tau = 1 + e^{\eta_1} + e^{\eta_2} + A_{12}\, e^{\eta_1 + \eta_2}, \quad \eta_j = k_j x - k_j^3 t, \quad A_{12} = \left(\frac{k_1 - k_2}{k_1 + k_2}\right)^2
```

(checked numerically, residual under 10⁻¹¹). With A₁₂ = 1 this would be exactly the lift of e^(η₁) ⊕ e^(η₂); the log would split into two separate solitons and nothing would interact. That version is not a solution (residual about 2.2). Three solitons use all eight corners of a cube, each corner weighted by the product of A\_ij over the pairs it contains (also checked, residual under 10⁻¹¹), and N solitons use the N-cube the same way.

| Corner weight | Equation | What the fronts do |
| --- | --- | --- |
| 1 | none | pass through, no interaction |
| between 0 and 1 | KdV | pass through, each jumping position |
| 0 | Burgers | merge into one |

The weight comes from the same kind of rule as steps 3 and 4. Writing KdV's rule as P(k, ω) = k(ω + k³) (Hirota's bilinear form), the corner weight is

```latex
A_{12} = -\frac{P(k_1 - k_2,\ \omega_1 - \omega_2)}{P(k_1 + k_2,\ \omega_1 + \omega_2)}
```

which works out to ((k₁ − k₂)/(k₁ + k₂))². This is Hirota's method (1971), so it is known. What makes it worth testing in your framework: a weighted mult-add, a ⊕\_A b = a + b + A·ab placed on the cube's corners, may give one geometric language for whole soliton families, with the equation's own rule P supplying the weights. A first test: write sine-Gordon's or KP's multi-soliton solutions as weighted cubes and see whether the pairwise rule still holds.

## 9. What is textbook and what may be fresh

| Result | Status |
| --- | --- |
| Exponential trial solutions and the rule P(a, b) = 0 | textbook (Euler, Fourier) |
| Heat kernel, d'Alembert, harmonic functions, Poisson, free Schrödinger kernel, separation of variables | textbook |
| Pascal's row becoming the heat kernel | textbook (de Moivre and Laplace; Einstein's 1905 Brownian motion) |
| Parallelogram rule for the wave equation | textbook |
| Laplace as the wave turned by i; Schrödinger as heat turned by i | known (analytic continuation, Wick rotation) |
| Soliton τ-functions with weights from P | known (Hirota) |
| A new closed form for any of these equations | none found |
| One recipe with one picture: derivatives as corners of a mult-add square, time as the Euler walk pointing in (fade) or sideways (spin), wave and Laplace as an empty corner, solitons as weighted corners | possibly fresh as a presentation |

For linear equations with constant coefficients the framework re-derives everything cleanly but cannot add formulas, because those equations are fully solved. Where it could matter is section 8: equations whose solutions are sums over cube corners.

The names and dates above (Ehrenpreis, Palamodov, Hirota, Cole–Hopf, Einstein, de Moivre, Laplace) are from memory and were not checked against the papers. Every formula marked checked was verified symbolically or numerically.
