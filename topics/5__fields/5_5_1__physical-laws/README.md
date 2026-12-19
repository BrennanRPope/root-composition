# Physical laws in Fused Mult-Add Algebra

**Tree [5.5.1-S](../../../docs/TREE.md)** · solid · 5 Fields, matter, heat, flow › 5.5 Against the data

Nov 24, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the page on claude.ai, so it can be read without access to that page. Written Nov 24, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (1) aren't copied; a line in brackets marks where each one was.

The recipe from [Common PDEs in Fused Mult-Add Algebra](../5_4_2__common-pdes/README.md) also derives the harmonic oscillator, special relativity, sound (including shock waves and plasma solitons), Maxwell's equations in empty space and the Dirac equation. Each law again comes down to one choice: which way the steps point, and what kind of unit they carry. Three pictures cover everything: a helix (oscillator, light), a hyperbola (relativity), and a turn that flips sign after one full circle (spin). None of the physics is new; Hestenes's spacetime algebra and Bondi's k-calculus already tell much of it this way. The real finding for the framework is that spin forces mult-add onto numbers that do not commute, and the operation survives that unchanged (section 6).

## The recipe, as used here

Guess a twist e^(bt), step it so every derivative lands in a corner as a factor, read off the rule, run time as an n-fold mult-add walk, then add twists. What is new here is the unit inside the step:

| Unit in the step | Squares to | Each step | Laws |
| --- | --- | --- | --- |
| i | −1 | turns, so the walk circles | oscillator, light, quantum phase |
| j | +1 | boosts, so the walk follows a hyperbola | special relativity |
| units that anticommute (γ₀, γ₁, …) | +1 or −1 | turns by half the angle | Dirac, spin |

## 1. Harmonic oscillator: a circle, and a helix in time

**The rule.** For x″ = −ω²x, the twist e^(bt) gives b² = −ω², so b = ±iω: every step points sideways.

**The picture.** Put position and speed into one number, z = x + i·v/ω. The operation becomes z′ = −iω·z (checked), so z(t) = z(0)·e^(−iωt): a circle in the position-speed plane, and a helix once time is drawn as a third axis. The energy ½(v² + ω²x²) = ½ω²|z|² is the circle's radius, so energy conservation is staying on the circle.

**The walk, and a famous numerical fact.** One time step is z → z + (−iωΔt)·z, the lift of a mult-add of −iωΔt, and the Euler doc's theorem says the walk lands on the circle. Its step 2 overshoot is why the simplest integrator (forward Euler) gains energy. After one period in n steps the radius is (1 + (2π/n)²)^(n/2):

| Steps per period | Radius after one period |
| --- | --- |
| 10 | 5.28 |
| 100 | 1.218 |
| 1,000 | 1.020 |

**Damping.** For x″ + 2γx′ + ω²x = 0 the rule is b² + 2γb + ω² = 0, so b = −γ ± i√(ω² − γ²). The step points partly inward and partly sideways: an inward spiral, a helix that shrinks, halfway between heat (inward) and Schrödinger (sideways). Closed form (checked):

```latex
x(t) = e^{-\gamma t}\left(A \cos \omega_d t + B \sin \omega_d t\right), \qquad \omega_d = \sqrt{\omega^2 - \gamma^2}
```

**Critical damping is a corner.** At γ = ω the two roots merge into b = −γ, and the missing second solution is t·e^(−γt) (checked). The framework says where it comes from: step b itself by a pocket h, and e^((b+h)t) = e^(bt) + h·t·e^(bt). The h-corner holds t·e^(bt). A double root of the rule always brings its corner along.

## 2. Special relativity: the same walk with j instead of i

**Swap one unit.** Replace i by j with j² = +1 (the split-complex numbers). In the n-fold mult-add of jφ/n the layers no longer turn a quarter turn each; they alternate j, 1, j, 1. Lifted:

```latex
1 + E(j\varphi) = e^{j\varphi} = \cosh\varphi + j \sinh\varphi
```

Even layers build cosh (time), odd layers build sinh (space).

**The boost walk.** A step 1 + jε moves a point (t, x) to (t + εx, x + εt), perpendicular in spacetime's geometry. Where the turning walk overshoots the circle by 1 + ε² per step, the boosting walk undershoots the hyperbola by 1 − ε², and both become exact in the limit. With φ = 1.2 (cosh 1.2 = 1.8107, sinh 1.2 = 1.5095):

| Steps n | t | x | t² − x² |
| --- | --- | --- | --- |
| 10 | 1.6922 | 1.4137 | 0.865 |
| 100 | 1.7978 | 1.4987 | 0.9857 |
| 1,000 | 1.8094 | 1.5084 | 0.99856 |

&#91;embedded content: rotation walk and boost walk · six steps each\]

The only change between the two panels is whether the unit in the step squares to −1 or +1; the first walk lands outside its curve, the second inside, and both close in as the steps shrink.

**The light-cone view.** In u = t − x and w = t + x (light speed 1), a boost multiplies w by k = e^φ and u by 1/k: it stretches one light line and squeezes the other, keeping the hyperbola u·w = 1. These are the same light-cone coordinates in which the wave equation's corner is empty, so the wave equation looks the same after every boost.

**Velocity addition is mult-add.** The Doppler factor k = √((1 + v)/(1 − v)) is what a boost multiplies by, so two boosts multiply their k's. Write d = k − 1, the Doppler excess, and boosts combine by mult-add:

```latex
d_{\text{total}} = d_1 \oplus d_2 = d_1 + d_2 + d_1 d_2
```

Example: v₁ = 0.6 has k = 2, d = 1; v₂ = 0.8 has k = 3, d = 2. Then 1 ⊕ 2 = 5, so k = 6 and v = (k² − 1)/(k² + 1) = 35/37 = 0.9459, exactly Einstein's (v₁ + v₂)/(1 + v₁v₂) (checked). This is Bondi's k-calculus in mult-add form.

**Energy: the rest is the lift's 1, motion is the corner layer.** A mass m moving at rapidity φ has E = m·cosh φ and p = m·sinh φ, so E² − p² = m² (light speed 1). The 1 of the lift is the rest energy m. The first even layer, mφ²/2, is the Newtonian kinetic energy ½mv² at low speed, where φ ≈ v:

| Speed v | Exact (γ − 1) per unit mass | ½v² |
| --- | --- | --- |
| 0.01 | 0.000050004 | 0.00005 |
| 0.1 | 0.005038 | 0.005 |
| 0.5 | 0.1547 | 0.125 |

## 3. Sound: compression waves, shocks and plasma solitons

**Quiet sound is the wave equation.** For small disturbances, air's density change ρ and velocity u obey ρ\_t + ρ₀·u\_x = 0 (mass is kept) and ρ₀·u\_t + c²·ρ\_x = 0 (pressure pushes). The twist (ρ, u) = (R, U)·e^(ikx + bt) turns these into two equations whose determinant must vanish:

```latex
\det\begin{pmatrix} b & ik\rho_0 \\ ikc^2 & \rho_0 b \end{pmatrix} = \rho_0\,(b^2 + c^2k^2) = 0 \;\Rightarrow\; b = \pm ick
```

That is the wave rule (checked): every twist slides at speed c, so every pitch travels at the same speed, which is why a tune still sounds like the same tune from across a field. The two signs are the two light-cone lines of the PDE doc, and along each one the combination u ± (c/ρ₀)ρ simply slides (the Riemann invariants). Sound is a compression wave, so the real disturbance is the helix's shadow on one axis: bunched air where the shadow is high, thinned air where it is low.

**The speed.** c² is how fast pressure rises as air is squeezed. Squeezing heats air, so the adiabatic value c = √(γp/ρ) applies: 343.2 m/s for air at sea level (γ = 1.4, p = 101,325 Pa, ρ = 1.204 kg/m³). Newton assumed constant temperature and got √(p/ρ) = 290 m/s, about 15% low; Laplace fixed it.

**Why distant thunder rumbles.** Viscosity and heat flow add a heat-like term, u\_tt = c²·u\_xx + ν·u\_xxt, with ν the combined diffusivity. The rule becomes b² + νk²·b + c²k² = 0, so b ≈ ±ick − νk²/2. Each twist slides like a wave and fades at heat's k² rate: the step points mostly sideways and a little inward, the damped oscillator's inward spiral. High pitches fade fastest, so only the low rumble of thunder arrives from far away. Check with c = 1 and ν = 0.02: fading rates 0.01, 0.25 and 4.0 at k = 1, 5 and 20.

**Loud sound steepens into shocks.** In a loud wave the crests are compressed, hotter air, so they travel faster than the troughs and catch up: the front steepens. Riding along with the sound, the disturbance v obeys Burgers' equation, v\_t + v·v\_x = ν·v\_xx, where v·v\_x is the steepening and ν·v\_xx the same thermal smoothing as above. Cole–Hopf, the bridge E run backwards, turns it into the heat equation:

```latex
v = -2\nu\,\frac{\partial}{\partial x}\log\varphi, \qquad \varphi_t = \nu\,\varphi_{xx}
```

Here the twists are real, φ = e^(ax + νa²t), so they grow or shrink instead of spinning. One twist added to 1 gives a single shock:

```latex
\varphi = 1 + e^{ax + \nu a^2 t} \;\Rightarrow\; v = -\nu a\Big(1 + \tanh\tfrac{ax + \nu a^2 t}{2}\Big)
```

This is a smooth step from −2νa down to 0, about 2/|a| wide, moving at speed −νa: exactly the average of the two sides (checked: with ν = ⅓ and a = −2 the step runs from 4/3 to 0 at speed 2/3). That average-speed rule is the classical shock condition (Rankine–Hugoniot), here falling out of a single twist. Two shocks come from 1 + e^(η₁) + e^(η₂), the mult-add square with its corner removed, and they merge into one.

**The sharp-shock limit is a maximum.** As ν shrinks, ν·log(e^(f/ν) + e^(g/ν)) tends to max(f, g) (checked: at ν = 0.01 they agree to every printed digit). The shock fronts sit where the largest term changes hands, the creases of a max. In this limit adding exponentials becomes taking a maximum and multiplying becomes adding (max-plus, or tropical, algebra), so the framework's lift has a sharp-edged shadow that describes ideal shocks.

**Plasma sound carries solitons.** In a plasma, ion-acoustic waves have the rule ω = c\_s·k/√(1 + k²λ²), with λ the Debye length. For long waves this is ω ≈ c\_s·k(1 − k²λ²/2) (checked: at kλ = 0.1, 0.099504 against 0.0995), so tight twists spin a little slower and fall behind. That lag spreads a wave while loudness steepens it, as in air. When the two balance, small waves obey the KdV equation u\_t + 6u·u\_x + u\_xxx = 0, and a hump that neither spreads nor breaks travels intact:

```latex
\tau = 1 + e^{kx - k^3 t} \;\Rightarrow\; u = 2\,\partial_x^2 \log\tau = \frac{k^2}{2}\,\mathrm{sech}^2\!\Big(\frac{kx - k^3 t}{2}\Big)
```

Taller solitons are narrower and faster: height k²/2, speed k². Two of them use the weighted square from the PDE doc, τ = 1 + e^(η₁) + e^(η₂) + A₁₂·e^(η₁ + η₂), with A₁₂ = ((k₁ − k₂)/(k₁ + k₂))².

**The corner weight is the jump.** When two solitons pass through each other, the log of the corner weight becomes a jump in position: the taller one lands ln(1/A₁₂)/k₁ ahead of where it would have been, the shorter one ln(1/A₁₂)/k₂ behind. Check with k₁ = 1.5 and k₂ = 1, so A₁₂ = 0.04: predicted jumps 2.146 forward and 3.219 back; the tracked peaks jumped 2.146 and 3.219. In the lift, multiplying a corner by A is the same as sliding it by ln A, so the weighted corner and the collision's jump are one fact. Ion-acoustic solitons, including two passing through each other, were seen in laboratory plasmas around 1970.

## 4. Maxwell's equations: light is a helix

**Four equations become one.** In empty space with light speed 1, combine the fields into F = E + iB. Faraday's and Ampère's laws are the imaginary and real parts of a single equation, and the two divergence laws become one (checked):

```latex
\frac{\partial F}{\partial t} = -i\, \nabla \times F, \qquad \nabla \cdot F = 0
```

**The rule.** Try F = F₀·e^(ikz + bt), a twist along the beam. The curl becomes ik times the cross product with the beam direction ẑ, so b·F₀ = k·(ẑ × F₀), with F₀ across the beam. Across the beam, ẑ × is a quarter turn, with turning factors ±i (checked). So b = ±ik: every twist spins at rate k, and light moves at speed 1, all colours together, as in the wave equation.

**The picture.** The two turning directions are the two circular polarizations. One of them (checked against all four laws):

```latex
E = \big(\cos(kz - kt),\ \sin(kz - kt),\ 0\big), \qquad B = \hat z \times E
```

At one instant, the tip of E traces a helix along the beam; at one place, it turns in a circle. B is E turned a quarter turn about the beam, and that quarter turn is the i in E + iB.

**Is light a helix all the way through?** Circularly polarized light is exactly a helix, left- or right-handed. Linear polarization is two opposite helices added, the way mirror helices add to a flat sine in the PDE doc. Photons come in exactly these two handednesses. Each field component also obeys the wave equation, so Maxwell's rule is the PDE doc's wave rule with c = 1.

**Why the i works.** In 3D geometric algebra the unit volume I = e₁e₂e₃ squares to −1 and commutes with everything, so it can stand in for i. Written with I, all four of Maxwell's equations (with charges and currents) are one equation, ∇F = J (Hestenes).

## 5. The Dirac equation: factoring the hyperbola

**The question.** Relativity's energy rule E² = p² + m² is a hyperbola (the Klein–Gordon equation). In the PDE doc the wave rule factored into two lines, giving two simple first-order equations. Dirac asked whether E² − p² − m² factors the same way. With ordinary numbers it does not. It does with units that anticommute: γ₀² = 1, γ₁² = −1 and γ₀γ₁ = −γ₁γ₀. The cross terms then cancel:

```latex
(\gamma_0 E - \gamma_1 p)^2 = E^2 - p^2, \qquad (\gamma_0 E - \gamma_1 p - m)(\gamma_0 E - \gamma_1 p + m) = E^2 - p^2 - m^2
```

**The equation and its rule.** In one space dimension, 2×2 matrices do it: γ₀ = σx and γ₁ = iσy (checked). The Dirac equation is (iγ₀∂t + iγ₁∂x − m)ψ = 0. The twist ψ = u·e^(i(px − Et)) turns it into (γ₀E − γ₁p − m)u = 0, which has a solution exactly when E² = p² + m² (checked: with p = 0.75 and m = 1, the determinant is 0 at E = 1.25 and 0.35 at E = 1.1).

**The picture.** The twist spins at rate E = √(p² + m²), never slower than m, even at rest. At low speed E ≈ m + p²/(2m), and the extra spin rate p²/(2m) is exactly the Schrödinger rule from the PDE doc (which used mass ½). Schrödinger's equation is the slow-motion corner layer of the relativistic one.

**Spin's sign flip is Euler's identity.** A rotation by angle θ acts on a spinor through R = e^(−Iθ/2), half the angle. After one full turn, θ = 2π, R = e^(−iπ) = −1. A vector turned by the same rotation comes back, because it is turned by R on both sides and the signs cancel; the spinor itself comes back flipped, and needs two full turns to return (checked: 2π gives −1, 4π gives +1). Built as a mult-add walk of n small half-turns, the rotor hits the Euler doc's numbers: −1.0506 at n = 100 and −1.0049 at n = 1,000.

## 6. What spin asks of the framework

Mult-add as defined so far is commutative, but Dirac's units and 3D rotations are not. The operation a ⊕ b = a + b + ab works unchanged for numbers that do not commute (matrices, quaternions, Clifford algebras). It stays associative and the lift 1 + a still turns it into multiplication; only the order now matters (checked with Pauli matrices: associative yes, commutative no). This is the circle operation of noncommutative ring theory (Jacobson), so it is an extension, not a break. The natural next step: build 3D rotations as mult-add walks of small rotor steps, where spinors fall out as the half-angle walk.

## 7. What is textbook and what may be fresh

| Result | Status |
| --- | --- |
| Oscillator as a circle in phase space, damping roots, t·e^(−γt) | textbook |
| Forward Euler gaining energy | textbook numerical analysis |
| Boosts as hyperbolic turns, rapidity, split-complex numbers | known (Minkowski 1908) |
| Velocity addition as multiplying Doppler factors | known (Bondi's k-calculus) |
| E + iB and light as circular helices | known (Riemann–Silberstein, standard optics) |
| Maxwell as one equation, Dirac in real geometric algebra | known (Hestenes's spacetime algebra, 1966) |
| Spinors flipping sign after a full turn | textbook |
| Linear sound, Laplace's adiabatic speed, absorption growing with pitch squared | textbook (Newton, Laplace, Stokes) |
| Burgers' equation for loud sound, Cole–Hopf, the tanh shock, the average-speed rule | known (Burgers; Cole and Hopf, 1950s; Lighthill) |
| Sharp shocks as the max-plus limit of a log of exponentials | known (Maslov, tropical geometry) |
| Ion-acoustic KdV solitons and their collision jumps | known (Washimi and Taniuti 1966; lab plasmas about 1970; Hirota) |
| New physics or a new law | none |
| i versus j as the one switch between rotation and boost, with overshooting and undershooting walks; velocity addition as mult-add of the Doppler excess; kinetic energy and Schrödinger as the corner layer of the relativistic rule; the spinor flip as the Euler walk in half steps; a soliton collision's jump as the log of its corner weight | possibly fresh as a presentation |

The framework re-tells these laws compactly and geometrically; it does not predict anything new here. Its most useful demand is section 6: to reach spin and 3D rotation it must become noncommutative, which the circle operation already allows.

The names and dates above (Hestenes, Bondi, Silberstein, Minkowski, Jacobson, Newton, Laplace, Stokes, Burgers, Cole, Hopf, Lighthill, Maslov, Washimi, Taniuti, Ikezi) are from memory and were not checked against the sources. Every formula marked checked was verified symbolically or numerically.
