# Euler's identity through mult-add

**Tree [0.3.4-S](../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.3 Constants out of the operation

Nov 24, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from Brennan's page on claude.ai, so it can be read without access to that page. Written Nov 24, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (1) aren't copied; a line in brackets marks where each one was.

Mult-add the tiny step iπ/n to itself n times and the result closes in on −2 as n grows; lifted back by adding 1, that is e^(iπ) = −1. The proof uses only Pythagoras, Bernoulli's inequality and two facts about arcs (an arc is longer than its chord and shorter than its tangent): no power series and no derivatives. The method is the classical compound-interest proof; the fresh part is reading every step as one mult-add.

## 1. The framework

**Mult-add.** For any two complex numbers a and b:

```latex
a \oplus b = a + b + ab
```

It is commutative and associative, 0 does nothing (a ⊕ 0 = a), and it hides an ordinary product:

```latex
1 + (a \oplus b) = (1 + a)(1 + b)
```

Call L(a) = 1 + a the lift, and x ↦ x − 1 the map back. The lift turns mult-add into multiplication; the map back undoes the lift, so you can always get back to where you were.

**Its inverse.** To undo "⊕ a", solve a ⊕ b = c for b:

```latex
c \ominus a = \frac{c - a}{1 + a}, \qquad a \neq -1
```

Check: a + (c − a)/(1 + a) + a(c − a)/(1 + a) = a + (c − a) = c. The one number you cannot undo is −1, the lift of 0, playing the role 0 plays for multiplication.

**Structured numbers.** Mult-add n inputs a₁, …, aₙ and expand: you get every product of a nonempty set of inputs, one term per corner of an n-cube (all but the corner at the origin). Group the terms by how many inputs they multiply:

```latex
a_1 \oplus \cdots \oplus a_n = s_1 + s_2 + \cdots + s_n, \qquad s_k = \sum_{i_1 < \cdots < i_k} a_{i_1} a_{i_2} \cdots a_{i_k}
```

Layer s\_k collects the corners k steps from the origin: three inputs give layers of 3, 3 and 1 corners (a cube), four give 4, 6, 4 and 1 (a tesseract). A structured number is the list of layers s = (s₁, s₂, …), and its value V(s) = s₁ + s₂ + ⋯ is the map back to an ordinary number. Two structured numbers mult-add layer by layer:

```latex
(s \oplus t)_k = s_k + t_k + \sum_{i + j = k} s_i \, t_j
```

The value respects this, V(s ⊕ t) = V(s) ⊕ V(t), because multiplying out (s₁ + s₂ + ⋯)(t₁ + t₂ + ⋯) gives exactly those cross terms. The layer version can always be undone, even where the value version cannot: t₁ = −s₁, then each later layer t\_k = −s\_k − Σ s\_i t\_j over i + j = k (i, j ≥ 1), one layer at a time. The list of layers may run on forever.

**Equal inputs.** Mult-adding a with itself n times (written a^⊕n) gives (1 + a)ⁿ − 1, and layer k holds C(n, k) equal corners, each worth aᵏ. Those counts are the rows of Pascal's triangle.

**The exponential.** Define

```latex
E(z) = \lim_{n \to \infty} \left(\tfrac{z}{n}\right)^{\oplus n}, \qquad e^{z} = 1 + E(z) = \lim_{n \to \infty} \left(1 + \tfrac{z}{n}\right)^{n}
```

For real z this is the familiar e^z (Bernoulli's compound interest), so it is the right meaning of e^(iπ). For imaginary z the limit itself is the definition, and the proof below shows the limit exists.

## 2. What the proof assumes

1. **Multiplying is stretch and turn.** Multiplying by a number at distance r from 0 and angle α stretches every distance from 0 by r and turns everything by α (similar triangles). Lengths multiply, angles add.
2. **Angle is arc length.** The point on the unit circle reached by walking an arc of length t from 1 is u(t) = cos t + i sin t. π is half the circle's circumference, so u(π) = −1.
3. **An arc sits between sine and tangent.** For 0 < x < π/2: sin x < x < tan x. (A triangle inside a sector inside a bigger triangle, with areas ½ sin x, ½ x and ½ tan x.)
4. **A chord is shorter than its arc.** |u(s) − u(t)| ≤ |s − t|.
5. **Bernoulli's inequality.** (1 − y)ⁿ ≥ 1 − ny for 0 ≤ y ≤ 1 and whole n ≥ 1 (induction: multiply both sides by 1 − y).

## 3. The theorem and its proof

**Theorem.** For every real θ, (iθ/n)^⊕n → u(θ) − 1 as n → ∞. With θ = π: (iπ/n)^⊕n → −2, so e^(iπ) = −1.

Lift it: P\_n = 1 + (iθ/n)^⊕n = (1 + iθ/n)ⁿ, and the claim becomes P\_n → u(θ). Take θ > 0 first, fix n, and write t = θ/n.

**Step 1: one step is a small right triangle.** The number w = 1 + it is the far corner of a right triangle with legs 1 and t. Call its hypotenuse r = √(1 + t²) and its angle at 0 α, so tan α = t, sin α = t/r and 0 < α < π/2. By fact 1, n steps put P\_n at distance R\_n = rⁿ and angle A\_n = nα:

```latex
P_n = R_n \, u(A_n)
```

**Step 2: the stretch dies away.** Pythagoras gives (r − 1)(r + 1) = t², and r + 1 ≥ 2, so 1 ≤ r ≤ 1 + t²/2: each step overshoots the circle by at most half the square of its length. For y ≥ 0 with ny < 1, (1 + y)(1 − y) ≤ 1 and Bernoulli give (1 + y)ⁿ ≤ (1 − y)⁻ⁿ ≤ 1/(1 − ny). Take y = θ²/(2n²); then for n > θ²/2:

```latex
0 \le R_n - 1 \le \frac{\theta^2}{2n - \theta^2}
```

**Step 3: the turns add up to θ.** Use fact 3 with x = α. From α < tan α = t, A\_n < θ. From α > sin α = t/r ≥ t/(1 + t²/2) ≥ t(1 − t²/2) (since 1/(1 + y) ≥ 1 − y), multiplying by n:

```latex
0 < \theta - A_n < \frac{\theta^3}{2n^2}
```

**Step 4: put them together.** Go from P\_n to u(θ) in two legs: straight in to the circle, then along the circle.

```latex
|P_n - u(\theta)| \le |R_n u(A_n) - u(A_n)| + |u(A_n) - u(\theta)| \le (R_n - 1) + (\theta - A_n)
```

The second leg uses fact 4. For n ≥ θ and n ≥ θ², we have 2n − θ² ≥ n and θ³/(2n²) ≤ θ²/(2n), so

```latex
|P_n - u(\theta)| \le \frac{3\theta^2}{2n}
```

Given any ε > 0, pick a whole number N larger than θ, θ² and 3θ²/(2ε). Every n ≥ N then has |P\_n − u(θ)| < ε. So P\_n → u(θ), and mapping back, (iθ/n)^⊕n → u(θ) − 1.

**Other θ.** θ = 0 is immediate: both sides are 0. For θ < 0, each factor 1 + iθ/n is the mirror image, across the real line, of 1 + i|θ|/n, so the whole walk is the mirror of the walk for |θ|, and u(θ) is the mirror of u(|θ|).

**Step 5: θ = π.** u(π) = −1 by fact 2, so (iπ/n)^⊕n → −2, and

```latex
e^{i\pi} = 1 + (-2) = -1, \qquad e^{i\pi} + 1 = 0
```

The bound is concrete: for n ≥ 10 (which is at least π²), P\_n lies within 3π²/(2n), under 15/n, of −1.

| n | P\_n = (1 + iπ/n)ⁿ | Distance from −1 | Proven bound 3π²/(2n) |
| --- | --- | --- | --- |
| 1 | 1 + 3.142i | 3.72 | needs n ≥ 10 |
| 2 | −1.467 + 3.142i | 3.18 | needs n ≥ 10 |
| 4 | −2.321 + 1.204i | 1.79 | needs n ≥ 10 |
| 10 | −1.593 + 0.156i | 0.614 | 1.48 |
| 100 | −1.0506 + 0.0011i | 0.0506 | 0.148 |
| 1,000 | −1.0049 + 0.00001i | 0.0049 | 0.0148 |
| 10,000 | −1.0005 + 0.0000001i | 0.00049 | 0.00148 |

Nearly all of the remaining distance is overshoot (step 2); the angle is already right to within θ³/(2n²).

*Dec 11, 2026.* The same proof is written again in proof moves, as a helix (stretches multiply, turns add), in [showcase round 8](../../9__reviews/9_2_5__proof-moves/9_2_5_2__showcase/README.md#round-8-eulers-identity-reworked-in-moves-dec-11). Read by size and turn, it needs neither step 4's triangle inequality nor chord ≤ arc. This proof stays as it is.

## 4. The pictures

**The walk of tiny turns.** Each mult-add step is S\_k = S\_(k−1) ⊕ iθ/n = S\_(k−1) + iθ/n + S\_(k−1)·(iθ/n). Lifted, P\_k = P\_(k−1) + (iθ/n)·P\_(k−1): a step of length θ/n times your distance from 0, at right angles to the line back to 0. A walk that always steps sideways to where it stands goes around a circle.

&#91;embedded content: the walk 1, w, w², … with w = 1 + iπ/n · n = 4, 8, 32\]

The add part alone would give n · iθ/n = iθ: straight up the tangent line at 1, to 1 + iπ. The mult part, the cross terms, bends that straight push onto the circle. Euler's identity says a straight push of length π, together with all of its own cross terms, lands exactly halfway around.

**The cube, layer by layer.** With all n inputs equal to iπ/n, layer k holds C(n, k) corners, each worth (iπ/n)ᵏ. Each layer points a quarter turn further than the last (i, −1, −i, 1, …), the turning you pictured as a helix, and as n grows each layer's size C(n, k)(π/n)ᵏ settles to πᵏ/k!.

| Layer k | Direction | Size at n = 100 | Size as n grows |
| --- | --- | --- | --- |
| 1 | up (i) | 3.142 | π = 3.142 |
| 2 | left (−1) | 4.886 | π²/2 = 4.935 |
| 3 | down (−i) | 5.014 | π³/6 = 5.168 |
| 4 | right (+1) | 3.820 | π⁴/24 = 4.059 |
| 5 | up (i) | 2.304 | π⁵/120 = 2.550 |
| 6 | left (−1) | 1.146 | π⁶/720 = 1.335 |

Laid end to end, the layers make a square spiral of right-angle turns that winds in on −2. That limit list is the usual power series of e^(iπ) − 1, showing up here as Pascal layers rather than derivatives. The proof in section 3 does not use it: turning the layer picture into a proof needs one more step (swapping the limit in n with the infinite sum of layers), which is standard but not done here.

## 5. What is known, and what may be fresh

- **Known: the circle operation.** a + b + ab is the circle composition of ring theory (Jacobson's quasi-regular elements), and a ↦ 1 + a is the standard map that turns it into multiplication.
- **Known: the proof.** Defining e^z as the limit of (1 + z/n)ⁿ goes back to Euler (1748) and Bernoulli's compound interest. The stretch-and-turn argument is a textbook proof; Needham's Visual Complex Analysis tells it this way.
- **Known: the square spiral** of the series, and layer k tending to xᵏ/k!.
- **Possibly fresh, as presentation:** reading every compounding step as one mult-add, so push and turn are one operation; and the cube as the one object behind two classical proofs. Collapse the cube one step at a time and you get the turning proof; sort its corners by depth and you get the series.
- **Not new math:** the layer-level inverse that never fails is the inverse of a formal power series with constant term 1.
- **What the rigor rests on:** facts 2 to 4 rest on arc length and area, which a fully formal treatment defines with limits. Every geometric proof that sin x/x → 1 leans on the same foundation.

The references to Euler, Jacobson and Needham are from memory and were not checked against the books.
