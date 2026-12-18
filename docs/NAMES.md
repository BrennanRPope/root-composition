# DRAFT · Names and their sources

*DRAFT, Nov 29, 2026. This is the credit glossary the 1.0 checklist asks for (ROADMAP item 4). It maps every name the
project uses to its standard name and its first source, and marks plainly the few names that are ours.*

**One system.** Brennan's rule (Nov 29): "I want to keep much of the affine terms so that they are part of a consistent
system." So this page is ordered by the geometry the names come from. The affine geometry of the line comes first,
because the circle operation is composition of affine maps. Its projective completion is next, then Blaschke's affine
differential geometry, then the logarithms and heights built on top. Counting and statistics names come last. Where a
name sits outside affine geometry, its row says which field it comes from.

Four switches to standard names are still open and are not applied here: f₊ for transport, Lₖ for "bend", a′ for
"way back" and "class" for "country" (operations catalog, Nov 25).

Names that also mean something else elsewhere are on [NAMING-COLLISIONS.md](NAMING-COLLISIONS.md). Which claims are
known and which are ours is on [the running tally](KNOWN-VS-NEW.md). The full list of moves, with checks and use
counts, is in the [operations catalog](../topics/0__trunk/0_1_3__operations-catalog/README.md).

The "Ours?" column says **known** when both the idea and the name are in print, **symbol ours** when the map is known
and only our shorthand is new, and **ours** when nothing was found after searching. "Ours" means only that nothing
turned up when we searched. It is not a claim that nobody has it.

## 1. The affine line: the circle operation and its moves

The core operation a ∘ₖ b = a + b + k·ab is composition of the affine maps T_a(x) = (1 + ka)x + a, which all scale about one
centre, the wall −1/k. In school letters, T_a is the line y = m·x + b with slope m = 1 + k·a and intercept b = a
([0.7](../topics/0__trunk/0_7__slope-intercept/README.md)). Every name in this section is a name for one of those maps or
for how they combine.

| Project term | Symbol | Standard name | First source | Ours? |
|---|---|---|---|---|
| circle operation (formerly mult-add) | a ∘ₖ b = a + b + k·ab; Lean ◯, ◯[k] | circle operation; quasi-regular product; the multiplicative formal group law | Perlis 1942; Jacobson 1945; mathlib `PreQuasiregular` | known |
| trace dial (was: homothety dial, renamed Dec 18, 2026) | k = (m − 1)/b, the slope of the dial line m = k·b + 1; the trace of multiplying by ε, with ε² = kε − d | homothety (homothety rate) on the line; dilatation | Chasles 1827 (the word); Artin 1957 (dilatations) | known |
| wall | −1/k; the line with slope m = 0, and the b-intercept of the dial line m = k·b + 1 | the centre of the homotheties; the absorbing (zero) element of ∘ₖ | standard monoid theory | known; the word "wall" is ours |
| slope, intercept | y = m·x + b; two lines stack to (m₁m₂, m₁b₂ + b₁) | slope-intercept form; the affine group of the line, the "ax + b group" (we write m because a names an element) | standard | known |
| translation | T_a(x) = (1 + ka)x + a, the line with m = 1 + ka and b = a, with T_a ∘ T_b = T_(a ∘ₖ b) | left translation; regular representation | standard group theory | known |
| way back | a′ = −a/(1 + ka) | quasi-inverse | Perlis 1942; Jacobson 1945 | known; the phrase "way back" is ours |
| lift | ℓₖ(x) = 1 + kx, the slope m of the element's line | the affine chart that turns ∘ₖ into multiplication; Jacobson's adjoint-group map a ↦ 1 + a | Jacobson 1945 | symbol ours |
| fuse | transport by x ↦ x − 1 | conjugation by a translation of the line | standard | word ours (the project's namesake) |
| rescale | x ↦ λx, moving (k, d) to (λk, λ²d) | homothety about 0; change of units | standard | known |
| mirror | x ↦ −x | rescale with λ = −1; the sign-convention switch between ring-theory texts | Divinsky; Coleman and Easdown | known |
| circle power | a^(∘ₖ n) = ((1 + ka)ⁿ − 1)/k | circle power; compound growth | standard | known |
| n-fold combine | ∘ₖ(a₁, …, aₙ) = Σ k^(m−1) e_m | weighted elementary symmetric sum; det(I + kA) coefficients | standard | known |
| order gap (torsion reading) | (m₁ − 1)b₂ − (m₂ − 1)b₁ between the two orders of two lines y = m·x + b; b₁b₂(k₁ − k₂) for two dials (written s₁c₂ − s₂c₁ with m = 1 + s, b = c on older pages) | commutator in the affine group | standard | known |

## 2. The projective line: the second dial and the slides

The determinant dial d takes the operation one step past affine geometry, to maps of the projective line that fix 0. These are
standard too, but they are projective, not affine, so they are listed here and not in section 1.

| Project term | Symbol | Standard name | First source | Ours? |
|---|---|---|---|---|
| determinant dial (the plane law's second dial) | d, in (a + b + k·ab)/(1 − d·ab) | the second coefficient of a rational formal group law | Coleman and McGuinness 1991 | known |
| slide | σ_c(x) = x/(1 + cx), moving (k, d) to (k + 2c, d + kc + c²) | strict isomorphism of formal group laws; a Möbius map fixing 0 | Coleman and McGuinness 1991 | word ours |
| flip (weights ↔ probabilities) | φₖ(x) = x/(1 + kx), carrying ∘ₖ to ∘₋ₖ | the slide σ_k; odds ↔ probability at k = ±1; Tsallis additive duality | Tsallis literature (Naudts and others) | symbol ours |
| classes ("countries" on older pages) | sign of Δ = k² − 4d | isomorphism classes of the two-dial laws: plain +, velocity addition, tangent addition | Coleman and McGuinness 1991 | known |

The flip is the slide with c = k, so φₖ and σ_k are one map with two names.

## 3. Affine differential geometry: the shape dials and the readings

These come from Blaschke's affine differential geometry (1923), the geometry where straight lines and areas are kept
and lengths and angles are not. The rule from the [affine names write-up](../topics/0__trunk/0_1_4__affine-names/README.md) holds here:
**dials are inputs, readings are outputs only.**

| Project term | Symbol | Standard name | First source | Ours? |
|---|---|---|---|---|
| discriminant (reading) | Δ = k² − 4d | discriminant of the form x² + kxy + dy² | standard | known |
| curvature (reading) | −Δ/4 = d − k²/4 | affine curvature of the conic | Blaschke 1923 | known |
| ℓp exponent (formerly the roundness dial) | p | the ℓp (Lamé, Minkowski) exponent; Blaschke's affine geometry has no name for it | Lamé 1818; Minkowski 1896; Riesz 1910 | known |
| cubic form (formerly the shape dial) | C | Fubini–Pick cubic form | Fubini and Pick, 1910s; Țițeica 1908 (affine spheres) | known |
| Pick invariant (reading) | J | Pick invariant | Pick | known |
| holonomy (reading, formerly "twist") | ω | holonomy | standard differential geometry | known |

## 4. Logarithms, heights and rungs

| Project term | Symbol | Standard name | First source | Ours? |
|---|---|---|---|---|
| transport | f₊(∗)(a, b) = f(f⁻¹a ∗ f⁻¹b) | transport of structure; conjugation; quasi-sum with generator f | Bourbaki; Aczél 1948 | known |
| logarithm ("bend", "ruler" and "flat coordinate" on older pages) | Lₖ(x) = log(1 + kx)/k; L_(k,d) | logarithm of the formal group law | standard formal group theory | known |
| k-log, k-exp | (xᵏ − 1)/k; (1 + kx)^(1/k) | Box–Cox transform; Tsallis q-logarithm and q-exponential with q_T = 1 − k | Box and Cox 1964; Tsallis 1988 | known |
| rung n | H_n read through x ↦ 1 + x | hyperoperations; the standard word for the index is "rank" | Goodstein 1947 | known |
| height flow | E^t, with E(x) = eˣ − 1 | regular (fractional) iteration; the Abel function is the Fatou coordinate | Kneser 1950; Szekeres 1958; Écalle | known |
| height-s operation (formerly B_s) | a +⁽ˢ⁾ b = E^s(E^(−s)a + E^(−s)b) | none found; the nearest prior work is Bennett's commutative hyperoperations | Bennett 1915 (nearest) | ours |
| climb a rung | E₊(∗), with +⁽ˢ⁺¹⁾ = E₊(+⁽ˢ⁾) | conjugation by E; Bennett climbs the same way with exp | Bennett 1915 | known move |
| hypernatural logarithm and exponential | lnₛ, expₛ | the natural log and exp at every height, one family continuous in height | none | name ours; it clashes with the hypernatural numbers *ℕ of nonstandard analysis (see the [naming review](../topics/9__reviews/9_4_2__naming-review/README.md)) |

## 5. Counting, chance and size

| Project term | Symbol | Standard name | First source | Ours? |
|---|---|---|---|---|
| k on a measure | A + B + k·AB | Sugeno λ-measure | Sugeno 1974 | known |
| the k ↔ −k flip on entropies | q_T ↔ 2 − q_T | Tsallis additive duality | Tsallis literature (Naudts and others) | known |
| odds (one per element) | t, with chance t/(1 + t) | odds | standard | known |
| determinantal row at k = α | | α-determinantal point processes | Shirai and Takahashi 2003 | known |
| primon row | | primon gas | Julia 1990; Spector 1990 | known |
| copies allowed, crowding | | Gentile statistics; Haldane–Wu exclusion statistics | Gentile 1940; Haldane 1991; Wu 1994 | known |
| exponential tilt | reweight outcome N by t^N | exponential tilting | Esscher 1932 | known |
| similarity ratio (one per piece) | r | similarity ratio | Hutchinson 1981; Moran 1946 | known |
| zoom | Σ rᵢ^s = 1, dimension D | Moran's equation; complex dimensions | Moran 1946; Lapidus and van Frankenhuijsen 2013 | known |
| order dial | q, in yx = q·xy | the quantum plane | standard quantum-group theory | known |

## Plain words, mapped once

- **dial:** a parameter. The base dials are the only inputs (`topics/0__trunk/0_1_4__affine-names/`).
- **reading:** an invariant computed from the dials, used as an output only.
- **wall:** the centre −1/k, the absorbing element (section 1).
- **way back:** the quasi-inverse (section 1).
- **rung:** a hyperoperation's rank (section 4).
