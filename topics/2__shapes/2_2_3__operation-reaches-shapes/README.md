# The operation reaches the shapes the knobs missed

**Tree [2.2.3-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

*Nov 29 2026. Not versioned, not proved in Lean. The question: "I'd like to reach those other useful shapes; that's something I've been trying to do this entire time." Follows on from [one system of knobs](../2_2_1__shape-knobs/README.md), which left Q⁵, K3 and the exotic spheres outside. Checks: `checks.py` → `checks_output.txt` (**10 / 10 pass**, under a second), numbers in `results.json`. Pictures: `figures.py` → `figures/f8`, `f9`.*

## The answer first

**Yes: the operation reaches Q⁵ and K3, through one new reading. The operation's k is the degree of the equation that cuts the shape out.** Compose −1 with itself under the operation at k = d, and you get that shape's Euler number. Then the dimension and the degree alone fix Q⁵'s twist list and K3's 22 × 22 grid, so neither needs to be typed in by hand.

1. **Euler numbers from the axioms.** Take a shape cut out by one equation of degree d in projective space, of dimension n. Its Euler number is [−1 composed n + 2 times at k = d] minus [the same at k = 0]. For K3 (n = 2, d = 4): −1, 2, −7, 20 at k = 4, against −1, −2, −3, −4 at k = 0, a gap of 24 (f8 A). This matches the textbook count for all 64 shapes with n, d from 1 to 8 (L2).
2. **One knob reaches a lot.** The same (n, d) grid holds the conics (d = 2, n = 1), the doughnut as a cubic curve, CP^n (d = 1), S²×S² (d = 2, n = 2), Q⁵ (d = 2, n = 5) and K3 (d = 4, n = 2) (f8 B). Curves of degree d have (d − 1)(d − 2)/2 holes (L3).
3. **Q⁵'s twist list.** Every cell sits on the one below with a 1, except where the middle is crossed, and there it is d. CP⁵ is (1, 1, 1, 1, 1); Q⁵ is (1, 1, 2, 1, 1). This matches the known rings for Q³, Q⁵ and Q⁷ (f8 C, L4).
4. **K3's grid.** Its size is χ − 2 = 22, its signature is (4 − d²)d/3 = −16, and it is "even" because d is even. A known theorem (Serre's classification) says those three facts leave exactly one grid, −E8 ⊕ −E8 ⊕ 3H, the same grid built by hand on the last page. The same recipe gives CP²'s [1], S²×S²'s 2 × 2 grid and the cubic surface's 7 × 7 grid (f9 A, L5).
5. **The knobs fold, and three of the four left are the operation** (f9 B).
   - **Product = the operation.** That is the rungs, as before.
   - **Degree d = the operation's k.** Items 1 to 4 above.
   - **Quotient = the operation with a fractional point.** Folding a shape by a group of size |G| multiplies the count by 1/|G|, which in the axioms is composing with 1/|G| − 1 (L8). This one knob absorbs holes (a g-hole surface is a sphere doubled over 2g + 2 cone points), the one-sided twists (Klein bottle, projective plane), the 3D gluing twists (lens spaces, Poincaré's space) and the cone angles (L7).
   - **Number system: real, complex, quaternion, octonion.** This is not the operation. It picks which projective spaces exist (CP², CP⁵, HP²), and a known theorem (Adams 1960) says there are only these four. It works like the repo's family pick.
6. **A correction to the last page: the exotic 7-spheres are reachable.** Brieskorn's equations z₁^(6k−1) + z₂³ + z₃² + z₄² + z₅² = 0, cut by a small sphere, give all 28 smooth 7-spheres as k runs from 1 to 28 (f9 C, L10). That takes a list of degrees, not one, and the class is read from the signature, since the Euler number can't see it.

**What still stays out:** every closed 4D shape at once. No finite system can do that, since telling 4D shapes apart is undecidable (Markov 1958). And some shapes want several k's at once: K3 can also be cut out by two equations (degrees 2 and 3), which this page doesn't build (L9).

**Does this open a lead? Yes, a real one.** Until now the operation's k was an abstract setting. Here it gets a concrete meaning, the degree of an equation, and that single reading puts the conics Brennan baked in, Q⁵ from the forces work, and K3 on the same knob, with exact checks. It also changes the operation's role from organising the knobs to being three of them. The honest limit: each identity here is a rewriting of known mathematics (Hirzebruch's hypersurface formula, the classification of unimodular grids, orbifold Euler numbers, Brieskorn spheres). So the new part is the fit with the framework, not new theorems. The step most worth taking next is several k's at once, which would cover K3's other equations and the Brieskorn spheres in one move.

![f8](figures/f8_degree_knob.png)

*f8. A: compose −1 with itself at k = 4 (red) and at k = 0 (grey). After four steps the gap is 24, K3's Euler number. B: every cell is one equation of degree d in dimension n, with its Euler number from the axioms. Green: the conics, the doughnut, Q⁵ and K3. C: how each cell of CP⁵ and Q⁵ sits on the one below. The only difference is one 2 where the middle is crossed, and that 2 is the degree.*

![f9](figures/f9_grids_and_knobs.png)

*f9. A: the gluing grid each degree builds from three numbers (size, signature, even or odd). d = 4 is K3's 22 × 22 grid. B: the last page's five knobs (left) fold into four (right). Three are the operation at different settings; the number-system pick is not. C: the 28 smooth 7-spheres around a ring, one for each k in Brieskorn's equation. Blue is the ordinary 7-sphere.*

## Checks

| | What it checks | Result |
|---|---|---|
| L1 | Composing a with itself m times under the operation gives ((1 + ka)^m − 1)/k | exact, 7 × 7 × 9 cases |
| L2 | Euler number of a degree-d shape = law at k = d minus law at k = 0, against the Chern-class count | 64 shapes, plus 11 textbook values |
| L3 | Degree-d curves have (d − 1)(d − 2)/2 holes | d = 1 to 8 |
| L4 | Twist list (1, …, d, …, 1); matches the known rings of Q³, Q⁵, Q⁷; cubic threefold's extra middle cells (b₃ = 10) | pass |
| L5 | Grid from (n = 2, d): size, signature, parity, then the classification; d = 4 equals the hand-built K3 grid | d = 1 to 6 |
| L6 | Kummer route: 4-torus folded by x → −x (16 cone points), each swapped for a sphere, gives 24 and b₂ = 22, but not the grid | pass |
| L7 | Holes, one-sided twists, lens spaces and Poincaré's space are quotients (Poincaré: SL(2,5), all 120 elements are commutator products) | pass |
| L8 | Quotient = the operation with factor 1/\|G\| − 1 | exact, 132 cases |
| L9 | K3 by two or three equations also gives 24 (needs several k's) | pass |
| L10 | Brieskorn: k = 1 to 28 gives 28 homotopy 7-spheres, one in each smooth class | pass |

## Already known vs new here

- **Already known:** the operation turning into multiplication via x → 1 + kx; Hirzebruch's Euler number and signature for hypersurfaces; the Lefschetz theorem and Poincaré duality behind the twist list; Serre's classification of indefinite unimodular grids; the Kummer construction; orbifold Euler numbers; the binary icosahedral group SL(2,5); Adams on the four number systems; Brieskorn's exotic spheres.
- **New here:** reading the operation's k as the degree, and writing the hypersurface count as a difference of law powers; folding holes, twists and cone angles into one quotient knob that is the operation with a fractional point; checking the whole list against the framework's shapes.

## Limits

- One k covers shapes cut out by one equation. Shapes needing several equations (K3's other forms, Brieskorn spheres) need a short list of k's, which isn't built here.
- The grids in L5 are pinned only up to the classification theorem, and we compare their invariants, not an explicit change of basis.
- The fractional-point reading of quotients is the known orbifold count, written in the operation's terms. It doesn't build the quotient's twist data (which group), so the group is still a pick, like the repo's family picks.
- Nothing here is in Lean.

## Next steps

- Several k's at once: does the operation extend to a short list (d₁, d₂, …) the way it handles one?
- Signature from the axioms: the Euler number comes out as law powers; check whether the signature (4 − d²)d/3 has a law form too, which would make the grid fully law-built.
- Feed back into the shape-knobs page: Q⁵, K3 and the exotic 7-spheres move from outside to built.
