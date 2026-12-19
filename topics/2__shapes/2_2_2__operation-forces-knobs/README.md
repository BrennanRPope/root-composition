# The operation forces all four knobs

**Tree [2.2.2-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

*Nov 29 2026. Not versioned, not proved in Lean. The maintainer asked to keep working on dials that reach all the useful shapes ("if you could just keep the work going"). This page takes the leftovers from [the operation reaches the shapes the knobs missed](../2_2_3__operation-reaches-shapes/README.md): shapes cut out by several equations, the holes knob between whole counts, K3's signature, and the number-system knob. Checks: `checks.py` → `checks_output.txt` (**4 / 4 pass**, numbered L11 to L14 after the last page), numbers in `results.json`. Pictures: `figures.py` → `figures/f10`, `f11`. Note on letters: k is the operation's k (read as a degree), and d on this page is the repo's plane dial in (a + b + k ab)/(1 − d ab), not a degree.*

## The answer first

**All four remaining knobs now come from the axioms, and every useful shape on the list is reached. The one thing still out is every 4D shape at once, which no finite system can reach.**

1. **Several equations at once (L11).** The operation's power, −1 composed with itself at k, is exactly the first divided difference g[0, k] of g(x) = (1 − x)^m. A shape cut out by several equations of degrees k₁, k₂, … takes the next divided differences of the same g. This matches the textbook count on 330 shapes with up to three equations. K3 comes out at 24 three ways: one equation (4), two (2, 3), three (2, 2, 2) (f10 A). The Brieskorn equations behind the exotic 7-spheres are this kind of list.
2. **The holes knob between whole counts (L12).** Put two cone points of angle β on a g-hole surface. As β goes from 1 to 0, the Euler number slides from 2 − 2g to −2g, and the two cones close into the next handle. That is the sphere-to-doughnut pinch again, repeated for each handle. For g = 0 it matches the spun circle exactly. The dashed stretch on the shape-knobs picture is now solid (f10 B).
3. **K3's signature, and so its whole grid (L13).** One count, Hirzebruch's χ_y, slides with a dial y. At y = −1 it is the Euler number, at y = 0 the Todd number, at y = 1 the signature. For K3 it reads 2 − 20y + 2y²: 24, then 2, then −16 (f10 C). The rule that combines things inside this count is the repo's own plane law (a + b + k ab)/(1 − d ab), on the line k = y − 1, d = −y (f11 B). At y = 0 that is the operation at k = −1, the repo's own convention; at y = 1 it is velocity adding. So K3's grid is now fully law-built: size 22 from y = −1, signature −16 from y = 1, even because its degree is even.
4. **The number-system knob (L14).** The Adams step ψ^k on line bundles is the k-fold law power (1 + x)^k − 1. Requiring ψ² and ψ³ to commute forces 2ⁿ to divide 3ⁿ − 1, which happens only for n = 1, 2, 4. Those are the complex numbers, the quaternions and the octonions, with the reals underneath. So the operation's own powers are what limit the menu to four (Adams and Atiyah 1966) (f11 A). Which of the four you pick is still a pick, like the repo's family pick.

**The knobs now** (f11 C):
- **Product = the operation.** Spheres, the doughnut, cubes and products.
- **Degree = the operation's k, one or several at once.** Conics, CP^n, Q⁵, K3 three ways, Brieskorn's spheres.
- **Quotient = the operation with a fractional point 1/|G|.** Holes (now between whole counts too), one-sided surfaces, lens spaces, Poincaré's space, orbifolds.
- **Number system: only four, forced by the operation's powers.** CP², CP⁵, HP² and the octonion plane.
- The repo's plane dial d reads the signature, and the existing geometry dials (k, d, p, family pick) still set the exact conic or polytope.

**Does this open a lead? Yes, and it is the one Brennan has been after.** The whole shape system now runs on the repo's own plane law. Products, degrees, quotients and the four number systems all come from it, and the plane dial reads the signature. That turns the operation from a way of organising known shapes into the thing that generates them. The honest limit is the same as last time: every piece is known mathematics (Chern-class counts, orbifold Euler numbers, Hirzebruch's χ_y and its combining rule, Adams and Atiyah). The repo already lists "plane law = Todd genus" and the Adams link as known bridges. What's new is that one law covers every knob of the shape system, with checks.

![f10](figures/f10_leftovers.png)

*f10. A: surfaces cut out by two equations of degrees k₁ and k₂, with their Euler numbers. Green is K3, which also appears as one equation of degree 4 (top right, k₁ = 1 is a plain hyperplane). B: the holes knob, now solid all the way: between whole counts, two cone points close into the next handle. C: K3 along the count dial y. Blue is the Euler number (24, so the grid has size 22), purple the Todd number (2), red the signature (−16).*

![f11](figures/f11_number_systems_and_plane.png)

*f11. A: how many times 2 divides 3ⁿ − 1 (bars), against the n it would need (red line). Only n = 1, 2, 4 reach it: complex, quaternion, octonion. B: the count dial is a straight line through the repo's (k, d) plane, passing the Euler number, Todd (the operation at k = −1) and the signature (velocity adding). C: the four knobs, all from the axioms, and the one thing still out.*

## Checks

| | What it checks | Result |
|---|---|---|
| L11 | Law power = first divided difference of (1 − x)^m; several equations = higher divided differences, sign (−1)^(r−1) | 330 shapes, 0 mismatches; K3 = 24 three ways |
| L12 | Two cone points of angle β on a g-hole surface give 2 − 2g − 2(1 − β); g = 0 matches the spun circle | w from 0 to 3 in steps of 0.05 |
| L13 | χ_y at y = −1, 0, 1 gives Euler number, Todd, signature; K3 = 2 − 20y + 2y²; its combining rule is the plane law on k = y − 1, d = −y | exact series; rule to 5e−10 in floating point |
| L14 | ψ^k = k-fold law power; ψ²ψ³ = ψ³ψ² needs 2ⁿ \| 3ⁿ − 1; only n = 1, 2, 4 up to 3000, and the 2-adic rule rules out all larger n | pass |

## Already known vs new here

- **Already known:** the Chern-class count for shapes cut out by equations; orbifold Euler numbers and cone metrics (Thurston, Troyanov); Hirzebruch's χ_y count and its combining rule (rational formal group laws); Adams and Atiyah's proof that only four number systems give Hopf twists. The repo's tally and bridge survey already list the plane law as the Todd count and the Adams link.
- **New here:** the operation's power as a divided difference, so several k's are the same law; the holes knob as repeated cone pinches; using the plane dial to finish K3's grid; seeing the Euler number, Todd and signature on one line of the (k, d) plane; and closing all four knobs of the shape system on the operation.

## Limits

- Which group to fold by is still a pick from a known list (the finite groups that act on spheres), like the repo's family pick. The operation gives the count, not the list.
- The signature step goes through a known theorem (the classification of unimodular grids) to pin the grid; we compare invariants, not an explicit change of basis.
- Every 4D shape at once stays out: telling 4D shapes apart is undecidable (Markov 1958), so no finite system can reach them all.
- Nothing here is in Lean.

## Next steps

- Read the forces shapes (CP⁵, S²×HP², S⁶×CP²) along the count dial y, and see whether the Todd number or the signature carries meaning there, the way χ/2 counts generations.
- State the divided-difference identity and the line k + d = −1 in Lean, since both are short.
