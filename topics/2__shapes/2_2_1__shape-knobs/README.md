# One system of knobs for the useful shapes

**Tree [2.2.1-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

*Nov 29 2026. Not versioned, not proved in Lean. The question: "I do want one system that reaches all of these shapes... All the useful shapes we can think of. Not all of the shapes we can think of", and "cube hypercube was useful... all the conic sections, that we tried to bake in... all the angular shapes." He framed the shapes the framework already uses as a design principle, not as a test, so this page is a map of where the knobs reach, not a score. Checks: `checks.py` → `checks_output.txt` (**9 / 9 pass**, under a second), numbers in `results.json`, K3's grid in `k3_form.npy`. Pictures: `figures.py` → `figures/f6`, `f7`. Follows on from [the sphere-to-doughnut dial](../2_2_6__sphere-to-torus-dial/README.md). Followed by [the operation reaches the shapes the knobs missed](../2_2_3__operation-reaches-shapes/README.md), which reaches Q⁵, K3 and the exotic 7-spheres and folds these five knobs into four.*

## The answer first

**Three knobs (two rungs plus the pinch) aren't enough, but one system does cover the useful shapes: five topological knobs, combined by the operation a + b + k·ab, plus the geometry dials the repo already has.** It runs out only where what makes a shape itself is a whole list or grid of numbers (the quadric Q⁵, the K3 surface) or smoothness data (exotic spheres), and no finite set of knobs can ever cover every 4D shape.

The five knobs, and what each one does:

1. **Rungs, one per direction.** Pick a sphere of each dimension and multiply. Gives every sphere, the doughnut (circle × circle), S²×S², the 3-torus and the 10-sphere. Fractional settings are smooth in between (the previous page).
2. **Holes / pinch w.** Whole values give the w-hole surface (χ = 2 − 2w). Between 0 and 1 it is the spun circle's pinch from the previous page, checked on real surfaces. Between whole holes it is **not built yet** (f7 A, S4).
3. **Twists c.** One-sided gluings: the Möbius strip, the projective plane, the Klein bottle. The Klein bottle has the doughnut's Euler number, so only this knob tells them apart.
4. **Gluing twist e.** How many times each circle winds as you go once round the base when you glue. On circles over a sphere it gives S¹×S² (e = 0), S³ (e = 1), real projective 3-space (e = 2) and the lens spaces, all with Euler number 0 (f7 B, S5). Gluing a ball on with twist 1 gives CP², and stacking five such steps gives CP⁵; with quaternions it gives HP². The dodecahedron glued with a screw angle (shape-dials §8.2) is the same knob as an angle: 36° gives Poincaré's space, 180° gives real projective 3-space.
5. **Cone angles, one per point.** Gives the football and the teardrop (orbifolds). The pinch of knob 2 is the same thing as two equal cone angles (S9).

**The operation is the combining rule, not a knob.** Two shapes multiplied have reduced Euler numbers that combine as a + b + ab (S2). The cube family is segments multiplied this way: (2 + x)ⁿ gives the n-cube's corners, edges and faces (S3).

**The geometry dials the repo already has stay as they are.** The plane dial (k, d) gives the exact conics; the corner dial p and the family pick give the simplex, cube, cross-polytope, dodecahedron and the 4D polytopes. Topology can't see those differences (every solid polytope is one ball; every conic, with its points at infinity, is one circle), so the geometry dials are needed on top, not replaced.

**How the shapes you named come out.** Of the 43 useful shapes listed, 39 are built by the knobs. One (the quadric Q⁵, from the forces work) gets the right cells and Euler number, but its gluing needs a list of twists, one per step, where CP⁵ needs only a single repeated 1. Three sit outside: K3, the exotic 7-spheres, and "every closed 4D shape". The cubes, hypercubes, conics and angular shapes all fall inside, with the rungs, the operation and the existing geometry dials doing the work (f6).

**Does this open a lead? A modest one.** It is a useful organising picture: the shapes the framework already uses need only five topological settings on top of what the repo has, and the operation sits naturally as the rule that combines them. Every knob is known mathematics (products, genus, non-orientable surfaces, Hopf and lens gluings, orbifolds), so the new part is the choice of which knobs and the check that they cover this list. Two pieces would make it stronger: building the holes knob between whole values, and seeing whether the gluing twist can be a list without losing the "one dial" feel.

![f6](figures/f6_shape_map.png)

*f6. Each row is a shape the framework uses or would want; each coloured square is a knob it needs. The right-hand column says how the knobs cover it (green: built; orange: right count, but the twist has to become a list; grey: outside the knobs) and gives its Euler number, checked against the textbook value for all 43 (S1). Grey squares in the geometry column are the existing dials, not "outside".*

![f7](figures/f7_knobs.png)

*f7. A: the holes / pinch knob. The purple stretch from sphere to doughnut is built and checked on real surfaces; the dashed stretches between whole hole counts are not built yet. B: circles over a sphere, glued with twist e. The Euler number is 0 every time, but the shapes differ: their loop groups are Z, 0, Z/2, Z/3, Z/5. C: CP² needs one gluing number; S²×S² a 2 × 2 grid; K3 a 22 × 22 grid with signature −16 (S8). A single knob can't carry that.*

## Checks

| | What it checks | Result |
|---|---|---|
| S1 | The engine's Euler number equals the textbook value for every listed shape | 43 shapes, 0 mismatches |
| S2 | Products obey the operation; a = χ − 1 at k = +1 is the repo's 1 − χ at k = −1 (Lean `one_sub_chi_mul`) with mirror signs | pass |
| S3 | (2 + x)ⁿ gives the n-cube's face counts | n = 3, 4, 5 |
| S4 | Holes knob: whole w gives the w-hole surface; 0 to 1 is the pinch | χ = 2 − 2w |
| S5 | Gluing twist e changes the shape at fixed χ = 0 | loop group Z/e |
| S6 | CP^m by m Hopf steps equals m sphere rungs swapped freely (Sym^m S²) | m + 1, for m = 1 to 10 |
| S7 | CP² and a 2-sphere touching a 4-sphere have the same cells; the twist (Hopf invariant 1 vs 0) tells them apart | pass |
| S8 | K3's gluing is a 22 × 22 grid, signature −16, determinant ±1 | pass |
| S9 | Cone angles: χ − Σ(1 − βᵢ); the pinch is two equal cone angles, β = 1 − w | pass |

## Already known vs new here

- **Already known:** the Künneth formula (products), genus and non-orientable surfaces, the Hopf fibration and lens spaces, Macdonald's formula for symmetric products (CP^m = Sym^m S²), Gauss–Bonnet with cone points and orbifold Euler numbers, the K3 intersection form −E8 ⊕ −E8 ⊕ 3H, Kervaire–Milnor's exotic spheres, Markov 1958 (4D shapes can't be told apart by any algorithm).
- **New here:** picking these five knobs as one system, reading the operation as the rule that combines them, tying the pinch knob to cone angles, and checking the list of shapes the framework uses against it.

## Limits

- The count of five is for this list. A different "useful" list could need more (for example, a knob for gluing grids if K3 becomes useful).
- The holes knob is only built between 0 and 1. Between whole hole counts the values on f7 A are a straight line drawn for the eye, not a construction.
- "Built" means the knobs give the shape's cells, Euler number and the twist that fixes it. It doesn't mean every shape has a smooth geometry checked here.
- Nothing here is in Lean.

## Next steps

- Build the holes knob between whole values (for example, by pinching a handle the way the spun circle pinches).
- See whether the gluing twist can carry a short list (for Q⁵) and still read as one dial.
- The 4-sphere to CP² dial and the 10-sphere to CP⁵ dial from the previous page are still waiting; knob 4 (the gluing twist) is where CP² and CP⁵ live, so this page sets them up.
