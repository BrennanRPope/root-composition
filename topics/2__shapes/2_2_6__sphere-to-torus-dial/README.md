# A dial from the sphere to the doughnut

**Tree [2.2.6-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

*Nov 29 2026. Not versioned, not proved in Lean. Asked for by Brennan on a call: build a dial that morphs one shape into another ("let's just build it"), starting with the simplest case, sphere to doughnut, and "use that dial [the fractional rung] to see if it just works without having to do anything else." Checks: `checks.py` → `checks_output.txt` (**17 / 17 pass**, about 5 s), numbers in `results.json`. Pictures: `figures.py` → `figures/f1`–`f5`. Colour key: **blue = sphere side, purple = the pinch, green = doughnut, red = singular points or what fails, orange = topological count or a partial result, grey = notes.***

## The answer first

1. **The fractional rung alone does not reach the doughnut.** Used as a dimension dial (the plane-to-volume dial), it slides the 2-sphere toward the 3-sphere: the Euler number does go smoothly from 2 to 0, but it lands on a 3D shape. The doughnut is 2D, like the sphere, so any dial that only moves dimension has the same setting at both ends and can't tell them apart (f4 A, C11). In the wave count the two quantities sit in different places: dimension is the leading term, the Euler number is the constant left over (f4 B, C12).
2. **The height ladder on Euler numbers doesn't do it either.** The operation's reduced numbers (a = χ − 1) of the doughnut's two circles are a = b = −1. Height 0 joins them as a figure eight, height 1 as the doughnut, so the heights run from figure eight to doughnut, not from sphere. And the fractional heights are built only for inputs ≥ 0, while the doughnut sits at −1, where E⁻¹(−1) = ln 0 = −∞ (f3 C, C10).
3. **A dial that does work: spin a circle round an axis and slide its centre outward** (f1). Distance t = 0 gives the round sphere; 0 < t < 1 gives an "apple", a sphere with two dimples; t = 1 is the horn torus, where the dimples meet; t > 1 is the doughnut.
4. **Along that dial, the curvature Euler number moves smoothly through every value from 2 to 0, and the values are real, not interpolation by definition** (f2). It is (1/2π) times the total curvature of the actual surface, measured from the surface itself: **2√(1 − t²)** on the sphere side and 0 for the doughnut, with no jump at the pinch (C1–C3). The topological Euler number only jumps, 2 → 1 → 0 (C5). The difference sits in the two dimples, which are cone points with cone angle √(1 − t²) of a full turn (C4).
5. **The operation shows up along the way.**
   - In-between Euler numbers still compose by a + b + ab: the curvature number of a product of two such surfaces is the product, so the reduced numbers combine exactly by the operation (C7).
   - The doughnut is the operation's cell count: one point, two circles a and b, one face ab, so a + b + ab = −1 − 1 + 1 = −1. The sphere is the last term alone (squash both circles to a point). So going from sphere to doughnut means switching on a and b (f3, C9).
   - In reduced numbers the dial runs from +1 (sphere), through the operation's identity 0 at t = √3/2 (each dimple then has a cone angle of exactly half a turn), to −1 at the pinch, which is the operation's absorber −1/k at k = 1: anything times a doughnut has Euler number 0 (C8).

**Does this open a lead? Yes, a modest one.** The useful finding is where the in-between values come from: not from the fractional rung, but from cone points, whose angle is a genuine continuous dial on the curvature. That carries over to higher dimensions in known mathematics (cone angles along a whole sub-shape), which is what the CP⁵ question needs. The doughnut sitting exactly on the operation's absorber −1/k, with the sphere on the operation's last term ab, is a clean reading worth keeping, but it is a reading of known facts, not a new mechanism. The rung-as-the-dial idea, as asked, is a clear no, and the page says why. The two-rung version partly works: it lands on the doughnut and shows the operation multiplying counts, but it can't reach the sphere by turning rungs.

![f1](figures/f1_stages.png)

*f1. The dial. Top: the surface at six settings, cut open so the inside shows. Bottom: the spun circle (dotted) and the part that makes the surface (thick), with the axis dashed. Blue: a sphere with two dimples (the apple; the inner "lemon" part of the spun circle is left out). Purple: the horn torus, where the dimples meet in one pinch point. Green: the doughnut. Red: the singular points. The numbers under each panel are the curvature Euler number and the topological one.*

![f2](figures/f2_euler_along_dial.png)

*f2. Left: the curvature Euler number (blue line, black dots computed from the surfaces themselves) slides from 2 to 0 and meets 0 exactly at the pinch; the topological Euler number (orange) jumps from 2 to 1 to 0. The purple area is the curvature carried by the two dimples. The right-hand axis shows the operation's reduced number a = χ − 1: +1 for the sphere, the identity 0 at t = √3/2, and the absorber −1 for the doughnut. Right: each dimple is a cone; its angle (red) shrinks to zero as t → 1, and its angle defect (purple) grows to a full turn. Curvature plus both defects is 2 at every setting until the pinch.*

![f3](figures/f3_law_reading.png)

*f3. Left: the doughnut as a square with opposite edges glued: one point, two circles a and b, one face ab. With a = b = −1, the operation gives −1. Middle: the a + b part is a figure eight (−2); the ab part, with both circles squashed to one point, is the sphere (+1). Right: the fractional heights are built for inputs ≥ 0 (green); the doughnut (−1) and the figure eight (−2) lie outside.*

![f4](figures/f4_rung_alone.png)

*f4. The fractional rung alone. A: sliding the dimension n gives 1 + cos(πn), which goes from 2 at the 2-sphere to 0 at the 3-sphere. The doughnut sits straight below the sphere at n = 2 (red arrow), which no dimension dial can reach. B: counting waves on a sphere and on a flat doughnut of the same area. The leading term (which sets dimension) is identical; what's left over is χ/6, 1/3 for the sphere and 0 for the doughnut. The plane-to-volume dial keeps or drops waves, which changes the leading term, not this constant. C: what each dial moves.*

## Two rungs, one per direction

a follow-up question on the call: "maybe it's two different dials that we have been turning at the same rate". So give each direction its own rung n₁, n₂, read each as a count (1 + cos(πn), the Euler number of an n-sphere slid), and multiply.

**What works.**
- **The operation does multiply counts, exactly.** count₁ × count₂ − 1 = a + b + ab, with a and b the reduced counts, at every setting, whole or not (C14). So "two rungs multiplied" and "the operation on reduced numbers" are the same thing.
- **At whole settings the product is a real shape's Euler number** (C13). Rungs (1, 1) are a circle times a circle, which *is* the doughnut, Euler number 0. Rungs (2, 2) give S² × S² (4), (2, 0) two separate spheres (4), (1, 2) a circle times a sphere (0). The directionality is real for products: each direction keeps its own count (this is the Künneth formula, known).

**What fails.**
- **The single sphere is not on the two-rung grid** (f5 A, C15). A sphere isn't a circle times anything. Along the 2D settings (n₁ + n₂ = 2) the product runs from 4 (two spheres) down to 0 (the doughnut) and passes the sphere's 2 only at n₁ ≈ 0.364 or 1.636, which are not whole and not shapes.
- **Turning both rungs at the same rate** from the doughnut's (1, 1) goes to (2, 2), which is S² × S² with Euler number 4, not the sphere (f5 B, C17).

**What partly works.**
- **The sphere sits at the doughnut's own setting, as the operation's ab term** (f5 C, C16). At rungs (1, 1), a = b = −1. The doughnut keeps all three terms, a + b + ab = −1; the sphere keeps only ab = +1 (both circles squashed to a point, which is the smash product; at whole settings ab is always the reduced count of the sphere S^(n₁+n₂)).
- **So the two rungs pick the two directions, and a third knob, the weight w on the a + b part, does the morph:** w(a + b) + ab runs from +1 (sphere, w = 0) through 0 to −1 (doughnut, w = 1). The spun-circle dial can be read as this weight, but that reading is chosen to match (w = 1 − √(1 − t²)), so it's a relabelling, not a test.

**Verdict on the two-dial idea: partly.** The operation genuinely is "two counts multiplied", so the two-rung version earns the doughnut for free and explains why directions matter. It does not reach the sphere by turning the rungs: the sphere needs the a + b part switched off, which is a different knob, and in real geometry that knob is the pinching (f1, f2), not a rung.

![f5](figures/f5_two_rungs.png)

*f5. A: the product of the two counts over both rungs (darker = larger). Dots are the real product shapes at whole settings. The red line holds the 2D shapes; the orange curve is where the product equals 2, and it never meets the red line at a whole setting. Purple: both rungs turned together, doughnut to S² × S². B: the product along the red line and along the purple path; neither ends on the sphere's 2. C: at the doughnut's setting (1, 1), weighting the a + b part from 0 to 1 runs from the sphere (+1) to the doughnut (−1); the spun-circle dial is drawn on it after choosing the weight to match.*

## What the checks show

| Check | What it tests | Result |
|---|---|---|
| C1 | curvature Euler number of the apple, from finite differences of the surface | equals 2√(1 − t²) at 15 settings, worst gap 1e-8 |
| C2 | the same for the doughnut, t > 1 | 0 at 6 settings (to 1e-8) |
| C3 | no jump at the pinch | 0.28, 0.089, 0.028, 0.0089 as t → 1 (falls like 2√(2(1 − t))) |
| C4 | dimple cone angles, measured on the surface | √(1 − t²) of a turn; curvature + both defects = 2 every time |
| C5 | topological Euler number from meshes | apple 2, horn torus 1, doughnut 0 |
| C6 | textbook reference: football with cone angle 2πβ at both tips | 2β at β = 1, 0.75, 0.5, 0.25 |
| C7 | products of in-between surfaces | reduced numbers combine exactly by a + b + ab |
| C8 | the operation's marks along the dial | −1 absorbs everything; reduced number 0 at t = √3/2, where each cone angle is half a turn |
| C9 | the doughnut's cells | figure eight −2 + sphere +1 = doughnut −1 |
| C10 | fractional heights at the doughnut's value | E⁻¹(−1) = −∞; the heights are built on [0, ∞) only |
| C11 | the rung as a dimension dial | 1 + cos(πn): 2 at n = 2, 0 at n = 3; gives 2, not 0, at the doughnut's n = 2 |
| C12 | wave counts (heat trace) of sphere and doughnut, equal area | same leading term; constants 0.3335 → 1/3 and 0, i.e. χ/6 |
| C13 | two rungs multiplied, at whole settings | doughnut 0, S²×S² 4, two spheres 4, S¹×S² 0, four points 4, S³×S¹ 0: all match the real shapes |
| C14 | is multiplying counts the operation? | count₁ × count₂ − 1 = a + b + ab at 200 random settings, gap 4e-16 |
| C15 | the sphere on the 2D settings | product runs 4 → 0; equals 2 only at n₁ = 0.364 or 1.636 |
| C16 | the ab term at (1, 1) | +1 = sphere; ab is always the reduced count of S^(n₁+n₂) at whole settings |
| C17 | both rungs at the same rate | (1,1) → (2,2): 0 → 4, doughnut to S²×S² |

## What is known and what is ours

- **Already known:** Gauss–Bonnet with cone points (a cone point's angle defect carries the missing curvature); the spindle, horn and ring tori; the horn torus as a picture of a doughnut pinching one circle to a point, which in algebraic geometry is an elliptic curve degenerating to a nodal curve; orbifold Euler numbers (a football with cone angle 2π/n at both tips is the orbifold S²/ℤₙ, Euler number 2/n); Euler numbers multiply under products, and product = wedge + smash; the heat-trace constant χ/6 (McKean and Singer 1967); cone angles along a whole sub-shape in higher dimensions (Atiyah and LeBrun 2013, curvature integral χ(M) − (1 − β)χ(Σ) in 4D). The real part of 1 + (−1)ⁿ, 1 + cos(πn), is a choice: the natural continuation 1 + e^(iπn) is complex between whole n.
- **New here (readings, not theorems):** the doughnut as the operation's cell count a + b + ab and the sphere as its last term; the doughnut sitting on the absorber −1/k; the dial passing through the operation's identity exactly when the cone angles are half a turn; the closed form 2√(1 − t²) for the apple is elementary and almost certainly known, though we didn't find it written up; the verdict that the fractional rung moves dimension, not handles; the two-rung reading (rungs pick directions, the operation multiplies, the sphere is the ab term at the doughnut's own setting).

## Limits

- **The in-between shapes are singular.** The apple has two cone points; the horn torus has a pinch. A smooth closed surface always has a whole Euler number, so no smooth dial can do this. The values in between are the curvature of the smooth part, which is the standard way to give a singular shape a fractional Euler number, but it is a choice of readout.
- **Only one dial was built.** Other routes from sphere to doughnut (attach a handle, open a pinch) give the same jumps in topology; this one was picked because every stage is a real surface in space.
- **The operation isn't driving the dial.** The operation describes how the Euler numbers combine, and marks the endpoints and the middle, but the dial itself is geometry (the distance t), not a setting of k or of the height.

## Where this leaves the build

- **Next rung: the 4-sphere to CP² looks like the natural one.** It has exactly the structure of the 10-sphere to CP⁵ (each is flat space with a point added versus flat space with a whole hyperplane added at infinity), in the smallest dimension where the difference shows up (in 2D the sphere and CP¹ are the same shape). The cone-angle dial there is a proved result (Atiyah–LeBrun): putting a cone angle 2πβ along the hyperplane gives curvature Euler number 1 + 2β, from 3 (CP²) toward 1. Whether a path reaches the 4-sphere's 2 continuously, and where it has to pinch, would be the test.
- The 10-sphere to CP⁵ case waits until then, and another thread is building the operation directly on CP⁵.
