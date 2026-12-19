# The triple helix: three space strands turning together around time

**Tree [4.4.29.1-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> The first suspect the hunt followed, chosen on Dec 1, 2026. Claims C66 and C67.

## The result first

1. **Three strands turning together are the time helix.** If the three strands keep their triangle and only turn, the
   only thing that changes is one phase, the time helix's coil. The operation makes the turn: a turn is the operation's lift
   m = 1 + k·a with a complex slope on the unit circle, and the strands sit a third of a turn apart (k·a = e^(2πi/3) − 1).
2. **Let the triangle change shape and a qubit appears.** Leave out turning and resizing, and the shapes three strands
   can make form a sphere. It is the same sphere as the states of a two-state quantum system. With n strands the
   shapes are the states of an (n − 1)-level system (Kendall's shape space, CP^(n−2)). One or two strands have no shape
   at all, so **three is the first count where a quantum state shows up.**
3. **The pull of probability is the triangle's area.** Read the triangle's two legs as the two readings' amplitudes.
   Then the flow from the earlier page, W|a||b| sin(phase gap), is W × (2/√3) × the triangle's signed area ÷ its size.
   The pull is strongest when the triangle is equilateral (the rigid triple helix) and zero when it goes flat.
4. **The Born rule is the best overlay.** The chance of finding one shape as another is one minus the leftover misfit
   after you turn and resize one shape to sit best on the other.
5. **The operation doesn't ask for a braid.** On one dial the operation commutes, so it can't braid at all. With all dials together,
   the braid rule holds only at the slope e^(±iπ/3), and there the braid collapses into the triple helix's own turn of
   a third and a full turn does nothing. So choosing the helix over the braid needs no braid added.
6. **Gravity isn't here yet.** Shapes leave out size, and a pull that falls as 1/r² needs a length. If the crowd makes
   gravity, it has to come from the size the shape sphere drops.

![The triple helix, and what one, two, three and a crowd of strands carry](figures/th1_triple_helix.png)

## How it came up

After the hunt's brainstorm, the double helix led to a further question: a quadruple helix, with the three
dimensions of space and the one dimension of time as four strands? It was turned down, because space and time aren't
very symmetric. Time carries the opposite sign in relativity, so the choice settled on three space strands with time as
the line they wind along. First it was a braid; but the space strands are simpler as a helix, and a braid should be
added only for a reason. So this page follows a **triple helix**: three strands that turn together and never swap places, with a braid
allowed back in only if a result forces it.

## The steps

**Step 1: the operation makes the turn (T1).** Looking down the time axis, each strand is a point in a plane, a complex number.
Turning by angle θ about the axis is y = e^(iθ)x, the operation's lift m = 1 + k·a with b = 0 about the centre and a complex
slope on the unit circle. Two turns compose by the operation, and the angles add (error 2e-16). The strands are a third of a
turn apart, m = e^(2πi/3).

**Step 2: rigid turning is the time helix (T2).** For three points the useful coordinates are Jacobi's two legs,
ξ₁ = (q₂ − q₁)/√2 and ξ₂ = (2q₃ − q₁ − q₂)/√6. Taking out the overall turn and size leaves one point on a sphere, the
shape sphere (Hopf map). As the rigid triple helix turns through two full turns, the shape point never moves (drift
6e-16). The overall phase gains exactly the angle turned, 4π. Nothing about the triple helix is new so far: three
strands turning together carry one phase, the time helix's.

**Step 3: the shape sphere (T3).** Every triangle sits somewhere on the sphere ([th2](figures/th2_shape_sphere.png)):

- The two poles are the equilateral triangles, one for each direction the strands go round.
- The equator holds the flat triangles.
- The three places where two strands touch sit on the equator a third of a turn apart.
- Turning, sliding or resizing a triangle leaves its point where it was (error 2e-16).

![The shape sphere as a map](figures/th2_shape_sphere.png)

Two strands have no shape: two points, once turned and resized, all look alike. Three is the first count with a
shape, and the shapes form exactly the sphere a qubit's states live on. That's no accident: two complex numbers taken up
to size and phase are what both a triangle and a qubit are.

**Step 4: the pull of probability is the triangle's area (T4).** We let the two legs be the two readings' amplitudes,
a = ξ₁ and b = ξ₂, and mixed them the way the time helix's second axis does. The flow law from
[4.4.28.1](../../4_4_28__collapse-as-write/4_4_28_1__cell-clock-helix/README.md) held again (error 4e-8). Rewritten in
the triangle's own terms it reads:

> d|a|²/dt = W |a||b| sin(phase gap) = W × (2/√3) × (signed area) ÷ (size),

where size is the sum of squared distances from the centre. The phase gap is the angle between the two legs. The odds
climb while the triangle's area is positive, fall while it is negative and stand still at the moment it goes flat.
The rate is largest, W/2, for the equilateral triangle, which is the rigid triple helix itself. The sphere's height is
this area; that part is known three-body geometry. Reading it as the pull of probability is ours.

![The pull of probability is the triangle's signed area](figures/th3_pull_is_area.png)

**Step 5: the Born rule as an overlay (T5).** We took two shapes of n strands (n = 3, 4, 6), centred and of unit size.
We turned and resized one to sit as well as it can on the other and measured what misfit is left. In every case,
leftover misfit = 1 − |⟨z, w⟩|², which is one minus the Born overlap (error under 5e-7). So the chance that a reading
finds shape A as shape B is how well the two overlay. In Kendall's terms this is his Procrustes distance between
shapes, and it equals the Fubini–Study distance between quantum states.

**Step 6: does the operation ask for a braid? (T6)** A crossing of two strands is a map y = m x + b. On one dial the operation
commutes, so two crossings with the same slope are the same crossing and no braid can form. Across all dials, the
braid rule σ₁σ₂σ₁ = σ₂σ₁σ₂ for two crossings of the same slope leaves exactly (m² − m + 1)(b₁ − b₂) (checked on 200
random cases to 7e-15). So two different crossings braid only at m = e^(±iπ/3), where k·a is a cube root of unity. At
that slope:

- each crossing is a 60° turn about its own point;
- two crossings make a 120° turn, the triple helix's step of a third;
- three of those, a full turn, do nothing.

The operation's only braid is the helix's own turn ([th4](figures/th4_law_and_braid.png)). m² − m + 1 is the Alexander
polynomial of the trefoil knot, whose group is the three-strand braid group, so this is a known fact seen through the
law. **Miss, kept:** at that slope the full turn is trivial, so the operation loses the spinor's sign flip that the full
braid group carries (there a full turn of three strands gives −1).

![Does the operation ask for a braid?](figures/th4_law_and_braid.png)

**Step 7: time is the axis, with its own sign (T7).** A strand at radius r turning at rate ω moves at rω, which can't
reach c. With the de Broglie clock ω = mc²/ħ (the time helix's tick), the widest a strand's coil can be is ħ/(mc):
3.86 × 10⁻¹³ m for an electron and 2.10 × 10⁻¹⁶ m for a proton. That is the reduced Compton wavelength, the radius of
Schrödinger's zitterbewegung loop. So the speed limit, not the operation, sets how wide the coil can be.

**Step 8: one, two, a crowd (T8).** We ran the one, two, crowd test with the helix as the object:

- **One strand** carries a phase and nothing else: the time helix.
- **Two strands** add a size but still have no shape.
- **Three strands** are the first with a shape, a qubit's worth.
- **A crowd of n strands** carries an (n − 1)-level system's states.

None of this gives a pull. Resize a crowd of 40 strands and every shape coordinate stays put (to 1e-16), while
Newton's potential changes by exactly 1/λ. A pull that falls as 1/r² needs a length, and shapes have none. So in this
picture the quantum side lives in the shapes, and gravity, if a crowd makes it, has to live in the size. That links
to two earlier findings. The log's cell needs ħ and G for its size ([4.4.25](../../4_4_25__cell-unit/README.md)).
Shape dynamics (Barbour; Gomes, Gryb and Koslowski 2011) rewrites general relativity as shapes changing, with size
taken out and one preferred way of slicing time left in.

## What this means

The triple helix compresses well. Turning together, it is the time helix. Changing shape, it is a qubit, or a
bigger quantum system for more strands. Its area is the pull of probability, its best overlay is the Born rule, and
the operation doesn't make it braid. The geometry is all known, which is why it can be trusted. What's new is reading the
three strands as space and finding the earlier pieces (the coil, the second axis, the pull, the Born square) on one
object. Gravity is the part it doesn't reach: shapes can't give 1/r². **Lead worth following:** the crowd's gravity
would have to come from the size the shapes drop, and shape dynamics says that's where general relativity can be put.

## Journey

- The first plan was a braid of three strands. It became a helix, the simpler shape. The operation check (step 6) then showed the
  braid would have added little: the operation braids only as the helix's own turn.
- We expected the rigid triple helix might carry more than the time helix. It didn't (step 2). Everything new comes
  from the shape changing, which the rigid picture rules out. So "never swapping" still allows the shape to change;
  only crossings through a touching point are ruled out.
- The pull-as-area reading (step 4) was a surprise. It came from writing the old flow formula in the triangle's
  coordinates.
- The gravity step came back negative, and it's kept: shapes can't give 1/r².

## What's open

- **Do several helices braid for certain things?** If they do, those braids could be particles. A known version is Bilson-Thompson's braided preons (2005): three twisted ribbons braided
  together, where the twists give charge. One known limit: world lines in three space dimensions can't stay braided.
  The braid group needs a two-dimensional cross-section, or ribbons with twist. Untested.
- **What does the shape's motion obey?** Here we put the mixing in by hand (as on 4.4.28.1). Whether the operation or the
  log drives it is open.
- **Where does size come from, and can a crowd's size give 1/r²?** This is the gravity half of the hunt.
- **Three strands as three space directions.** In real space the three directions are at right angles, not 120°
  apart. Seen down the diagonal (1, 1, 1), right-angled axes do look 120° apart, but time isn't a space direction, so
  this is only a picture.

## Assumptions

- The strands are points in a plane across the time axis. The whole helix is turned and resized freely, and the
  "shape" is what's left (equal masses, Jacobi coordinates).
- In step 4, reading the two legs as the two readings' amplitudes is a choice we made, not something derived from the
  law. The mixing rate W is put in by hand, as on 4.4.28.1.
- Step 6 assumes the two crossings are conjugate, so they share a slope. That holds in the braid group because
  σ₂ = (σ₁σ₂)σ₁(σ₁σ₂)⁻¹.
- Every result here is checked numerically (checks.py, 8 of 8). None is proved in Lean.

## Known vs new

| Piece | Status |
|---|---|
| Turning as the operation at a complex slope | ours (follows from the lift, as on 4.4.28) |
| Shape sphere of three points, Hopf map, height = signed area | known: Lemaître (1950s); Iwai 1987; Montgomery 2002, the shape sphere |
| Shapes of n points form CP^(n−2); Procrustes distance = Fubini–Study | known: Kendall 1984 |
| Shape sphere read as a qubit, its area as the pull of probability, the overlay as the Born rule | reframing (likely noticed before in parts; unsure) |
| Non-abelian affine pictures of a knot group exist only at roots of its Alexander polynomial; B₃ is the trefoil group, t² − t + 1 | known: de Rham; Burde 1967 |
| The operation braids only as the triple helix's turn of a third | reframing of the above (C67) |
| r < ħ/(mc) for a coil at the de Broglie rate | known: zitterbewegung, Schrödinger 1930; Hestenes 1990 |
| GR as shape dynamics with size removed | known: Barbour; Gomes, Gryb, Koslowski 2011 |
| Braided preons | known: Bilson-Thompson 2005 |

## Files

- `checks.py`: T1–T8, about 4 s (`python3 tools/run_checks.py <this folder>/checks.py`); `checks_output.txt`,
  `results.json`.
- `figures.py`: th1–th4 in `figures/`.
- `SHA256SUMS`.
