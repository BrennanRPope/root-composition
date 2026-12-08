# The monopole test: grouping gaps as magnetic charge, from 3 to 8 parts (Dec 8, 2026)

**Tree [0.4.4.4-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 4 of [0.4.4](../README.md) · bound (C129, C130, C131) · also at [5.1.1](../../../5__fields/5_1_1__electromagnetism/README.md) (electromagnetism) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 8, 2026 (math channel): "Could triple numbers model a magnetic monopole?", then "A 3-part number which
has been proven not to fully work, but do we need it to fully work? We can also use octonions :)" and "Test both".
Later: "I was thinking of the hairy ball theorem"; "5, 6, 7 might even show up in certain circumstances", "If they have
a logical way to exist", "Test 5, 6 and 7"; "If we can show that an underlying mechanism has whatever set of numbers it
needs, maybe some way it loses a dimension or gains one, and then the numbering system is a derived property that then
is reality", "Do both"; "I'm curious if certain topologies yield a numbering system", "Add that to the test"; "I think
they might even degrade through a something like radioactivity", "Add it to the test".

Lean: [`Lean_0_4_4_4__Monopole.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_4__Monopole.lean)
(33 theorems, no `sorry`, over any commutative ring, so over fractions). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **64 of 64 pass** (exact fractions, a few marked floats). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/).

## The result first

**Octonions match the monopole rule in its uniform form. A 3-part table does too, but its charge has to point
somewhere in space, and that is exactly where the hairy ball's bald spots appear.**

Near magnetic charge, moves in space don't group: going a, then b, then c differs from grouping them the other way by a
phase set by the charge inside the tetrahedron the three moves span (Jackiw 1985). For a uniform charge density that
phase is (density) × (volume). The operation's grouping gap behaves the same way:

- **Octonions.** On the 3-plane span(e1, e2, e4) the gap is det(a, b, c) times one fixed octonion Q = 2 e7 (Lean,
  `oc_volume_rule`). Q lies outside the plane, in an eighth direction. Every rotation of the plane extends to an octonion
  symmetry that leaves Q alone (`rot12_der`, `rot14_der`, `rot24_der` with `rot…_plane` and `rot…_fixes_charge`; all of
  so(3) inside G2, checked). So the charge picks no direction in space. Quaternion planes such as span(e1, e2, e3) carry
  none (`oc_quaternion_plane_uncharged`).
- **Through the operation** the commutator is k times the table's (`oc_circ_comm`) and the gap k² times
  (`Doubling.oc_circ_gap`). The charge vanishes on the flat dial k = 0.
- **3 parts.** Any 3-part table's Jacobi gap is det(x, y, z) times one fixed vector (checked on random tables; it
  follows from the gap being trilinear and alternating). But in 3 parts that vector has nowhere to go but space. The
  only tables every rotation keeps are multiples of the cross product, and those carry no charge (`cross_jacobi`). A
  charged table, like the hand-made x*y = M(x × y) with M = 1 + [e3]×, has charge Q_J = −8 e3 (`t3_volume_rule`; through
  the operation −8k² e3, `t3_circ_volume_rule`). It keeps only turns about e3 (`t3_rot_e3`, `t3_not_rot_e1`), and the
  field those turns stir on the sphere, x ↦ Q_J × x, is zero exactly at the two poles (`bald_spot`).

![The volume rule](figures/volume_rule.png)

![Where the charge sits](figures/where_the_charge_sits.png)

So Brennan's question has a two-part answer. A 3-part number doesn't need to fully work: breaking grouping is enough to
carry the charge. What it costs is a chosen axis, and the hairy ball theorem says a direction field on the sphere must
have a bald spot. The octonions avoid the cost by putting the charge outside space.

**Bounds (kept).**

- A fixed table gives a *uniform* charge density, not a point monopole. Jackiw's tetrahedron gets flux 4πg with a point
  charge inside and 0 outside, so the gap would depend on where the triple sits. No fixed table can do that (checked).
- There is no Dirac quantization. A real table has no phase to wrap round, so nothing forces the charge to come in steps.
- The octonion charge is a direction (e7), not a central phase as in quantum mechanics.

## 5, 6 and 7 parts

Brennan asked whether these sizes have "a logical way to exist". They do, inside the split octonions (Zorn's vector
matrices), with one gap at 7:

| parts | where it lives | groups two at a time | groups | size multiplies | zero divisors | Lean |
|---|---|---|---|---|---|---|
| 5 | (a, u1, u2, v3, b) of Zorn's matrices | yes | **no** | yes, but flat (rank 2 of 5) | yes | `p5_alt_left`, `p5_alt_right`, `p5_not_assoc`, `p5_size`, `p5_zero_div` |
| 6 | the sextonions (a, u1, u2, v1, v3, b) | yes | **no** | yes, but flat (rank 4 of 6) | yes | `p6_alt_left`, `p6_alt_right`, `p6_not_assoc`, `p6_size`, `p6_zero_div` |
| 7 | no closed piece of the split octonions (search, best miss 1.414) | only as blocks (6 + 1) | no | blocks only | yes | — |

- 5 and 6 both carry a charge: the plane (E_a − E_b, u1, u2) has gap 2 v3. But the symmetries that keep that plane don't
  include its rotations (checked on that plane). Like the 3-part table, they pick an axis.
- 7 parts can't be a closed piece, but the 7-part cross product x × y = Im(xy) carries the full octonion charge
  (12 e7 Jacobi gap on span(e1, e2, e4)), still kept by every rotation, with no unit needed (checked). True cross
  products exist only in 3 and 7 dimensions (Massey 1983).
- Every odd size has zero divisors: the determinant of left multiplication has odd degree, so it crosses zero (checked
  on random tables, floats). Simple alternative real algebras come only in sizes 1, 2, 4, 8, 9, … (Wedderburn and Zorn),
  so 3, 5, 6 and 7 always split into blocks or have a part that multiplies to nothing.

![Sizes 1 to 8](figures/sizes.png)

## The mechanism: gaining and losing dimensions

**Gaining (topology).** The operation's unit shell |1 + k a| = 1 is a sphere of radius 1/|k|: S⁰, S¹, S³, S⁷ on fractions,
complex numbers, quaternions and octonions. Grains on it compose to grains on it (Lean, `oc_shell_closed`; checked
with rational grains for all four). In 5 parts the shell runs off to infinity, and in 3 parts the size is indefinite, so
neither gives a sphere (checked). Only S⁰, S¹, S³ and S⁷ carry a continuous multiplication with a unit (Adams 1960),
and only sizes 1, 2, 4, 8 divide (Bott–Milnor, Kervaire 1958). Both are unproven here (borrowed). Read together: if the
grains under the operation must close up into a sphere, the sphere picks the number system. That answers "certain
topologies yield a numbering system" in form. The step from grains to "must be a sphere" is not derived.

**Losing (Hopf).** The Hopf reading h(q) = q i q̄ sends unit quaternions (S³) to directions (S²). It forgets exactly a
turn about i: h(qc) = |c|² h(q) (Lean, `hopf_forgets_turn`), and h(q) = h(q′) only when q̄q′ is such a turn (checked both
ways). That turn is a frame's own zero of turn, which axiom 2 says no reading can see. Picking one direction then leaves
the circle cos + n sin (S¹). S³ → S² → S¹ has the same form as symmetry breaking (S³ × S¹ → S¹ in the electroweak
theory, borrowed as context only).

![Losing dimensions](figures/losing_dimensions.png)

**Decay (lowering k).** Lowering the dial fades the structure: the commutator goes like k and the charge like k². It
doesn't shed dimensions: the shell stays a whole S⁷ at every k ≠ 0 (checked). So a drop in k is not the radioactivity
Brennan pictured. Something has to pick a direction, and the axioms don't say when the sync does that (its form is
still open).

**Verdict.** The mechanism holds in form: dimensions are gained by closing grains into a sphere and lost by a reading
that can't see a frame's own turn. It fails as a derivation. Neither the sphere nor the chosen direction comes out of
the axioms yet. Gaining stops at the quaternions while axiom 7 asks every meeting to group.

## How we got here (misses kept)

- First reading of "triple numbers": a 3-part *commutative* number groups, so carries no charge. That's why a working
  3-part table had to break grouping.
- A numeric search for a 3-part table that groups two at a time but not fully found none (best miss 1.000). So the
  charged 3-part table can't even keep powers grouped: (e1 e1) e2 − e1 (e1 e2) = (−1, 1, 0).
- The first check that the Hopf reading forgets "only that" turn was circular. It was replaced by a two-way test over 60
  rational pairs.
- A search for alternative 4- and 5-part tables by least squares was too slow and dropped. The 5- and 6-part tables come
  from Zorn's matrices instead.
- Lowering k was the obvious "decay" and doesn't lose dimensions (kept as a bound).

## Open

- ~~**Axiom 7 and the monopole.** Axiom 7 asks meetings to group, and uniform magnetic charge is exactly a failure of
  grouping. So axiom 7 may forbid it, and Jackiw's link (moves group ⇔ charge comes in Dirac steps) would read: the
  operation's grouping is the quantization.~~ Settled in [0.4.4.4.1](0_4_4_4_1__dirac-steps/README.md) (Dec 8, 2026):
  grouping does force Dirac's steps, but the grouping that does it is moves read as frame-to-frame turns (C132, C133),
  not axiom 7's, which joins records and doesn't reach charge (C134).
- What picks the direction in the Hopf step: the sync's form is still open.
- Whether grains under the operation are forced to close up into a sphere. That would make the number system derived.

## Assumptions

- Lean theorems hold over any commutative ring (so over fractions, the axioms' numbers). The octonions are
  `Doubling.oc` with the repo's Cayley–Dickson convention.
- The G2 statements (the 14-dimensional symmetry algebra; the stabilizer of the plane acting as all of so(3)) are checked
  with exact rational linear algebra, not proved in Lean. The three explicit rotations are proved.
- "Every 3-part table has J = det × Q_J" and "only the cross product is rotation-invariant" are checked (random tables;
  an exact solve), not proved in Lean.
- The 7-part and 3-part alternative searches are numeric (least squares). They show nothing was found, not that
  nothing exists. Wedderburn and Zorn's classification (borrowed) is what rules out simple ones.
- Zero divisors in odd sizes, and the point-charge flux, are checked with floats.
- Adams 1960, Bott–Milnor and Kervaire 1958, Massey 1983 and the electroweak S³ × S¹ → S¹ picture are unproven here
  (borrowed). No physics number is used.
- No forced fit: no part was tuned to match Jackiw's rule. The hand-made matrix M was picked to break rotation, not to
  match a target.

## Known vs new

| claim | status | source |
|---|---|---|
| magnetic translations fail to group by charge × volume (a 3-cocycle) | known | Jackiw 1985; Grossman 1985; Wu and Zee 1985 |
| octonions as a model of that failure | known | Günaydin and Zumino 1985; Günaydin, Lüst and Malek 2016 |
| associator on a 3-plane, φ² + ¼\|[x,y,z]\|² = \|x∧y∧z\|², G2 symmetry | known | Harvey and Lawson 1982; Cartan |
| the operation's gap is k² × the table's, so the charge scales as k² | reframing | 0.4.4.2 (C124) |
| a charged 3-part table must pick an axis, with bald spots at its poles | unsure (likely new as stated) | hairy ball: Poincaré 1885, Brouwer 1912 |
| 5-part alternative table inside the split octonions | unsure | Zorn 1933; sextonions: Westbury 2006, Landsberg and Manivel 2006 |
| no 7-dim subalgebra of the split octonions; cross products only in 3 and 7 | known | Massey 1983; subalgebra lists of the split octonions |
| simple alternative algebras: sizes 1, 2, 4, 8, 9, … | known | Wedderburn; Zorn 1931; Schafer 1966 |
| spheres with a multiplication S⁰, S¹, S³, S⁷; division sizes 1, 2, 4, 8 | known | Adams 1960; Bott and Milnor 1958, Kervaire 1958; Hurwitz 1898 |
| Hopf reading forgets the turn about i | known | Hopf 1931; Wu and Yang 1975 (monopole as a Hopf bundle) |
| reading the forgotten turn as axiom 2's own zero of turn | reframing | ours |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the 64 checks.
- [`figures.py`](figures.py) → [`figures/`](figures/): the four pictures (our own drawings, matplotlib only).
- [`Lean_0_4_4_4__Monopole.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_4__Monopole.lean): the 33 theorems.
