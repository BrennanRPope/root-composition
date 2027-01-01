# The operation at more levels: matrices, number systems, tensors (Nov 30, 2026)

**Tree [0.4.4-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · also at 3.2 (spin), 3.3 (Bell), 4.1 (boosts)

Question (Nov 30, 2026): what comes out when the operation's most basic structure is applied at different levels? And at
every level of number system available, including the one above the octonions that is theoretically possible but has
little associativity, the 16-part version (the sedenions)?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **37 of 37 pass** (about a second; numpy).
Numbers in [`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

**Names (v0.6.0).** Read as a line y = m·x + b, the value a has slope m = 1 + k·a (its lift) and intercept b = a; see
[0.7](../0_7__slope-intercept/README.md). On this page the letters go up a level: a matrix value A is the map
X ↦ M·X + A with slope M = I + kA and intercept A, and composing two values multiplies the slopes. Round 3's "slope
v = V/U" is a different slope, the direction of a two-number lift U + V·ε, and keeps the literature's letter v.

**Where the dial stands.** On this page the dial k is an ordinary number, so it may be written in front, k·ab. The operation itself
has it between the two, a + b + a·k·b, which is the same whenever k slides past a. When the dial is a matrix too, as in
[Try 2](#try-2-only-one-dial-l6-l7-the-dial-becomes-a-matrix-and-only-its-rank-survives), only the second way groups for every
dial (`circN_assoc_iff` in [Lean](../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4__LawNonComm.lean), which reads the rest off the
base file; [page 9.2.5.9.2](../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_2__where-order-matters/README.md)).

## The result first

**The same law, a ∘ b = a + b + k·ab with lift (slope) m = 1 + k·a, runs unchanged on matrices, on every number system up to the
quaternions, and on tensors, and at each level something new shows up.**

- **Matrices:** everything carries over (identity 0, inverse −A(I + kA)⁻¹, the slope M = I + kA multiplies), except that order now matters
  by exactly k·[A, B], the order gap (M₁ − I)B₂ − (M₂ − I)B₁ of y = Mx + b with B = A. The wall stops being a point and becomes a surface, "A has an eigenvalue −1/k", and a 2×2 path can
  turn round it where a number has to go through it.
- **Only one dial?** The dial can grow into a matrix K (A ∘ B = A + B + AKB), but rescaling wipes out everything about K
  except one whole number, its rank: how many directions are curved and how many are flat. If the operation must also respect
  the transpose, what survives is K's signature instead, the same kind of count as spacetime's (+, −, −, −).
- **The half turn:** with 2×2 complex or quaternion values it falls out of the operation. A full 2π turn takes the composite to
  the value −2/k, the mirror image of the identity across the wall, and it takes 4π to come home. With 3×3 vector values
  there is no half turn. So the operation allows both, and the size of the values picks.
- **The number-system ladder:** the operation keeps its grouping (associativity) on reals, complex numbers and quaternions, keeps
  only a weaker grouping on octonions, and loses both on the sedenions, where extra walls appear: two values that are both
  off the wall can compose onto it.
- **Tensors:** (I + kA) ⊗ (I + kB) is the lift of (A ⊗ I) ∘ (I ⊗ B), so joining two systems is the operation itself. The same turn
  on both sides leaves exactly one two-spin state alone (the singlet), and that, with a linear readout, forces Bell's
  −cos θ. Joining alone never entangles.
- **Round 2, the dial as a signature:** with the dial K = diag(1, −1, −1, −1), the changes of variable that keep the operation
  are exactly the Lorentz group. The operation allows every signature and picks none by itself. But on 2×2 Hermitian values the
  law's own wall is a light cone with its tip at the old wall −1/k, and the rung decides the shape of spacetime: one time
  direction always, and 2, 3, 5 or 9 space directions for real, complex, quaternion or octonion entries. Complex entries,
  the same choice that gave the half turn, give (1, 3). A "fractional rung" between number systems is a dead end.
- **Round 3, back to the first steps:** going from one number to two adds a second dial, s = ε², and it is 1/c². Slopes then
  compose by (v₁ + v₂)/(1 + s·v₁v₂): Galileo at s = 0, Einstein for s > 0, turning for s < 0. The wall is a point, a line or
  a light cone, and the s > 0 cone is a slice of round 2's cone. The boost gap reads differently from here: a boost is the
  law applied on both sides, A ∘ X ∘ A†. It keeps the wall and slides the identity along the hyperbola at distance 1/|k|
  from the cone's tip, the same 1/|k| radius as before.
- **Round 4, can the operation pick spacetime by itself?** Not by itself, but two plain rules about readouts do it. If readouts
  are real (a sum of squares is zero only when each is zero) and mixing two values on the identity's side never lands on the
  wall, only one time direction survives: s > 0 in the 1 → 2 step, and (1, n) in general. If two systems can be read from
  their parts, only complex entries survive, so n = 3. Associativity, inverses and the half turn rule out nothing: the
  Euclidean quaternions have all three. The boost gap is structural in every signature.

All the maths underneath is known (Hamilton 1843, Sylvester 1852, Frobenius 1878, Hurwitz 1898, Jacobson's circle
composition, the spin double cover, Bell and CHSH, the Lorentz group and its SL(2, C) cover, Kugo and Townsend's
1983 link between division algebras and spacetime dimensions 3, 4, 6, 10). What is new here is reading all of it as one law with one dial, and the
three readings that gives: the half turn as "2π lands on the far side of the wall", "only one dial" answered by the dial's
rank or signature, and "joining is the operation, entangling is not".

![fig1](figures/1-number-ladder.png)

*Figure 1. A: the worst miss of three properties over 200 random tries on each rung of the Cayley–Dickson ladder. Green holds
(rounding level), red breaks. B to D: the three 2D number systems. The wall (lifts that can't be undone) is a point for
complex numbers, a light cone for split-complex numbers, and a line for dual numbers.*

## Where we started

Two earlier rounds had already put matrices into the axioms.
[3.2.16 spin-3d](../../3__quantum/3_2__spin-i-tie/3_2_16__spin-3d/README.md) (round 16) showed that two of the operation's flips glue into
3D spin if they anticommute, and found the 720° return as a matrix fact.
[3.2.20 matrix-operation](../../3__quantum/3_2__spin-i-tie/3_2_20__matrix-operation/README.md) (round 18) found that with matrix values the operation
stays associative but order matters by k·(AB − BA). And the [Born page](../../3__quantum/3_3_1__born-from-operation/README.md) left the half
turn as "a fact about spin, not about the operation". An earlier discussion added three unchecked claims: the
matrix wall is "A has an eigenvalue −1/k", tensoring two lifts gives the operation with A ⊗ I and I ⊗ B, and quaternions might give
the half turn directly. This round checks those claims and goes level by level.

## Try 1: matrices (L1 to L5). Everything carries over, and the wall grows

With n × n matrices, L1 checks that the operation is still associative, 0 is still the identity, and (I + kA)(I + kB) = I + k(A ∘ B),
so the lift still turns the operation into multiplication (200 random complex matrices, misses near 10⁻¹⁴). L2: the inverse is
−A(I + kA)⁻¹, the matrix version of −a/(1 + ka), and it is the same on either side because A and (I + kA)⁻¹ commute. L3: the
only change is order, A ∘ B − B ∘ A = k[A, B].

L4 confirms the assistant's first claim: the wall is every A with det(I + kA) = 0, which is every A with an eigenvalue −1/k.
For numbers that is one point. For matrices it is a whole surface, and that changes what paths can do. Take the trip from the
identity 0 to the value −(2/k)·I, whose lift is −I. A number has to pass through the wall to get there, because its lift goes
from 1 to −1 through 0. A 2×2 real matrix can go round: let the lift be a rotation by an angle growing from 0 to π. Its
determinant stays 1 the whole way, and it still ends at −I (figure 2A). That trip round the wall is what the half turn will
turn out to be.

L5 confirms that a single number k still scales away: k(A ∘ₖ B) = (kA) ∘₁ (kB), exactly as for numbers.

![fig2](figures/2-round-the-wall-and-half-turn.png)

*Figure 2. A: two paths from value 0 to value −(2/k)·I. The straight one hits the wall; the turning one never comes near it.
B: a 2×2 complex lift turned by θ. Directions come back after 2π, the composite only after 4π. C: with 3×3 values the
composite is back after 2π.*

## Try 2: only one dial? (L6, L7). The dial becomes a matrix, and only its rank survives

The question here is whether there should be another constant, or only one dial. With matrices there is a natural second
kind of dial: put a matrix K in the middle, A ∘ B = A + B + AKB. L6 checks that this is still associative with lift I + KA,
so it is a legitimate law. Is it new, or does it rescale away like k? Partly. Changing variables A → PAQ (any invertible
P, Q) turns the operation with K into the axioms with QKP, so everything about K washes out except its rank. For 3 × 3 matrices
there are exactly four laws: rank 3 (the ordinary law), rank 2, rank 1, rank 0 (plain adding). The rank shows up as the
size of the flat part, the values that compose by plain adding against everything: n(n − r) of them (figure 3).

L7 adds one requirement: the operation should respect the transpose, (A ∘ B)ᵀ = Bᵀ ∘ Aᵀ, which holds when K is symmetric. Then the
only changes of variable allowed are A → PAPᵀ, which change K to PᵀKP, and Sylvester's law of inertia says those keep K's
signature: how many directions curve one way, how many the other, how many are flat. With K = diag(1, −1, −1, −1), all 100
random tries kept (1, 3).

So the answer to "only one dial?" at this level is: one dial, but the dial is a count of directions, and with the transpose
kept it is a signature. For numbers that count is just "k is zero or not" (or, keeping the transpose, the sign of k).

![fig3](figures/3-matrix-dial-rank.png)

*Figure 3. Diagonal values A = diag(a₁, a₂) and the wall for three dials. Rank 2 is the ordinary law with two wall lines; rank 1
curves one direction and leaves the other flat; rank 0 is plain adding.*

## Try 3: the half turn (N2, S1, S2). The operation gives it with 2×2 or quaternion values

The lift group acts on values by conjugation, A → UAU⁻¹, and S1 checks that this is an automorphism of the operation:
U(A ∘ B)U⁻¹ = (UAU⁻¹) ∘ (UBU⁻¹). It also checks that U and −U act the same way. So the 2-to-1 between lifts and the turns
they make on values is the operation's own, not something added.

Now turn by θ with the 2×2 lift exp(−iθσ_z/2). S1: the lift never touches the wall, σ_x turns by θ, and at 2π the lift is −I,
so the composite value is −(2/k)·I. At 4π it is back at I and the value is back at 0. N2 does the same with quaternion
values: the unit-quaternion lift turned by θ turns 3D directions by θ, and at 2π the value is −2/k. S2: with 3×3 real values
the lift is the rotation matrix itself and is back at I after 2π.

This changes what the Born page said. The half turn is no longer an extra spin fact the operation can't see. It is the operation with
2×2 complex or quaternion values, where a full turn carries the composite round the wall to the mirror image of the
identity. What the operation does not decide is the size of the values. Choosing 2×2 complex values (equivalently quaternions,
the smallest associative numbers with three turning directions) is still a choice.

## Try 4: up the number-system ladder (N1, N3, N4, N5). Grouping ends at the quaternions

The Cayley–Dickson construction doubles a number system each step: reals (1 number), complex (2), quaternions (4),
octonions (8), sedenions (16). N1 runs the operation on 200 random triples at each rung (figure 1A).

- Reals, complex numbers, quaternions: associative to rounding.
- Octonions: not associative (miss about 10²), but still alternative: (a ∘ a) ∘ b = a ∘ (a ∘ b).
- Sedenions: neither.
- On every rung, k still rescales away.

N3 looks at the wall. Up to the octonions the size of a product is the product of the sizes, so a lift is non-zero exactly
when it can be undone, and the wall is the single value −1/k. On the sedenions that fails: the lift e₁ + e₁₀ times a certain
non-zero lift is 0. So two values that are both off the wall compose to exactly −1/k. The sedenions grow extra walls.

N4 looks sideways at the 2D rung, where there are three ways to square the new unit: i² = −1 (complex), j² = +1
(split-complex), ε² = 0 (dual). The wall is a point, a pair of crossing lines (a light cone), and a single line
(figure 1B to D). The light cone is the same shape as special relativity's: with split-complex values the operation's wall is the
speed of light.

N5 checks the assistant's other claims. The commutator of two lifts is k²[A, B]. For the generators of 3D turns that is the
cross product, and for pure quaternions the product itself is −(dot product) + (cross product) in one go (Hamilton's 1843
discovery), so the lift commutator is 2k²(p × q).

## Try 5: tensors and Bell (T1 to T4). Joining is the operation; entangling is not

T1 confirms the assistant's tensor claim: (I + kA) ⊗ (I + kB) = I + k[(A ⊗ I) ∘ (I ⊗ B)], and the two parts commute, with
product A ⊗ B. So the operation's k·ab term is literally the k·A ⊗ B cross term when two systems are joined.

T2: give both sides the same turn, L ⊗ L. Exactly one two-spin state is left alone by every such turn: the singlet. T3:
any correlation that is unchanged by turning both sides together and is linear in each side's setting has to be c·cos θ, and
perfect anticorrelation at θ = 0 fixes c = −1. So Bell's −cos θ and CHSH 2√2 come out. A local hidden rotation (a uniform
hidden angle, deterministic ±1 answers) gives the straight line and CHSH 2 (figure 4A).

That answers the Born page's open question about the hidden rotation's weighting, but not the way we hoped. The cosine does
not come from weighting a hidden rotation. It comes from the invariance plus the linear readout, and the linear readout is
the Born (trace) rule, the one assumption still open on that page.

T4 is a bound worth keeping. Joining by the tensor law never entangles: the lift of (A ⊗ I) ∘ (I ⊗ B) is always a plain product
(operator Schmidt rank 1). To entangle you need a joint value that isn't built from the two sides, such as σ_z ⊗ σ_z, which
turns |++⟩ into an evenly entangled state.

![fig4](figures/4-tensors-and-bell.png)

*Figure 4. A: the correlation forced by the tensor-lifted turn and a linear readout, against a local hidden rotation. B: what
came from the axioms, what is still put in, and the bound.*

## Round 2: the dial as a signature (G1 to G5, F1)

Round 1 opened the core of the effort: exploring the operation and seeing how far it can be stretched. Round 2 keeps
pushing. Three questions: which signatures survive, does anything
pick spacetime's (1, 3), and does the wall become a light cone? Plus a side question: could k measure how much
commutativity is lost, a "fractional rung" between number systems?

**Which signatures survive, and does the operation pick one? (G1, G2).** Take 4 × 4 values with the dial K = diag(1, −1, −1, −1).
A change of variable A → PAPᵀ keeps the operation exactly when PᵀKP = K, and those P are the Lorentz group: boosts and turns. G1
checks 50 random ones, and a plain stretch breaks the operation. So the operation with this dial has Lorentz symmetry built in. G2 is
the honest other half: all five signatures (4,0), (3,1), (2,2), (1,3), (0,4) give a perfectly good law. The dial version
allows spacetime's signature but doesn't choose it.

**A miss, then a better place to look (G3, G4).** The choice turned up somewhere else: in the values themselves. The 2×2
complex values that gave the half turn include the Hermitian ones, tI + xσ_x + yσ_y + zσ_z, and their determinant is
t² − x² − y² − z². That is spacetime's (1, 3) form, already inside the half-turn values. G4 then reads the operation's own wall on
these values: det(I + kX) = 0 is exactly the light cone (1 + kt)² = k²(x² + y² + z²), with its tip at the old wall −1/k
(figure 5A). The identity 0 sits inside the future half of that cone. So in the round-1 language, the wall that was a point
for numbers grows into a light cone for 2×2 Hermitian values.

G3 runs the same thing up the ladder. 2×2 Hermitian values with real, complex, quaternion or octonion entries have a
determinant with exactly one time direction and 2, 3, 5 or 9 space directions: spacetimes of 3, 4, 6 and 10 dimensions
(figure 5B). So "one time direction" is forced by the 2×2 shape, and the number of space directions is set by the rung.
Complex entries give (1, 3). (The 3, 4, 6, 10 pattern is known, Kugo and Townsend 1983, and the 10 is the dimension of
superstring theory. The octonion line here is the determinant formula only; the operation loses its grouping there.)

**Does the turning group become the Lorentz group? (G5).** Partly. 2×2 lifts L with det 1 act on Hermitian values by
X → LXL†, keep the determinant, so keep the light cone, and L and −L give the same Lorentz map: SL(2, C) covers the Lorentz
group 2-to-1, the half turn again. But only the turning part (L† = L⁻¹) also keeps the operation's product. A boost keeps the
cone and moves the product (miss about 8). Boosts do keep the product as similarities, X → LXL⁻¹, but then Hermitian values
stop being Hermitian. So the wall has full Lorentz symmetry, and the operation's product has the turning part of it. That gap is
the honest edge of this round.

**A fractional rung? (F1). A dead end, kept.** Scale the quaternion cross term by t, so t = 0 is commutative and t = 1 is the
quaternions. The operation is associative only at t = ±1 (figure 5C); everywhere in between, grouping fails by 1 to 100. And the
bracket alone, [eᵢ, eⱼ] = t·εᵢⱼₖeₖ, rescales any t ≠ 0 back to t = 1 (in Lie theory t → 0 is a contraction, İnönü and
Wigner 1953). Same story as k itself: up to rescaling, how much commutativity is lost is all or nothing.

![fig5](figures/5-dial-as-signature.png)

*Figure 5. A: the operation's wall det(I + kX) = 0 on 2×2 Hermitian values is a light cone with its tip at −1/k; the identity is
inside the future cone. B: one time direction on every rung, and 2, 3, 5, 9 space directions. C: scaling the cross term breaks
the operation except at the quaternions (t = ±1).*

## Round 3: back to the first steps, 0 → 1 → 2 (D1 to D6)

After round 2, the next step was to start on the derivation, pulling any lever that showed up, but first to look from a
more fundamental place: going from zero to one, or from one to two.

**From 0 to 1.** With no numbers (just 0) there is nothing to compose and no dial. One number brings one dial, k, which puts
a wall at −1/k and a length scale 1/|k|; up to rescaling there are two laws, flat (k = 0) and curved.

**From 1 to 2: a second dial (D1 to D3).** Two numbers x + yε need a rule for ε², and the rule is a dial s = ε². D1: for every
s the operation stays associative and commutative, the lift's size N(u) = U² − sV² multiplies, and the inverse is −a·ū/N(u). D2:
the wall is a point for s < 0 (complex), a line for s = 0 (dual), and two crossing lines through −1/k with slopes ±1/√s for
s > 0 (split-complex, a light cone) (figure 6A). As s comes down to 0 the cone's two lines close into one line; below 0 they
shrink to a point. D3: k and s are two separate dials. Neither can be traded for the other, and each rescales to its sign,
so the 2D step has four laws: plain adding, and curved with s = −1, 0 or +1. The count goes 1, 2, 4 as the steps go 0, 1, 2.

**The lever: s is 1/c² (D4).** The slope v = V/U of a lift composes by (v₁ + v₂)/(1 + s·v₁v₂). At s = 0 speeds just add
(Galileo); at s = 1/c² it is Einstein's velocity addition, and no number of steps passes c; at s < 0 it is the tangent
addition of turning, which wraps round (figure 6B). So the first rung's dial k is one over a radius, and the second rung's
dial s is one over a speed squared. Both rescale to their sign; both go flat at 0.

**The seed of round 2's cone (D5).** The s = +1 numbers are exactly the values tI + zσ_z, the (t, z) slice of round 2's 2×2
Hermitian values: they compose the same way and their size is the determinant. So the split-complex light cone is the 1+1
seed of round 2's light cone.

**The boost gap, read again (D6).** In 1+1 a boost multiplies the lift by cosh φ + ε sinh φ, which is just composing with a
fixed value by the operation. That moves the identity, so a boost was never going to be a symmetry that fixes 0. In 3+1 the same
thing happens on both sides: a boost is A ∘ X ∘ A†, with lift L(I + kX)L†. D6 checks that this keeps the wall, that two boosts
in a row are one boost, that a turn leaves 0 where it is, and that a boost carries 0 to a value whose lift has determinant 1:
the hyperbola (1 + kt)² − k²|x|² = 1, at distance 1/|k| from the cone's tip, inside its future half (figure 6C). So round 2's
"gap" is a feature: turns are the operation's symmetries, and boosts are the operation itself, moving the identity along the hyperbola of
radius 1/|k|. That radius is the one the repo has had for k since its first rounds, now measured as a time from the wall.

![fig6](figures/6-one-to-two-dial.png)

*Figure 6. A: the wall as s turns, from a point to a line to a light cone. B: fifteen steps of slope 0.3 composed by the operation
for s = 0, 1 and −1. C: in the (t, z) plane, the wall is a cone with its tip at −1/k, and boosts slide the identity along the
hyperbola at distance 1/k from the tip.*

## Round 4: can the operation pick one time direction by itself? (E1 to E7)

Goal: turn round 2 into a derivation, so the operation picks the Lorentzian
signature instead of just allowing it. Five questions, answered in the order that gave the quickest honest answer.

**Do associativity, an inverse and the half turn pick (1, n)? No (E3, E7).** The quaternions are the counterexample: the operation
groups, every value off one point has an inverse, and round 1 found the half turn. Their size form has signature (4, 0), no
time direction at all. And E7 finds the half turn in (1, 2) as well, real symmetric values, where a lift turned by α turns
values by 2α. The half turn picks nothing. A miss, kept.

**One special direction: the identity's side of the wall (E2, E3).** The lift 1 + k·a singles out the identity, and the
wall cuts the lifts into regions. Ask one thing of the identity's region: mixing two values in it (the k = 0 "alternatives
add" step from the Born page) should never land on the wall. That is convexity. In the 1 → 2 step it fails for s < 0, since a
turn joins 1 to −1 round the wall and their average 0 is on it, and it holds for s ≥ 0 (figure 7A). In 4D it holds only for
(1, 3); for (2, 2), (3, 1) and (4, 0) the same turn joins e₀ to −e₀ and the average is on the wall. So "mixing stays on the
identity's side" forces exactly one time direction. The proof works for any (1, n): it is the reverse triangle inequality of
relativity.

**Real readouts pick s > 0, the operation's link between k and s (E1).** Round 3 found k and s are separate dials. A second plain
rule picks the sign of s: readouts should be real, meaning a sum of squares is zero only when each term is zero (Jordan, von
Neumann and Wigner's "formally real", 1934). Complex numbers fail (1² + i² = 0), dual numbers fail (ε² = 0), split-complex
numbers pass. So with real readouts the 1 → 2 step is Einstein's, not Galileo's or a turn. With convexity, that rules out
s ≤ 0 twice over.

**The cost: grouping (E4).** On 2×2 Hermitian values the matrix law leaves the Hermitian ones (XY isn't Hermitian). Keeping
values Hermitian forces the symmetrised product (XY + YX)/2, Jordan's product, and then the operation only groups for powers of
one value. This is quantum mechanics' own split: values (observables) compose by the Jordan product, lifts (transformations)
by the associative one.

**The boost gap (E5). Structural, in every signature.** The two-sided law A ∘ X ∘ A† from round 3 is exactly Jordan's
quadratic map, P(a)x = 2a·(a·x) − a²·x. In Jordan theory, symmetries that fix the identity form a compact group (the turns),
and boosts always sit in the larger structure group (Koecher, Vinberg; Faraut and Korányi 1994). So no signature lets boosts
keep the product. The gap is a fact about cones, not a flaw to fix. A negative, kept.

**Does anything pick n = 3? Yes, a known one (E6).** Ask that two systems be fully read from readouts on their parts (local
tomography). One 2×2 Hermitian system has 3, 4 or 6 parameters for real, complex or quaternion entries. Two systems' parts
multiply to 9, 16 or 36; the joint 4×4 system has 10, 16 or 28. Only complex entries match (figure 7C). Octonions have no
4×4 joint system at all. So n = 3 is picked by "composites are read from their parts" (Araki 1980, Wootters 1990, Hardy 2001;
Masanes and Müller 2011; and Müller and Masanes 2013 derive the three dimensions of space from two bits being able to
interact, which links to round 1's finding that joining alone never entangles).

![fig7](figures/7-what-picks-one-time.png)

*Figure 7. A: the identity's side of the wall (green) for s < 0, s = 0 and s > 0. B: which requirement rules out which
signature. C: parameters of two systems' parts multiplied against the joint system; only complex entries match.*

So the answer to "does the operation pick (1, 3) by itself?" is no, and the shortest honest version is: the operation plus two readout
rules does. Real readouts with mixing on the identity's side give one time direction; reading composites from their parts
gives three space directions. Both rules are known theorems in the foundations of quantum theory. What is new here is that
they land on the operation's wall: the light cone they select is the wall at −1/k.

## Where the operation stops modelling well (kept on purpose)

- **Octonions:** the operation loses its grouping. Composing three steps depends on how you bracket them, so there is no lift group.
- **Sedenions:** extra walls. Two values off the wall can compose onto it, and sizes stop multiplying.
- **Tensors:** the operation joins systems but can't entangle them. Entanglement needs a joint value from outside the joining rule.
- **The half turn:** the operation allows it and allows its absence. The size of the values decides, not the operation.
- **Boosts:** on 2×2 Hermitian values the operation's product keeps only the turns. Round 3 reads boosts as the operation applied on
  both sides, which moves the identity, so they are not symmetries that fix 0.
- **A fractional rung:** no associative law sits between the commutative case and the quaternions.
- **Picking spacetime:** the operation alone allows every signature; associativity, inverses and the half turn don't narrow it.
  It takes readout rules from outside the operation.
- **Grouping on observables:** keeping values Hermitian costs associativity (Jordan product).

## What's open, and whether each is a lead

- **The light cone as the operation's wall.** A lead, and the strongest on this page. Round 2 answered round 1's question: on 2×2
  Hermitian values the wall is a light cone with its tip at −1/k, and complex entries (the half-turn choice) give (1, 3).
  Round 3 reread the boost gap: boosts are the operation on both sides, sliding the identity along the hyperbola of radius 1/|k|.
  Open: does the full Lorentz picture (turns fix 0, boosts move it at proper time 1/|k|) say anything new, for example
  reading k as an inverse proper time or mass scale? Testable here, tied directly to quantum gravity, one of the main goals.
- **Spacetime from the axioms plus readout rules (round 4).** A lead, a modest one. The open part is whether the two readout
  rules (real readouts with convex mixing; composites read from parts) can be said in the operation's own terms, for example
  convexity as "k = 0 mixing never crosses the wall", which is how round 4 phrased it. If both can, the operation picks (1, 3).
- **The second dial s = 1/c².** A lead for the agenda item "speed of light = composition speed limit": in the 1 → 2 step
  the speed limit is a dial of the operation. Open: is there a reason, from the axioms, for s > 0 over s ≤ 0?
- **The dial as a signature.** Settled for this page: the dial K = diag(1, −1, −1, −1) has the Lorentz group as its symmetry,
  but the operation allows every signature, so this alone doesn't choose spacetime.
- **A fractional rung.** Closed, a negative kept for its bounds.
- **The half turn as "2π lands across the wall".** A lead, because it moves an assumption on the Born page into the axioms.
  What is left is a reason, from the axioms, to prefer 2×2 complex (or quaternion) values over 3×3 real ones.
- **Split-complex values and the light cone.** Worth one round alongside the signature: the operation's wall is the speed of light
  there, which ties to the "speed of light = composition speed limit" item on the agenda.
- **The ladder and the tensor bound.** Settled boundary results, no more work: where grouping ends, and that joining never
  entangles.
- **Bell's weighting.** Not a lead by itself. It reduces to the Born page's one open assumption, the linear readout.

## Assumptions

- Checks are numerical (random matrices and numbers, misses near 10⁻¹⁴), not Lean proofs. The identities in L1 to L3, L5, T1
  and N5 are short algebra that holds in any ring; the rank and signature statements rest on standard linear algebra
  (rank normal form, Sylvester's law).
- L6 shows the rank is the only invariant under A → PAQ; that the laws with different ranks are truly different is shown
  here only through the size of the flat part, which is one invariant.
- L7 adds a requirement the operation doesn't have by itself: respecting the transpose.
- The half turn uses the standard spin generators σ/2 as the values that turn directions; picking 2×2 values is a choice.
- T3 assumes a linear readout (expectation = trace of state times value) and perfect anticorrelation at equal settings.
- G3's octonion line uses the determinant formula t² − z² − |w|² only; no octonion matrix is built.
- G4 and G5 work on the Hermitian slice of 2×2 values; the operation's product does not keep that slice (XY isn't Hermitian).
- D2 and D3 use a grid and a circle of directions to count wall points; the formulas behind them are exact.
- D6 uses pure boosts L = exp(H/2) with H Hermitian and 2×2 Hermitian values; the identity's orbit is checked for boosts only.
- Round 4's selections rest on two added requirements: real readouts (formally real) and convex mixing on the identity's
  side; and, for n = 3, local tomography. None of them is the operation by itself. E3's convexity test samples 4000 pairs for (1, 3)
  and uses one explicit path for the others; E6 counts parameters only.
- The sedenion zero divisor depends on the Cayley–Dickson sign convention used in `checks.py`; other conventions move it to
  other units but zero divisors exist in all of them.

## Already known vs new here

| Claim | Status |
|---|---|
| Matrix circle composition A + B + AB, its inverse and associativity | Already known: Jacobson's quasi-regularity and the circle (adjoint) composition (Perlis 1942, Jacobson 1945) |
| A + B + AKB depends only on rank(K) | Already known in the theory of sandwich semigroups of matrices (Dolinka and East 2018, as we recall it; not reread for this page) |
| Congruence keeps the signature | Already known: Sylvester 1852 |
| Associative up to quaternions, alternative at octonions, sedenion zero divisors | Already known: Frobenius 1878, Hurwitz 1898, Artin; sedenion zero divisors (Moreno 1998) |
| Point, light cone, line for complex, split-complex, dual | Already known: Clifford 1873; Yaglom's three geometries |
| pq = −p·q + p × q; commutators give the cross product | Already known: Hamilton 1843; Lie |
| SU(2) → SO(3) is 2-to-1; 4π return | Already known: Rodrigues, Hamilton, Pauli 1927 |
| Singlet invariance, −cos θ, CHSH 2√2 vs 2 | Already known: Bell 1964, CHSH 1969, Tsirelson 1980 |
| The dial's rank or signature as the answer to "only one dial?" | New here (a reading) |
| The half turn as the operation's composite landing at −2/k, the mirror of the identity across the wall, and a turning path going round the wall | New here (a reading) |
| Law with dial diag(1,−1,−1,−1) has Lorentz symmetry; every signature lawful | Lorentz group and Sylvester known; the dial reading is new here |
| det of a 2×2 Hermitian matrix is the Minkowski form; SL(2, C) covers the Lorentz group 2-to-1 | Already known: Cartan, Penrose's spinors |
| 2×2 Hermitian over R, C, H, O gives spacetime dimensions 3, 4, 6, 10 | Already known: Kugo and Townsend 1983; Sudbery 1984; Baez and Huerta 2010 |
| The operation's wall on 2×2 Hermitian values is a light cone with its tip at −1/k | New here (a reading of the known determinant identity) |
| Turns keep the operation's product on the Hermitian slice, boosts don't | New here as a statement about the operation; the algebra is elementary |
| Scaling the cross term breaks associativity except at ±1; brackets contract | Contractions known (İnönü and Wigner 1953); the fractional-rung test is new here (negative) |
| Three planar number systems: point, line, light cone; Galileo vs Einstein addition | Already known: Clifford 1873, Yaglom 1979 (*A Simple Non-Euclidean Geometry and Its Physical Basis*) |
| s = ε² as a second dial of the operation, separate from k, each rescaling to its sign | New here (a reading) |
| A boost as the operation on both sides, moving 0 along the hyperbola of radius 1/|k| | The hyperboloid SL(2,C)/SU(2) is known; the reading through the operation is new here |
| Formally real algebras; Jordan product for observables | Already known: Jordan, von Neumann and Wigner 1934 |
| Only Lorentzian forms have a convex positive cone; symmetric cones; boosts in the structure group | Already known: Koecher 1957, Vinberg 1963, Faraut and Korányi 1994 |
| Local tomography picks complex entries; three space dimensions from interacting bits | Already known: Araki 1980, Wootters 1990, Hardy 2001, Masanes and Müller 2011, Müller and Masanes 2013 |
| Convexity read as "k = 0 mixing never crosses the operation's wall", picking one time direction; the boost gap as structural | New here (a reading) |
| Joining by the tensor law never entangles | Known as algebra (product operators); new here as a bound on the operation |
