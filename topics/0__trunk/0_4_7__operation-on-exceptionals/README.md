# The operation on the exceptional Lie algebras: F4, E6, E7, E8 (Nov 30, 2026)

**Tree [0.4.7-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · follows [0.4.4](../0_4_4__operation-at-levels/README.md), [0.4.5](../0_4_5__operation-across-lie-families/README.md) and the [Lie map, 0.4.6](../0_4_6__lie-map/README.md) · also at [7.1.3](../../7__pure-math/7_1_3__groups-lie/README.md) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Brennan, Nov 30: "I want to understand where my law ... is missing ... if we just compare all of the known Lie algebras",
then "let's start a couple threads on the pieces that we know we haven't touched." This page takes the exceptionals;
SU(3) is [0.4.5.1](../0_4_5__operation-across-lie-families/0_4_5_1__su3/README.md), and the map of all of them is [0.4.6](../0_4_6__lie-map/README.md).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **29 of 29 pass**, and round 2,
[`checks_e8.py`](checks_e8.py) → [`checks_e8_output.txt`](checks_e8_output.txt), **8 of 8 pass** (each script under a
second; numpy). Figures: [`figures.py`](figures.py) (Pillow).

## The result first

**The operation reaches all four rows of the magic square, E8 included, once it is stacked twice (round 2).** On 3 × 3
Hermitian octonion matrices (the Albert algebra), the symmetries of the operation's wall are E6, the ones that also fix the
identity are F4, and the operation's own moves (shift, multiply) plus its undo a ↦ −a/(1 + k·a) generate E7. Stack once more,
E7 acting on the wall's cubic polynomials (56 of them) next to the operation on a line, and the Jacobi identity has exactly one
way to join them: a 248-dimensional Lie algebra, E8(−24) (section 6). The operation itself stops grouping at the 3 × 3 level,
even for real matrices, and its miss is exactly an F4 turn. One rung down, on 2 × 2 values, the same three moves give the
conformal group of 4-dimensional spacetime, so(4,2).

![fig1](figures/1-magic-square-map.png)

All the Lie algebras on the map are known math (Freudenthal, Tits, Koecher), and so is the E8 construction (Freudenthal's
triple systems). What is ours is the route: every cell is computed from the operation's own pieces (its wall, its
multiplications, its undo, and the operation on a line), not looked up.

## The journey

### 1. Why not just drop the operation into E8?

The literature check ([0.4.5](../0_4_5__operation-across-lie-families/README.md)) found that "1 + k·a" turned into a group
element is the Cayley transform, and Cayley fails for every exceptional group. So we didn't try that again. The
exceptionals are not groups of ordinary matrices you can put a dial on. They are symmetries of something: G2 of the
octonions, F4 and E6 of the **Albert algebra**, the 27-dimensional space of 3 × 3 Hermitian matrices with octonion
entries. So the plan was to put the operation on those spaces and see what its symmetries are.

The checks build the octonions by doubling (A1), the four algebras h3(R), h3(C), h3(H), h3(O) (6, 9, 15, 27 dimensions),
and Jordan's product a·b = (ab + ba)/2, the only product that keeps the matrices Hermitian (A2). The size of a matrix is
Freudenthal's cubic norm N, which is the determinant for real matrices (A3).

### 2. First miss: the operation stops grouping, already at R

Put the operation on these matrices: a ∘ b = a + b + k·a·b. It is commutative and 0 is its identity (B1). But it does not group:
a ∘ (b ∘ c) ≠ (a ∘ b) ∘ c, and that is true for plain real symmetric 3 × 3 matrices, not only octonion ones (B2). Jordan's
product isn't associative, so the operation built on it isn't either.

![fig2](figures/2-where-the-law-groups.png)

The miss has an exact shape (B3, B4):

  a ∘ (b ∘ c) − (a ∘ b) ∘ c = k² [L_c, L_a] b,

where L_a is "multiply by a". The bracket [L_c, L_a] is a derivation of the algebra, which on h3(O) is an element of F4.
**So where the operation fails, it fails by an F4 turn applied to b.** One rung down, on the octonions themselves, the same
miss is k² times the associator (pq)r − p(qr) (E2), the object G2 is built to keep (G2 has dimension 14, E1). Each rung
up the ladder, the operation's miss lands in the next exceptional algebra.

Where it still groups: on powers of one value (B5) and on values in one frame, i.e. diagonal matrices (B6). Those are the
pieces where Jordan's product is ordinary multiplication.

### 3. The wall is three sheets

The wall is where 1 + k·a can't be undone: N(1 + k·a) = 0. It is a cubic in k (C1), and for every Albert value it has
three real roots, k = −1/λ for the three eigenvalues λ (C2, 200 random values). Same picture as the matrix level's
det(I + kA) = 0, with N in place of det.

![fig3](figures/3-wall-three-sheets.png)

A second miss: N(1 + k(a ∘ b)) is not N(1 + k·a)·N(1 + k·b) (C3), so the wall is not kept by the operation's composition. What
does keep it is Jordan's quadratic map U_x y = 2x·(x·y) − x²·y: N(U_x y) = N(x)² N(y), and U_x moves the identity to x²
(C3). That is the boost the levels page found ([0.4.4](../0_4_4__operation-at-levels/README.md), E5), still working at 3 × 3.

### 4. What keeps the wall: E6. What also fixes the identity: F4

Ask for every linear map that keeps the wall N = 0 (infinitesimally). Solving that on random points gives dimensions 8, 16,
35, 78 for R, C, H, O (D1): sl3(R), sl3(C), su*(6) and **E6**. The ones that also fix the identity have dimensions 3, 8,
21, 52 (D2): so(3), su(3), sp(3) and **F4**, and all 52 are derivations (D3), so F4 is exactly the set of symmetries of
the operation itself on the Albert algebra.

Counting compact (turn) and noncompact (boost) directions with the trace form gives 3 + 5, 8 + 8, 21 + 14, 52 + 26 (D4).
Noncompact minus compact is 2, 0, −7, −26: the real form is E6(−26), the one whose name records that −26.

![fig4](figures/4-turns-and-boosts.png)

This is the 3 × 3 sequel of the 2 × 2 result (0.4.4): there the wall keepers were the Lorentz algebras so(1, 2) ... so(1, 9)
of 3-, 4-, 6- and 10-dimensional spacetime. Here they are E6 and its cousins.

The 26 boosts are the operation's own multiplications. "Multiply by a" moves the wall by tr(a) (D5), so for traceless a it keeps
it, and E6 = F4 + {L_a : tr a = 0} (D6). Multiplications and their brackets give all 79 directions of E6 plus scale (D8).
As in 0.4.5, the operation's straight lift 1 + k·L_a misses the symmetry; exp(k·L_a) keeps it (D7).

### 5. E7: the operation's undo is the missing piece

The conformal algebra of a Jordan algebra has three parts: translations (x ↦ x + b), the structure maps (x ↦ m·x, the
E6 + scale above) and inversions (Kantor, Koecher, Tits). In the operation's letters, y = mx + b already supplies the first
two. What about inversions?

The operation has one built in: its undo. The inverse of a under the operation is

  undo(a) = −a(1 + k·a)⁻¹ = −1/k + (1/k)(1 + k·a)⁻¹,

which is Jordan's inversion moved so its pole sits on the wall (G1). It is not affine; its derivative is −U_{(1+ka)⁻¹}, a
structure map, so it keeps the wall's shape (G2). Conjugating a translation by the undo gives a quadratic vector field,
and translations, the operation's multiplications and these quadratic fields close into a Lie algebra of dimension 21, 35, 66,
133 for R, C, H, O (G3): sp6(R), su(3,3), so*(12) and **E7**. The bracket closes to rounding error on every kind of pair.

![fig5](figures/5-what-e7-adds.png)

On the line this is old: shifts, scalings and x ↦ −1/x make sl2, the Möbius maps. On 2 × 2 values (the levels page's
spacetimes) the same check gives 10, 15, 28, 66 (G4): so(3,2), **so(4,2) = su(2,2), the conformal group of our own 4-dimensional
spacetime**, so(6,2) and so(10,2). On the way it rebuilds the Lorentz algebras 3, 6, 15, 45 as the 2 × 2 wall keepers,
octonion case included, which 0.4.4 had only from the determinant formula. On the Albert algebra it gives E7(−25).

### 6. E8: no foothold (round 1), then stacking the operation twice (round 2)

Round 1 ended here. The fourth row (F4, E6, E7, E8 again) was reached only by Tits' formula der(A) + A₀ ⊗ J₀ + der(J),
which reproduces all sixteen dimensions up to E8 = 248 once der(J) is taken from D2 (F1). That is a count, not the operation,
and this page said "E8 has no foothold".

Brennan didn't accept that ("I still don't understand why we can't use the law there. I don't think that's correct"),
and he was right. Round 2 ([`checks_e8.py`](checks_e8.py)) stacks the operation twice:

1. **Level one, the operation on J.** Round 1's E7 (the operation's shift, multiply and undo on the Albert algebra) moves points, so it
   also moves functions of points. Take the functions the wall is made of: the constant 1, the linear functions ⟨a, x⟩,
   the quadratic ⟨b, x#⟩ (x# is the adjoint, with x·x# = N(x)·1) and the norm N(x) itself, whose zero set N(1 + kx) = 0
   is the wall. That is 1 + 27 + 27 + 1 = 56 functions. The operation's moves keep that span once each function is weighted
   by one fitted power of the move's volume change (H1, one weight per number system), and they act faithfully: 133
   independent matrices on 56 functions (H2, H3). Exactly one bilinear form is kept by every move, and it is
   antisymmetric, a symplectic form (H4).
2. **Level two, the operation on a line.** On a single number the operation's shift, multiply and undo are sl2, the Möbius maps
   (section 5). Let it act on a 2-dimensional space with its own symplectic form.
3. **The join.** Put E7 + sl2 + (56 × 2) side by side, 133 + 3 + 112 = 248 dimensions. The bracket of two elements of
   56 × 2 must land back in E7 + sl2, and the only maps available are the two invariant pairings (the moment maps of the
   two symplectic forms). That leaves one free ratio between them. Jacobi on three elements of 56 × 2 is linear in that
   ratio, so it either has a solution or it doesn't.

It does. For every row the ratio exists (H5), the full Jacobi identity holds on random triples of the whole 248-dimensional
algebra to 10⁻¹⁴ (H6), and the invariant form is nondegenerate with 112 noncompact and 136 compact directions, the real
form **E8(−24)** (H7). The compact part, 136 = 133 + 3, is E7 plus su(2): the operation's two levels.

![fig6](figures/6-e8-by-stacking.png)

The same stack runs down the whole column. With J = h3(R), h3(C), h3(H) the wall's polynomials are 14, 20, 32 functions and
the stack gives F4, E6, E7 (52, 78, 133), the fourth row of the magic square from the bottom up. With J the real line and
N(x) = x³ (the operation's wall on one number, counted three times) the polynomials are the 4 binary cubics and the stack gives
G2 (14). The real forms come out as G2(2), F4(4), E6(2), E7(−5), E8(−24), all the "quaternionic" ones (H7).

**It is not automatic.** The control (H8) does the same stack with the operation on a line acting on binary quintics, 6
functions instead of 4: no ratio satisfies Jacobi (best miss 0.14, against 10⁻¹⁶ for the cubics). What closes is
specifically the wall's cubic, the degree-3 norm whose zero set is the operation's wall.

**What the operation does not do here.** The two levels are the operation; the join between them is not. Its bracket is the standard
moment-map pairing, and Jacobi picks the ratio. So the honest statement is: the operation's moves, used twice, supply every
piece of E8, and Jacobi glues them in exactly one way.

## Is anything here a lead?

- **Yes, a small one: the operation's undo generates E7.** It is worth following because it says the operation's own three moves
  (shift, multiply, undo) reach E7, and because the 2 × 2 version is the conformal
  group of the 10-dimensional spacetime the levels page found. It also ties the conformal group so(4,2) of our own spacetime, a hole on the [Lie map](../0_4_6__lie-map/README.md). Testable next: does the dial k mean anything there (moving
  the pole of the undo is a translation, so on its own probably not), and does the quasi-conformal step to E8 have a
  law-shaped generator. The structure itself is Koecher's; only the reading "the inversion is the operation's undo" is ours.
- **Yes, the follow-up landed: the operation stacked twice reaches E8(−24)** (round 2). Open next: whether the dial k can
  vary between the two levels (two dials, one per level) and still close, and whether the join's one ratio has a
  meaning in the operation's letters. The construction is Freudenthal's; the reading "both levels are the operation's moves, the
  56 are the polynomials of the operation's wall" is ours.
- **A clean bound: the operation stops grouping at the 3 × 3 level for every number system,** and its miss is an F4 (on O)
  derivation. Kept because it says exactly where the operation ends.
- **Not a lead: the Cayley route to the exceptionals** stays closed (0.4.5); this page goes round it, not through it.

## Assumptions

- Every check is numeric on random examples (seed 46, k = 0.7), not a proof. Dimensions (D1, D2, G3) are ranks of
  numeric matrices with a relative tolerance of 10⁻⁸; closure (G3) is tested on one pair of each kind of field.
- D1 solves "N(x + εTx) = N(x) + o(ε)" (keeps the norm, not the norm up to scale); scale is added by hand in G3 and D8.
- Real-form names (E6(−26), su*(6)) come from the compact/noncompact count in D4 matched to the standard tables; names
  in rows 3 and 4 of figure 1 are complex types only.
- The Albert algebra is built with Jordan's product on octonion matrices; that this is the exceptional Jordan algebra,
  and that F4 = Aut, E6 = norm-keeping maps, E7 = conformal algebra, are the cited theorems, which the checks agree with.
- Round 1: E8 and the fourth row are a count (F1), not a construction. Round 2 constructs them (checks_e8.py, seed 47):
  the representation is fitted on random points with one weight λ per number system; the invariant symplectic form is
  solved from three random elements of the algebra and then checked against every generator (H4); the join's ratio is
  fitted from four random triples and Jacobi is then checked on fresh random triples of the whole algebra (H6), not
  proved. Dimensions of the stacked algebras are counted by construction (133 + 3 + 112); that it is simple, and so E8,
  rests on the invariant form being nondegenerate (H7) and on the cited classification of real forms by their signature.
- The join's bracket is the moment-map pairing chosen by hand (the only invariant maps available); the operation does not
  supply it. The control H8 shows the choice does not force closure.

## Known vs new

| Claim | Status |
|---|---|
| Magic square, its dimensions, Tits' formula | Known: Freudenthal 1964, Tits 1966; Barton and Sudbery 2003; Baez, "The octonions", Bull. AMS 2002 |
| F4 = automorphisms and E6 = norm-keeping maps of the Albert algebra; three real eigenvalues | Known: Chevalley and Schafer 1950; Freudenthal 1951; Jacobson, *Structure and representations of Jordan algebras* 1968 |
| N(U_x y) = N(x)² N(y); structure group = F4 plus L_a | Known: Jacobson 1968; McCrimmon, *A taste of Jordan algebras* 2004 |
| Conformal algebra = translations + structure + inversions; E7(−25) on the Albert algebra, so(n,2) on 2 × 2 values (so(4,2) for 2 × 2 complex = Minkowski space) | Known: Kantor 1964, Koecher 1967, Tits 1962; Faraut and Korányi 1994; Günaydin, Koepsell and Nicolai 2001 (also E8 quasi-conformal) |
| Law's inverse = quasi-inverse | Known: Jacobson 1945 (circle operation), McCrimmon (Jordan quasi-inverse) |
| The operation's associativity miss is k² × an inner derivation (F4 on O); on O it is k² × the associator | Identity known (trivial); reading as the operation's bound new framing |
| The operation's undo is the inversion that, with shift and multiply, generates E7 | New framing of Koecher's construction; not found stated this way |
| E8 = e7 + sl2 + 56 ⊗ 2, and the series G2, F4, E6, E7, E8 from a symplectic 4, 14, 20, 32, 56 through Freudenthal triple systems; the 56 as cubic polynomials 1, ⟨a,x⟩, ⟨b,x#⟩, N(x) | Known: Freudenthal 1954 (*Beziehungen der E7 und E8 zur Oktavenebene*); Faulkner 1971 (Lie algebras from ternary algebras); Landsberg and Manivel 2001 and 2006 (sub-exceptional series); Günaydin, Koepsell and Nicolai 2001 (E8(−24) quasi-conformal) |
| Binary cubics close (G2), binary quintics don't | Expected from the theory of symplectic triple systems (Faulkner 1971; Yamaguti and Asano 1975); here only a numeric control, not checked against a stated theorem |
| Both levels of the E8 stack are the operation's own moves (law on J, law on a line), and the 56 is the space of the operation's wall polynomials | New framing; not found stated this way |

## Name clashes

- **Frame** here is a Jordan frame (three orthogonal idempotents, the diagonal), not a reference frame in physics.
- **U_x** is Jordan's quadratic map (called P(a) on 0.4.4), not a unitary.
- **Conformal** means the Kantor–Koecher–Tits conformal algebra of the Jordan algebra, which for 2 × 2 Hermitian values
  is the usual conformal group of spacetime.
