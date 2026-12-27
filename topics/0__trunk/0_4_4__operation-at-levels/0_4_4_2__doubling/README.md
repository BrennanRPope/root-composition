# Doubling: the octonions and sedenions from the operation (Dec 8, 2026)

**Tree [0.4.4.2-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 2 of [0.4.4](../README.md) · bound (C124) · also at [7.1.4](../../../7__pure-math/7_1_4__clifford/README.md) (Clifford) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Questions (Dec 8, 2026): the octonions should fit, so does the doubling construction bring them in? What about
biquaternions and vectors (both added)? This round also adds the Jordan test, and asks how the sedenions might help
the theory.

Lean: [`Lean_0_4_4_2__Doubling.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_2__Doubling.lean)
(43 theorems, no `sorry`, over any commutative ring, so over fractions). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **33 of 33 pass** (exact fractions). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/).

## The result first

**The octonions do fit: the operation runs on them, its lift holds, and it groups two at a time. What they give up is
full grouping, and the doubling step shows exactly why: the quaternions underneath don't commute.**

Doubling makes pairs (a, b) of the level below, with (a, b)(c, d) = (ac − d̄b, da + bc̄). The new unit ℓ = (0, 1) does two
things at every level (Lean, `swap_gap`, `group_gap`):

- ℓ on one side keeps a value, on the other side it conjugates it: (a, 0)ℓ = (0, a) but ℓ(a, 0) = (0, ā).
- Grouping two values with ℓ gives ab one way and ba the other: ((a, 0)(b, 0))ℓ = (0, ab), (a, 0)((b, 0)ℓ) = (0, ba).

So a doubled level commutes only if the conjugate below is plain (`commute_needs_plain_conjugate`), and it groups
only if the level below commutes (`group_needs_commuting`). Each step pays for what the level below lacked:

![The ladder](figures/ladder.png)

| level | parts | commute | group | two at a time | sizes multiply | Lean |
|---|---|---|---|---|---|---|
| complex | 2 | yes | yes | yes | yes | `cx_comm`, `cx_assoc` |
| quaternions | 4 | no | yes | yes | yes | `qt_assoc`, `qt_not_comm`, `qt_not_comm'` |
| octonions | 8 | no | **no** | yes | yes | `oc_alt_left`, `oc_alt_right`, `oc_sizes_multiply`, `oc_not_assoc'` |
| sedenions | 16 | no | no | **no** | no | `se_not_alt`, `se_zero_divisor`, `se_flexible` |

**The operation on octonions.** The lift 1 + k(x ∘ y) = (1 + kx)(1 + ky) holds (`oc_lift`); it never needed grouping.
The operation's grouping gap is k² times the product's (`oc_circ_gap`), so the operation groups two at a time
(`oc_circ_alt_left`, `oc_circ_alt_right`) and not in general (`oc_circ_not_grouped`: (e1 ∘ e2) ∘ e4 ≠ e1 ∘ (e2 ∘ e4)).
By Artin's theorem (any two octonions generate a grouped piece) every calculation that uses only two values at a time
is safe.

**What octonions need beyond the axioms.** Axiom 7 asks that meetings group. Octonions meet that only two at a
time. To count them as cell values, axiom 7 would read "meetings of two values group". That is an axiom change, so it
is pending review by the maintainer. Until then they stay where C116 put them, now with the exact reason (C124).

## Biquaternions: the other way to double

Doubling can also add a unit I that commutes with everything and squares to −1: (a, b)(c, d) = (ac − bd, ad + bc).
On the quaternions this gives the biquaternions (Hamilton). They keep grouping (`bq_groups`, `bq_circ_groups`), I is
central (`bq_unit`), and they gain zero divisors: (1 + I·i)(1 − I·i) = 0 (`bq_zero_divisor`). So the two doublings
trade: Cayley–Dickson keeps sizes multiplying and loses grouping; the central unit keeps grouping and loses sizes.

The biquaternions already sit in the join: the quarter turn of space commutes with the quaternion units and squares
to −1 (`biquaternions_in_join`), so the quaternions and it make the biquaternions (Cl(3,0) ≅ M₂(ℂ) inside the join).
Added to the number-systems core result C115.

## Vectors: dot plus wedge

In the join a vector is a = a₁s₁ + a₂s₂ + a₃s₃ (the space flips). Two vectors multiply to a number plus a plane of
turning (`vector_product`): ab = (a·b) − (a × b)·(i, j, k). The symmetric part is twice the dot product (`dot_part`),
swapping the order flips the wedge (`wedge_part`), and the operation on two vectors is
a ∘ₖ b = a + b + k(a·b) − k(a ∧ b) (`vector_circ`). This is Clifford's product, now proved from the operation.

## Jordan: where grouping matters in quantum

Make the operation symmetric, x ⋆ y = (x ∘ y + y ∘ x)/2 = x + y + k(xy + yx)/2. Through the lift it is exactly the
Jordan product: 1 + k(x ⋆ y) = (1 + kx)•(1 + ky) with X•Y = (XY + YX)/2 (`oc_jordan_lift`; checked at every level).
The Jordan identity (X•Y)•(X•X) = X•(Y•(X•X)) holds on octonions (`oc_jordan`) and, checked, even on sedenions. A Jordan
product does not group, even for quaternions: (i•i)•j = −j but i•(i•j) = 0 (`qt_jordan_not_grouped`). That is the
quantum form where grouping can matter.

This picks up [0.4.7](../../0_4_7__operation-on-exceptionals/README.md) (Nov 30), which put the operation on the 3×3
Hermitian matrices with Jordan's product, found it fails to group already for real ones (by k² times a turn of F4),
and found its wall is Freudenthal's cubic norm. What is new here: the symmetric operation *is* the Jordan product through
the lift, proved in Lean for octonions, and the edge of the table below.

The Jordan–von Neumann–Wigner classification says the only "exceptional" quantum algebra is the 3×3 Hermitian
octonion matrices (the Albert algebra). Checked exactly:

![Jordan](figures/jordan.png)

The edge sits exactly at the octonions: 3×3 works for octonions and fails for sedenions; 4×4 fails for octonions. So
the octonion case does come with the operation's Jordan form, and it is the last one (checked, not in Lean: the
identity on 27 parts is past what the ring solver handles here).

## Sedenions and the wall

Sedenions lose two-at-a-time grouping and gain zero divisors: (e1 + e10)(e4 − e15) = 0 (`se_zero_divisor`). They still
group a value with itself (`se_flexible`), so powers are well defined.

**Their zero divisors line up with the operation's wall in one exact way.** For any sedenions,
⟨v, Xv⟩ = (real part of X)·|v|² (`se_dot_real`), so if X kills a nonzero v, the real part of X is zero
(`se_zero_divisor_imaginary`). Through the lift X = 1 + kx, that means: **two values off the wall whose operation lands
on the wall both sit at the wall's own real level, −1/k** (`se_circ_hits_wall`, k = 1:
(−1 + e1 + e10) ∘ (−1 + e4 − e15) = −1).

![Wall level](figures/wall_level.png)

How this differs from the split numbers' light cone: there, the zero divisors are the null directions of a size that
can be negative. Sedenion sizes are never negative, and the zero divisors aren't null (|e1 + e10|² = 2); they are cut
out by the real level instead. So sedenions give the operation a second way for values to compose onto the wall,
without a light cone. Whether that has a physical reading is open; nothing here claims one.

## How we got here (misses kept)

- Started from C116 (no grouped home holds the octonions). The question was which doubling step drops grouping.
- Checked the whole ladder in Python first with exact fractions, then proved the generic step identities by hand
  before writing Lean. The first guess, that grouping fails at the octonion step "because of the sign flip", was too
  vague; the step identity pinned it to ab versus ba.
- The third loss (two at a time) comes from the same pattern one level up: with x = (a, 0), y = (0, b), z = (c, 0),
  the two-at-a-time gaps add to (0, the level's grouping gap). Checked, not in Lean.
- 0.4.7 had already built the octonions by doubling (numerically) and found the operation's gap on them is k² times
  the associator; this page proves that in Lean and adds the reason at each step.
- The Jordan test: the symmetric operation turned out to equal the Jordan product through the lift at every level,
  sedenions included, so Jordan alone doesn't see the sedenion loss. The 3×3 matrices do.
- The sedenion wall test: the first hope was that their zero divisors are the split light cone again. They aren't (sizes
  stay positive); what lines up is the real level. Kept as a bound.

## Open

- Axiom 7 loosened to "meetings of two group" would let octonions in as cell values. Pending review by the maintainer (an axiom change).
- The Albert algebra identity in Lean (27 parts; needs a better normal form than the ring solver's).
- A physical reading of the sedenion wall level, if any.

## Assumptions

- The Lean theorems hold over any commutative ring R (fractions included); the witnesses use whole numbers.
- `se_zero_divisor_imaginary` concludes (real part)·|v|² = 0; over fractions |v|² is a sum of squares, zero only for
  v = 0. That last step is stated, not proved here (it is `OrderedFieldFacts.mul_self_nonneg` sixteen times).
- Checked only, not proved: the two-at-a-time loss identity, the Jordan identity on sedenions, the Hermitian 3×3 and
  4×4 tables, the least-stretch picture (floats, picture only).
- Artin's theorem is cited, not proved here.

## Known vs new

| claim | status |
|---|---|
| Doubling ladder and its losses | known: Graves (1843), Cayley (1845), Dickson (1919); Schafer (1966); Baez, "The Octonions" (2002) |
| Octonions alternative, sizes multiply | known: Artin; Hurwitz (1898); Degen's eight-square identity |
| Biquaternions, zero divisors | known: Hamilton (1853) |
| Vector product = dot + wedge | known: Clifford (1878) |
| Jordan algebras, Albert algebra edge | known: Jordan, von Neumann, Wigner (1934); Albert (1934) |
| Sedenion zero divisors pure imaginary | known: Moreno (1998) |
| The operation's gap is k² times the product's at every level; the symmetric operation is the Jordan product through the lift; sedenion zero divisors read as values composing onto the wall at its real level | reframing (ours) |

## Files

- `checks.py`, `checks_output.txt`: exact checks.
- `figures.py`, `figures/ladder.png`, `figures/jordan.png`, `figures/wall_level.png`: our own drawings.
