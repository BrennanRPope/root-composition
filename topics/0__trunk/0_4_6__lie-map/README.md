# The Lie map: where the operation has gone, and where it hasn't (Nov 30, 2026)

**Tree [0.4.6-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · follows [0.4.5](../0_4_5__operation-across-lie-families/README.md) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Question (Nov 30, 2026): where is the operation missing, if we compare it with all of the known Lie algebras? The map
below is colour-coded by what has been looked at so far, so that areas the operation hasn't been tied to yet stand out.

Data: [`lie_map.tsv`](lie_map.tsv) (written by [`build_tsv.py`](build_tsv.py)), one row per Lie algebra with its status and
the exact line on the page, check output or Lean file that earns it. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **6 of 6 pass** (standard library, under a second): every cited line is really
there, and every "untouched" algebra really is absent from every other topic page. Pictures: [`figures.py`](figures.py).

## The result first

**The biggest holes are the non-compact forms sl(n, R) for n ≥ 4 and the larger su(p,q).** The unitary family from
SU(5) up was a hole too, until [0.4.5.3](../0_4_5__operation-across-lie-families/0_4_5_3__su-n/README.md) ran it: on every
SU(n) the operation misses by one phase set by the odd Casimirs, so the whole row is now a measured bound like SU(3). F4, E6, E7, E8 and the conformal so(2,4)
were holes when this map was first drawn; [0.4.7](../0_4_7__operation-on-exceptionals/README.md) has since tied them, E8 and G2
by stacking the operation twice (items 9 and 10). The rotation families B and D are the best-covered part of the map, the kinematical groups from de
Sitter down to Galilei are all in, and the symplectic family, tied only at its first two ranks when the map was made, is now run through rank 8 ([0.4.5.2](../0_4_5__operation-across-lie-families/0_4_5_2__symplectic/README.md)).

![The compact simple Lie algebras by family and rank, coloured by how far the operation has reached](figures/1-compact-families.png)

![Physics' real forms and the non-semisimple algebras, coloured the same way](figures/2-physics-forms.png)

Tally: T 41, N 6, Tp 11, Np 0, B 3, U 2

(T tied in, N bounded, Tp tied by pattern, Np bounded by pattern, B brushed, U untouched; 63 rows.)

## How the map was made (the journey)

1. **The guess going in.** On the call the first guess was: touched SU(2) and Lorentz, brushed G2, gaps at SU(3), the
   symplectic family, F4 and E6 to E8. Part of that held and part didn't.
2. **The search.** Every topic page, check output and Lean file was searched for each algebra by its names (su(3), SO(10),
   sp(4,R), G2, Heisenberg, Poincaré and so on), and each hit was read to see whether it shows a result or only names the
   group. Many raw hits were noise: "G2", "F4" and "E6" are also check labels on dozens of pages, and E₆ on the Fermat pages
   is an Eisenstein series. Only lines that show something were kept as evidence.
3. **The first surprise: the rotation families are already in.** Round 36 of forces-as-curvature
   ([4.2.5.32](../../4__gravity/4_2_5__forces-as-curvature/4_2_5_32__round36/README.md), check C2) found that the operation, read as a
   turn on a sphere, has exactly SO(n−1) as its symmetry on S^(n−1), checked on S² up to S¹⁰. So so(2), so(3), so(4),
   so(5), so(7) and so(10) are tied by a check, and every other so(n) by the same statement. The guess had missed this.
4. **The second: the symplectic family is less of a gap than guessed, but still thin.** 0.4.5 shows the operation's Cayley lands
   in Sp(4, R), and sp(2) is so(5). Past rank 2 nothing was run; the claim that it works rested on the cited theorem. (Later the same day, [0.4.5.2](../0_4_5__operation-across-lie-families/0_4_5_2__symplectic/README.md) ran it to rank 8.)
5. **The two measured failures.** SU(3) and G2 aren't untouched, they're bounded: 0.4.5 checks that the operation's construction
   leaves SU(3) (the determinant drifts off 1) and leaves G2 (the miss grows like k³), and round 36 checks that the operation on
   the octonions' 7-sphere sees SO(7), not G2. These stay on the map in orange, because a place the operation fails is part of
   its border.
6. **The kinematical side is fuller than expected.** The dial map ([3.1.4](../../3__quantum/3_1__why-i/3_1_4__dial-map/README.md),
   S1 to S3b) builds Galilei, Bargmann, Poincaré, de Sitter and anti-de Sitter as Cayley–Klein matrices and checks how each
   deforms; [3.1.1](../../3__quantum/3_1__why-i/3_1_1__cayley-klein/README.md) shows k is one Cayley–Klein label, and also that
   no single-number law can hold two of them (a negative result kept there).
7. **What's left is where nothing turned up.** F4, E6 and E7 appeared nowhere (until item 9). E8 was brushed (until item 10): its 240 roots are built in
   [2.1.6](../../2__shapes/2_1_6__exceptional-shapes/README.md) and split under SO(10) × SU(4) in
   [4.5.2](../../4__gravity/4_5_2__physics-bridges/README.md), but the operation never acts on e8 itself.
8. **The map moved while it was being drawn.** A parallel round on SU(3) landed on main mid-way
   ([0.4.5.1](../0_4_5__operation-across-lie-families/0_4_5_1__su3/README.md)): the operation's miss on SU(3) is exactly its cubic
   Casimir, and the operation's s dial runs su(3) to su(2,1) and sl(3, R), and su(4) to su(3,1). Four boxes changed colour (su(4),
   su(2,1), su(3,1), sl(3, R) went to tied). Redrawing also caught a miss in this page's own check: the absence search had
   skipped every page under 0.4.5, sub-pages included, so it couldn't see 0.4.5.1. It now skips only 0.4.5's literature page.
9. **And again: the exceptionals.** [0.4.7](../0_4_7__operation-on-exceptionals/README.md) put the operation on the Albert algebra: its
   wall's symmetries are E6(−26), those fixing the identity F4, and shift + multiply + the operation's undo generate E7; on 2 × 2
   values the same moves give the conformal algebras so(3,2), so(4,2) = su(2,2), so(6,2), so(10,2), and the wall keepers
   rebuild so(1,9) from octonion matrices. Five rows changed (F4, E6, E7, so(2,4) to tied; so(1,9) from brushed to tied).
   The data, tally and both figures are updated.
10. **And E8.** [0.4.7](../0_4_7__operation-on-exceptionals/README.md#6-e8-no-foothold-round-1-then-stacking-the-operation-twice-round-2)'s
   round 2 stacked the operation twice: E7 (the operation's moves on the Albert algebra) acting on the 56 cubic polynomials of the
   law's wall, next to the operation on a line, joined in the one way Jacobi allows. That closes at 248 dimensions, E8(−24), and
   the same stack gives G2, F4, E6, E7 down the column; binary quintics fail as a control. Two rows changed: E8 from
   brushed to tied, G2 from bounded to tied (its k³ bound on the octonions is kept in the note).
11. **And the unitary row.** [0.4.5.3](../0_4_5__operation-across-lie-families/0_4_5_3__su-n/README.md) ran SU(4) to SU(9):
   the operation's lift always lands in U(n), off SU(n) by one phase, 2·atan2(−k³e₃ + k⁵e₅ − …, 1 − k²e₂ + …), a function of
   the odd Casimirs; it lands in SU(n) only on ± spectra, which are the so(n) directions up to a change of basis. Five
   rows changed (su(5) from brushed, su(6) to su(9) from "bounded by the cited theorem", all to bounded with the miss
   measured).

## Where it reaches, by part of the map

- **Unitary A.** su(2) tied many ways (0.4.4's half turn, 0.4.5, round 36's S³, Lean `TwistedBoosts` and `EllipticS3`).
  su(3) bounded, with the miss's exact size (0.4.5, 0.4.5.1). su(4) = so(6) tied by 0.4.5.1's s dial; in its own 4-dim
  form the Cayley route still fails as for su(3). su(5) to su(9) bounded, each with its miss known exactly
  ([0.4.5.3](../0_4_5__operation-across-lie-families/0_4_5_3__su-n/README.md)): one phase, a function of the odd Casimirs, zero
  only on ± spectra (the so(n) directions up to a change of basis). su(5) was brushed before that, by a running-coupling
  number in [4.4.1.2](../../4__gravity/4_4__time-study/4_4_1__g-weakness/4_4_1_2__forces-meet/README.md).
- **Rotations B and D.** so(3), so(4), so(5), so(7), so(10) tied (round 36; so(10) also carries one Standard Model
  generation); the rest by the same statement. so(8)'s triality, the doorway to the octonions and the exceptionals, is
  never touched.
- **Symplectic C.** sp(1) and sp(2) tied (they are su(2) and so(5)); sp(4, R) checked; sp(3) to sp(8) and sp(2n, R) for n = 3 to 8 run
  in [0.4.5.2](../0_4_5__operation-across-lie-families/0_4_5_2__symplectic/README.md) (before that, only by the cited theorem).
- **Exceptional.** All five tied: F4, E6, E7 through the Albert algebra, G2 and E8 by stacking the operation twice (0.4.7), though the operation itself stops grouping there and misses G2 on the octonions at order k³.
- **Physics' real forms.** sl(2, R) = so(2,1) tied (Lean bracket and Killing form in 7.1.3, Cayley with boosts in 0.4.5);
  Lorentz so(1,3), so(2,2) and the other signatures tied in 0.4.4; so(1,5) = sl(2, H) tied by the quaternion signature
  count; so(1,9) = sl(2, O) tied as the wall keepers of 2 × 2 octonion values (0.4.7; the operation itself loses its grouping there). su(2,1), su(3,1) and
  sl(3, R) tied by 0.4.5.1's s dial. Conformal so(2,4) tied by the operation's undo (0.4.7); the larger su(p,q) and sl(n, R) for n ≥ 4 untouched. gl(n) is the matrix law itself (I + kA, wall det(I + kA) = 0); u(n) keeps Cayley.
- **Non-semisimple.** The ax+b group (the operation's own group, Lean 0.7 and 7.1.3), the Heisenberg group (Lean 3.4.2 and 3.1),
  Galilei, Bargmann, Poincaré, iso(2) and κ-Poincaré's an(3) are tied. iso(3) sits inside the 3+1 algebras without its own
  check. Newton–Hooke and Carroll are named, not checked. Kac–Moody and Virasoro are named on the string page only.

## The biggest untouched areas, and a first test for each

1. **F4, E6, E7 (and E8 itself).** (Since done for F4, E6, E7 and E8 in [0.4.7](../0_4_7__operation-on-exceptionals/README.md).) Why it matters: E6 is a classic unified-theory group, E8 × E8 is the heterotic string,
   and all four come from the octonions through the Freudenthal–Tits magic square. Cayley in the group is known to fail
   (0.4.5), so the honest first test is one level up: run the operation on 3 × 3 octonion Hermitian matrices (the Albert algebra,
   whose symmetry is F4) and measure how far the operation's lift strays from keeping its Jordan product, the same way 0.4.5
   measured G2's k³ miss.
2. **SU(5) and up (done in [0.4.5.3](../0_4_5__operation-across-lie-families/0_4_5_3__su-n/README.md): yes, one formula for the whole A row, the odd Casimirs set the miss).** Why: SU(5) is the first grand unified group, and the unitary family is where the operation's Cayley lift
   starts to fail. 0.4.5.1 found SU(3)'s miss is its cubic Casimir. First test: does the SU(4) and SU(5) miss stay a
   function of the Casimirs (C2, C3, C4, ...), so that the operation's border along the whole A family has one formula?
3. **Symplectic past rank 2 (done in [0.4.5.2](../0_4_5__operation-across-lie-families/0_4_5_2__symplectic/README.md): Cayley lands for n = 3 to 8 and keeps a 3-degree-of-freedom energy exactly).** Why: Hamiltonian mechanics with many degrees of freedom (the three-body pages need nine).
   First test: the Cayley transform is the implicit midpoint rule, a known symplectic integrator. Run the operation-built Cayley
   on a linear Hamiltonian with three or more degrees of freedom and check it keeps the symplectic form exactly.
4. **Conformal so(2,4) and the other non-compact forms.** (so(2,4) since tied in 0.4.7 as the operation's shift, multiply and undo on 2 × 2 complex values.) Why: conformal symmetry governs massless physics, twistors and
   the AdS/CFT correspondence. First test: repeat 0.4.4's signature check with a 6 × 6 dial of signature (2,4): are the
   changes of variable that keep the operation exactly SO(2,4), and where does the wall sit?
5. **so(8) triality.** Why: it is the bridge from the rotation families, where the operation is strongest, to the octonions and
   the exceptionals. First test: run round 36's sphere check on S⁸ and ask whether the operation's SO(8) sees triality or, like
   G2, misses it.

## Assumptions

- "Tied in" means a page on main shows a checked number, an exact computation or a Lean proof with the operation in it; reproductions
  of known math that the operation enters (as the Cayley–Klein label, or as the matrix law) count. Statuses are judgments made from
  reading each cited line; `checks.py` confirms the lines exist, not that the judgment is right.
- "By pattern" rows lean on a general statement checked at other sizes (round 36's sphere result) or on a cited theorem
  (Cayley for SO, U, Sp; failure for SU(n ≥ 3) and the exceptionals, from 0.4.5's literature, not re-proved here).
- "Untouched" means the search patterns in `lie_map.tsv` find nothing in any topic page outside this one and 0.4.5's
  literature table. A future page that reaches one of them will make check L4 fail, which is the signal to update the map.
- Ranks stop at 8 for the grid; nothing changes in the classical families past it.

## Known vs new

- Known: the classification itself (Killing, Cartan), every isomorphism used (so(3) = su(2), so(6) = su(4), so(1,3) =
  sl(2, C) and so on), and every cited result's own status on its page.
- New: only the map: which parts of the classification this repo's law has reached, with its evidence, as of Nov 30, 2026.
  Not a mathematical claim. For prior work on the operation across the families, see [0.4.5](../0_4_5__operation-across-lie-families/README.md).
