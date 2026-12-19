# The operation on SU(5) and up: the miss is the odd Casimirs (Nov 30, 2026)

**Tree [0.4.5.3-O](../../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.5 The operation across the Lie families · follows [0.4.5.1](../0_4_5_1__su3/README.md) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

This page takes the first of the other gaps on the Lie map ([0.4.6](../../0_4_6__lie-map/README.md)): the unitary
family from SU(5) up had never been run, only cited as failing. SU(5) is the
classic grand-unification group, so it is the natural first box. The question was whether the operation's miss there has a
shape, as SU(3)'s does ([0.4.5.1](../0_4_5_1__su3/README.md): the miss is exactly the cubic Casimir).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **11 of 11 pass** (numpy, seed 453,
k = 0.7, under 0.2 s). Pictures: [`figures.py`](figures.py).

## The result first

**On every SU(n) the operation misses by one phase, and that phase is a fixed function of the odd Casimirs.** The operation's lift
of a direction A = iH (the slope of A ∘ₖ undo(−A), the Cayley map (I + kA)(I − kA)⁻¹) always lands in U(n). Its
determinant is

  det = Q / Q̄, with Q = det(I + ikH) = 1 − k²e₂ + k⁴e₄ − … + i(−k³e₃ + k⁵e₅ − …),

where e₂, e₃, … are H's characteristic coefficients, which are the Casimirs tr Hᵐ written another way (Newton's
identities). So the miss is the angle 2·atan2(−k³e₃ + k⁵e₅ − …, 1 − k²e₂ + k⁴e₄ − …). The even Casimirs only rescale it;
the odd ones are what push the lift off SU(n). This is checked for n = 2 to 9 (worst error 3·10⁻¹⁴), and for SU(3) it
is exactly 0.4.5.1's formula.

**Geometrically, each weight turns by the operation's own angle, and the turns don't cancel.** In H's eigenbasis the lift
turns the j-th weight direction by 2·atan(k·hⱼ), the operation's turn on a line (check 10). The weights hⱼ add to 0, but their
arctangents don't, because the operation's turn bends. The miss is that leftover total turn. In SU(2) the weights are ±h and
the turns cancel exactly, which is why the operation lands in SU(2) and nowhere higher.

**The operation lands in SU(n) exactly on the rotation directions in disguise.** The lift stays in SU(n) for every k exactly
when H's eigenvalues come in ± pairs (all odd e_m are 0). Every such H is turned by a change of basis into a direction of
so(n), the rotation family round 36 already tied (check 11), and the so(n) and sp(n/2) directions inside su(n) all
qualify (check 6). So inside SU(n) the operation works where it is secretly the rotation law, and nowhere else.

**How fast it misses depends on which odd Casimir is first.** Generically the miss starts like k³. On SU(5) with the
cubic Casimir set to 0 it starts like k⁵; on SU(7) with cubic and quintic both 0, like k⁷ (check 8, slopes 2.97, 5.00,
7.02).

![The miss off SU(n) against the dial: slope 3 generically, 5 and 7 when the lower odd Casimirs vanish](figures/1-onset.png)

![The miss is zero exactly on ± spectra and grows as the spectrum is pushed off them](figures/2-symmetric-spectrum.png)

On the Lie map this turns su(5) from brushed, and su(6) to su(9) from "fails by the cited theorem", into measured
bounds: the same orange as su(3), each with its miss known exactly.

## The journey

1. **What we had.** 0.4.5 cited the theorem that the Cayley map fails for SU(n), n ≥ 3 (Lemire–Popov–Reichstein 2006),
   and checked it for SU(3). 0.4.5.1 found SU(3)'s miss is −2·atan(k³ det H / (1 + k² tr H²/2)) and noted, as a side
   remark, that the classical Cayley map lands in SU(n) exactly when the odd parts of Π(1 + ikθ) cancel. Nothing past
   SU(4) had been run.
2. **The guess.** If SU(3)'s miss is its cubic Casimir, SU(5)'s should involve its cubic and quintic Casimirs, and the
   pattern should be one formula for every n. The determinant of the lift is a ratio of two characteristic polynomials,
   and characteristic polynomials are made of Casimirs, so the guess was cheap to test.
3. **It held, for every n tried.** The phase computed from tr H, tr H², …, tr Hⁿ alone matches the lift's determinant
   for n = 2 to 9 (check 1), and it is the same on a whole conjugacy class (check 2), as a Casimir function must be.
4. **Two misses in the first run, both in the checks, not the operation.** The sp(n/2) projection had a sign wrong (it built
   the wrong half of a Hermitian matrix), and the test matrices meant to have cubic Casimir 0 were built by taking the
   real part of complex roots, which broke the condition and gave slope 3 instead of 5. Both fixed; the second now
   builds the spectrum from an odd polynomial with real roots, shifted by a constant.
5. **What turned up that wasn't asked.** The zero-miss set is not just "e₃ = 0" but "every odd Casimir 0", which is the
   ± spectra, which are the so(n) directions up to a change of basis. That ties the unitary family's border to the
   rotation family's success.

## What this does not settle

- Whether some other law-built map lands in SU(5) for all k. The theorem says no rational map like Cayley's can for
  n ≥ 3, so a fix would have to leave the Cayley form (0.4.5.1 asks the same for SL₃).
- Whether the miss means anything physical for the SU(5) grand unified model. It is a number on each direction; no link
  to couplings or proton decay is claimed.

## Assumptions

- H Hermitian and traceless (a direction of su(n)); the lift is the classical Cayley map with dial k, which is the slope
  of A ∘ₖ undo(−A) as 0.4.5 sets it up.
- The Casimirs are taken in the defining n-dimensional representation, as the power sums tr Hᵐ; other bases of the
  Casimir ring give the same statement.
- The formula det = Q/Q̄ is an exact identity (eigenvalues of the Cayley map are (1 + ikhⱼ)/(1 − ikhⱼ)); the checks
  confirm it numerically, with random matrices, for n = 2 to 9 only. Onset slopes are fitted at k = 0.01 and 0.02.

## Known vs new

- **Known:** the Cayley transform maps skew-Hermitian matrices to unitary ones (Cayley 1846); its failure to give a
  birational map onto SU(n), n ≥ 3 (Lemire–Popov–Reichstein 2006); Newton's identities; Casimirs of su(n) generated by
  tr Hᵐ, m = 2..n.
- **Elementary, probably known, not found stated:** det of the Cayley map as Q/Q̄ with Q made of the Casimirs, so the
  miss is a function of the odd Casimirs; zero miss for all k exactly on ± spectra; onset k³, k⁵, k⁷ by the first
  nonzero odd Casimir. (Consistent with 0.4.5.1's label for its SU(3) case.)
- **New framing:** reading this as the operation's bound on the whole unitary family; the miss as the leftover total turn of
  the weights under the operation's own line turn 2·atan(k·hⱼ); the operation's SU(n) success set being exactly the conjugates of
  the rotation family it already ties.
