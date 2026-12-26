# Linear algebra from the circle operation (Nov 25, 2026)
Page: [index.html](index.html) (slug 2b63cb86-ecf4-43fb-bbfe-a127715d93e0, version 1795589645-7228)
- checks.py: 37/37 pass (checks_output.txt)
- Lean, in the library: [Lean_7_1_2__LinearAlgebra.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_1_2__LinearAlgebra.lean) and, for the 2×2 matrix itself, [Lean_7_1_2__TwoByTwoMatrix.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_7_1_2__TwoByTwoMatrix.lean).
  Heaviest proof: M3.det_mul.
- Left out of Lean: n×n; non-triangular eigenvalues; exterior/symmetric powers and alpha-permanent dial;
  3x3 Cauchy factoring; log/exp. 3x3 dial homomorphism proved over fields only (rings: sympy).
Findings: see page ledger. Lead: KdV Hirota cube = det(I+M), M Cauchy-type (Sato; Poppe 1984).

## Dial sweep (Nov 25, 2026) — page version 1795590492-ba79
- checks_dial.py: 31/31 pass (checks_dial_output.txt)
- lean/Lean_7_1_2__DialSweep.lean: 28 theorems, imports Topics.Lean_7_1_2__LinearAlgebra, written before a Lean toolchain was at hand; the library has its own compiled copy, Lean_7_1_2__DialSweep.lean.
- Finding: every nonzero real k is one law (units); only k=0 (trace) and k→∞ (det) differ. Walls = eigenvalues
  (det(I+kA) = reversed char poly; Fredholm λ = −k). k=i: Hermitian→unitary Cayley.
- Biggest: dial matrix U=[[0,−d],[1,k]] gives landscape lens law; det(I+aU)=1+ka+da²; walls −1/eig;
  countries = discriminant; or line = eigenvalue −1; κ units = elliptic/parabolic/hyperbolic turn (rotation/shear/boost; light cone = wall). Known math
  (Möbius, Cayley–Klein/Yaglom), reframing.
- Left out of Lean: limits k→0, k→∞; complex k (no ℂ in core; units as real 2×2); n×n Sylvester.
