# Linear algebra

**Tree [7.1.2-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.1 Algebra

**In the core library (Dec 22, 2026).** [Lean_7_1_2__SquareTables.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_1_2__SquareTables.lean) proves det(A·B) = det A · det B for square tables of every size over any
commutative ring, and with it det(1 + (A ∘ B)) = det(1 + A)·det(1 + B) for the operation on tables. The picture: stand at the
empty corner of the n-cube and walk one step for each row, a mix of the axes. A walk that uses an axis twice covers no volume,
and swapping two steps flips the sign, so the walk ends at the far corner with weight det A. No permutations are listed.

**The library's one 2×2 matrix.** [Lean_7_1_2__TwoByTwoMatrix.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_7_1_2__TwoByTwoMatrix.lean)
is one two-by-two matrix for every page that needs one: its four entries, the usual operations, the determinant, and the operation on
matrices, A ∘ₖ B = A + B + k·(A·B). What is proved about it is in
[Lean_7_1_2__LinearAlgebra.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_1_2__LinearAlgebra.lean). A page that needs a 2×2 matrix uses this one instead of
writing its own.

Page: [index.html](index.html), a copy you can open in a browser.

Start with [index.html](index.html), [NOTES.md](NOTES.md) in this folder.

Listed in [INDEX.md](../../../INDEX.md) under Other branches and fields.
