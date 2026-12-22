# Tesseract coordinates

**Tree [2.1.1-S](../../../docs/TREE.md)** · solid · 2 Shapes › 2.1 The cube and other solids

Page: [page.html](page.html), a copy you can open in a browser.

Start with [page.html](page.html) in this folder.

**Lean.** [Lean_2_1_1__CubeCorners.lean](../../../lean-library/FusedAlgebra/Topics/Lean_2_1_1__CubeCorners.lean) (Dec 22,
2026) counts and weighs the corners in the core library, with no Mathlib and no choice, for a cube of any dimension: there
are "n choose k" corners of grade k (`countP_corners_of_grade`), a point's corner weights inside a face add up to that
face's box (`zeta_ofPoint`), and in box coordinates the operation is plain multiplication (`zeta_ofPoint_circ`). A corner
is the list of axes that are switched on. [TesseractCoords.lean](TesseractCoords.lean) is the first version, with Mathlib.
All of it is known mathematics; the reading through the operation is the project's.

Listed in [INDEX.md](../../../INDEX.md) under Shapes.
