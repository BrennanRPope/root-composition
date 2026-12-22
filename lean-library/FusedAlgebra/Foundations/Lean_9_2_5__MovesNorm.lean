/-
  FusedAlgebra.Foundations.Lean_9_2_5__MovesNorm: the one written form of the expression language (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib).

  Brennan, Dec 9, 2026 (call), on the question of one written form for the moves: "Yes, 100%. I would love to
  have it have that worked out as part of our offering or product". The normal form is:

    elements   the operator `CircleOp.circK k a b`  (written a ◯[k] b)
    slopes     `1 + k * a`

  `moves_norm` is the simp set that brings a goal into that form: each file's local copy of the operation
  points at the core definition, the rung-one `circ` becomes `circK 1`, the turn becomes the operator, and a
  lifted line's slope and intercept become 1 + k·a and a. The attribute is declared here, alone, because Lean
  lets a simp attribute be used only in files after the one that declares it.
-/
import Lean

/-- Rewrites to the expression language's one written form (page 9.2.5). -/
register_simp_attr moves_norm
