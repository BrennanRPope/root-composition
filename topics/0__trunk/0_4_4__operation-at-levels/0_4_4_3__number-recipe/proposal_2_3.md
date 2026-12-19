# Proposal: AXIOMS.md section 2.3 over fractions (adopted Dec 13, 2026)

Status: adopted Dec 13, 2026; AXIOMS.md 2.3 now carries this wording (see
[AXIOM-CHANGELOG.md](../../../../docs/AXIOM-CHANGELOG.md), Dec 13). The text below is the proposal as written on Dec 8. The octonion work owns edits to section 2.3; this note is for the
maintainer.

**What 2.3 says now (C115):** a move u with u² = p·u + q puts the operation in the complex plane if Δ = p² + 4q is
negative, the dual plane if it is zero, and "the split plane if it is positive".

**Why it needs a word changed:** since Dec 8 (C123) axioms 6 and 7 read over fractions. Over fractions, "Δ positive"
does not give the split plane. Two nonzero values multiply to zero exactly when Δ is the square of a fraction
(`NumberRecipe.wall_iff`, Lean). For u² = 2, Δ = 8 is positive but not a square, so there are no zero divisors
(`NumberRecipe.root2_no_wall`): it is a field, ℚ(√2), and its light cone is reached only as a limit
(`pell_gap`: Pell values miss the cone by exactly 1/y²).

**Proposed wording:** "… the dual plane if it is zero, the split plane if it is the square of a nonzero fraction, and
a field with no wall (ℚ(√Δ)) if it is positive but not a square; over the reals the last two merge into the split
plane, reached as a limit."

**What it fixes:** the statement becomes exact on fractions, matching C123.
**What it puts at risk:** nothing proved; pages that say "positive Δ means a light wall" would need "a square Δ".
A version change is the maintainer's decision (at the time, axiom and core-result changes raised the minor version; that
rule was replaced on Dec 15, 2026).
