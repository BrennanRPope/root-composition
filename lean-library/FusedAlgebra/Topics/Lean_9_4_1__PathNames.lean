/-
  Is the circle operation a "path" construction? (1.0 checklist, naming check)
  ===========================================================================

  Part of Fused Hyperoperation Algebra. Companion: topics/9__reviews/9_4_1__names-review/README.md and
  docs/NAMING-COLLISIONS.md ("path theory" section). Core Lean 4.37 only, no `sorry`.

  Over a NON-commutative ring (for example, the free algebra on the steps of a
  chain, or matrices), the circle operation keeps the order of a chain, and the
  composite of a chain is the sum of the products of all its ordered sub-chains:
      a ∘ b ∘ c ∘ d = Σ over nonempty ordered sub-chains S of the product of S.
  In the free (tensor) algebra this is the discrete, iterated-sums form of Chen's
  path signature, and the dial k weights a sub-chain of length m by k^(m−1),
  which is the graded dilation used in rough-path theory. Over a commutative ring
  (numbers) the order is forgotten, so the scalar composite is a lossy shadow of
  the free one.
-/
import FusedAlgebra.Topics.Lean_0_4_4__LawNonComm

namespace PathNames
open CircleOp.LawNonComm (circN circN_eq_add_add_mul)

section
variable {R : Type} [Lean.Grind.Ring R]

-- The operation here is page 0.4.4's `circN`, the dial written in front; at k = 1 that is the classical circle operation.

/-- k = 1: the circle operation is associative in any ring. -/
theorem circN_one_assoc (a b c : R) : circN 1 (circN 1 a b) c = circN 1 a (circN 1 b c) := by
  simp only [circN_eq_add_add_mul]; constructive_noncomm_ring

/-- **The whole landscape of a chain.** Four steps composed: every ordered
    sub-chain (15 of them) appears exactly once, in its original order. -/
theorem chain4_landscape (a b c d : R) :
    circN 1 (circN 1 (circN 1 a b) c) d =
      (a + b + c + d) + (a*b + a*c + a*d + b*c + b*d + c*d)
      + (a*b*c + a*b*d + a*c*d + b*c*d) + a*b*c*d := by
  simp only [circN_eq_add_add_mul]; constructive_noncomm_ring

/-- **The dial as dilation.** Three steps with dial k: a sub-chain of length m is
    weighted by k^(m−1). k = 0 keeps only the single steps (the plain sum). -/
theorem chain3_dial (k a b c : R) :
    circN k (circN k a b) c =
      (a + b + c) + k * (a*b + a*c + b*c) + k * k * (a*b*c) := by
  simp only [circN_eq_add_add_mul]; constructive_noncomm_ring

-- `circ_swap` (swapping two steps changes the composite by k times their commutator, so nothing about order is lost unless
-- k = 0 or the steps commute): same statement as `CircleOp.LawNonComm.order_gap`, kept there (one proof per fact).

end

/-- Over numbers the order is lost: different chains, same composite.
    (1 ∘ 2 = 5 = 2 ∘ 1, and the chains 1,2 and 5 alone also give 5.) -/
theorem scalar_shadow :
    circN (1 : Int) 1 2 = 5 ∧ circN (1 : Int) 2 1 = 5 := by decide

end PathNames
