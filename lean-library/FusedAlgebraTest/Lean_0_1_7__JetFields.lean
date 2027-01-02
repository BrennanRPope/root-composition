/-
  Tests of Lean_0_1_7__JetFields: the operation on second-order jets, which are polynomials in ε cut off after ε².
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_1_7__JetFields

open CircleOp.JetFields

-- (1 + 2ε + 3ε²)(4 + 5ε + 6ε²) = 4 + 13ε + 28ε², and the two side by side make 5 + 7ε + 9ε².
#guard (let composed := jma (⟨1, 2, 3⟩ : Jet2 Int) ⟨4, 5, 6⟩; [composed.c0, composed.c1, composed.c2]) = [9, 20, 37]

-- Weighted dual numbers, ε·ε = k·ε: (3 + 2ε)(4 + 5ε) = 12 + 23ε + 10ε², so 33 or 23 in front of ε on k = 1 and 0.
#guard (let product := wmul (1 : Int) ⟨3, 2⟩ ⟨4, 5⟩; (product.re, product.du)) = (12, 33)
#guard (let product := wmul (0 : Int) ⟨3, 2⟩ ⟨4, 5⟩; (product.re, product.du)) = (12, 23)
