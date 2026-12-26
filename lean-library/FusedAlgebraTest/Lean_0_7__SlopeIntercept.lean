/-
  Tests of Lean_0_7__SlopeIntercept: a number on a dial read as the line y = m·x + b. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept

open SlopeIntercept

/-- A line as the pair (slope, intercept), so that two can be compared. -/
private def parts (f : Aff Int) : Int × Int := (f.slope, f.b)

-- The line y = 2x + 3 at 5 is 13.
#guard Aff.apply (⟨2, 3⟩ : Aff Int) 5 = 13

-- 3 on dial 2 is the line with slope 1 + 2·3 = 7 and intercept 3. On dial 0 the slope is 1. On dial −1 it is
-- 1 − 3 = −2, so the line falls. At the wall it is 0: a flat line.
#guard parts (lawMap 2 3) = (7, 3)
#guard parts (lawMap 0 3) = (1, 3)
#guard parts (lawMap (-1) 3) = (-2, 3)
#guard parts (lawMap 1 (-1)) = (0, -1)

-- `comp f g` does g first. Take f: y = 2x + 3 and g: y = 5x + 7. Doing g first gives 10x + 17, doing f first gives 10x + 22.
#guard parts (Aff.comp ⟨2, 3⟩ ⟨5, 7⟩) = (10, 17)
#guard parts (Aff.comp ⟨5, 7⟩ ⟨2, 3⟩) = (10, 22)

-- What `lawMap` is for: composing the lines of 3 and 4 on dial 2 gives the line of 3 ∘ 4 = 31, with slope 7·9 = 63.
#guard parts (Aff.comp (lawMap 2 3) (lawMap 2 4)) = (63, 31)

-- The line that changes nothing is y = 1x + 0.
#guard parts Aff.id = (1, 0)

-- (1 + 2ε)(3 + 4ε) = 3 + 10ε + 8ε², so the answer turns on what ε² is: −1, 0 or 1.
#guard mulS (-1 : Int) (1, 2) (3, 4) = (-5, 10)
#guard mulS (0 : Int) (1, 2) (3, 4) = (3, 10)
#guard mulS (1 : Int) (1, 2) (3, 4) = (11, 10)
