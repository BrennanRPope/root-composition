/-
  Tests of Lean_9_2_5_4_29__GammaTFormToInfinity: Γ's area in t, out to both ends. The second number given is one less than q. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity

open Moves Moves.Limits Moves.Limits.GammaTFormToInfinity

#guard [0, 1, 2].map (innerEnd (K := Fraction)) = [1, 1 / 2, 1 / 3]
-- 3 times 1 + 2·6, and 2 times 1 + 2·24.
#guard (tFormBound (K := Fraction) 1 2, tFormBound (K := Fraction) 2 1) = (39, 98)
-- Twice 39, and twice 98, over 1, 2 and 3.
#guard [0, 1, 2].map (tFormOutward (K := Fraction) 1 2).tail = [78, 39, 26]
#guard [0, 1, 2].map (tFormOutward (K := Fraction) 2 1).tail = [196, 98, 196 / 3]
-- From 1 to 1 there is no area yet. From 1/2² to 2² there is, and t·e^(−t) stays under 1 all the way, so it is less than 4.
#guard ((tOutArea (K := Fraction) 3 1 0).lo 0, (tOutArea (K := Fraction) 3 1 0).hi 0) = (0, 0)
#guard 0 < (tOutArea (K := Fraction) 3 1 1).lo 20 ∧ (tOutArea (K := Fraction) 3 1 1).hi 20 < 4
-- One step out the ends are 1/2 and 2 in u, and two steps out 1/3 and 3. The walk outward passes the same area.
#guard (tOutArea (K := Fraction) 3 2 1).hi 0 = (GammaTForm.tArea (K := Fraction) 3 2 (α := 1 / 2) (β := 2) (by decide) (by decide)).hi 0
#guard (tOutArea (K := Fraction) 3 2 2).hi 0 = (GammaTForm.tArea (K := Fraction) 3 2 (α := 1 / 3) (β := 3) (by decide) (by decide)).hi 0
#guard ((tFormOutward (K := Fraction) 3 2).area 1).hi 0 = (tOutArea (K := Fraction) 3 2 1).hi 0
#guard ((tFormOutward (K := Fraction) 3 2).area 2).hi 0 = (tOutArea (K := Fraction) 3 2 2).hi 0
