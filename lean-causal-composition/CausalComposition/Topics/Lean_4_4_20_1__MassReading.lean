/-
  4.4.20.1 The mass turn read as mass: the physics reading of the number systems (claim C144)
  ===========================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md (finding 16)
  and the math result it reads, topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/ (core result 2.3,
  claim C115). Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  Core result 2.3 was split, and the physics work is meant to depend on the math side. This file is where the
  physics side depends on the math side in Lean: it imports
  0.4.4.1 (`NumberJobs`) and uses its complex slice.

  What is proved here:

    `space_wave` (moved here from `Lean_4_4_20_1__LeaningHelix.lean`, same name and statement): the first-order rule
    G = a·s1 + b·s2 + c·s3 + m·mt done twice is a² + b² + c² − m², the wave rule with a mass gap. The proof is now
    three steps, each named: the speeds done twice give a² + b² + c² (`speed_twice`), the speeds and the mass turn
    anticommute so the cross terms cancel (`speed_mass_anticommute`), and the mass turn done twice is −1, which is
    the complex slice of the math result (`NumberJobs.complex_in_join`, core result 2.3). So the −m² in the wave
    rule is the math result's −1, read as a mass.

  What is a reading, not proved: that the −1 slice is a cell's mass. That rests on turns as multiplications
  (C119), a frame's tick as a turn (C121) and the other physics supports listed under claim C144 (docs/claims.csv); the math result C115 needs none of them.
-/
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import CausalComposition.Topics.Lean_4_4_20_1__LeaningHelix
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace LeaningHelix.Zigzag
open CircleOp.ComplexNumber (conjugate)

set_option linter.unusedSimpArgs false in
/-- The speed along (a, b, c) done twice is a² + b² + c² (the split slices of the three speed flips, added; their
cross terms cancel because the flips anticommute). -/
theorem speed_twice (a b c : Moves.Fraction) (x : Pair) : sp a b c (sp a b c x) = psc (a * a + b * b + c * c) x := by
  simp only [sp, psc, s1, s2, s3, flip, conjugate]; ext <;> simp <;> constructive_ring

set_option linter.unusedSimpArgs false in
/-- The speed along any direction and the mass turn anticommute: speed after mass is minus mass after speed. -/
theorem speed_mass_anticommute (a b c : Moves.Fraction) (x : Pair) : sp a b c (mt x) = psc (-1) (mt (sp a b c x)) := by
  simp only [sp, psc, mt, s1, s2, s3, flip, conjugate]; ext <;> simp <;> constructive_ring

set_option linter.unusedSimpArgs false in
/-- The first-order rule in space with mass m, built: G = a·s1 + b·s2 + c·s3 + m·mass, with a, b, c the rates of change
along the three directions. Done twice it is a² + b² + c² − m²: ∂ₜ² = ∂ₓ² + ∂ᵧ² + ∂_z² − m², Klein–Gordon in full
space with mass m. The −m² is the math result's complex slice (`NumberJobs.complex_in_join`: the mass turn done twice
is −1, core result 2.3) read as a mass (claim C144). -/
theorem space_wave (a b c m : Moves.Fraction) (x : Pair) :
    let G : Pair → Pair := fun v => sp a b c v + psc m (mt v)
    G (G x) = psc (a * a + b * b + c * c - m * m) x := by
  intro G
  -- Spread G over the sum: speed of speed, speed of mass, mass of speed, mass of mass.
  have spread : G (G x) = sp a b c (sp a b c x) + sp a b c (psc m (mt x))
      + psc m (mt (sp a b c x)) + psc m (mt (psc m (mt x))) := by
    simp only [G, sp, psc, mt, s1, s2, s3, flip, conjugate]; ext <;> simp <;> constructive_ring
  have mass_scale : mt (psc m (mt x)) = psc m (mt (mt x)) := by
    simp only [psc, mt, flip, conjugate]; ext <;> simp <;> constructive_ring
  have speed_scale : sp a b c (psc m (mt x)) = psc m (sp a b c (mt x)) := by
    simp only [sp, psc, mt, s1, s2, s3, flip, conjugate]; ext <;> simp <;> constructive_ring
  rw [spread, mass_scale, speed_scale, speed_twice, speed_mass_anticommute, NumberJobs.complex_in_join]
  -- What is left: (a² + b² + c²)·x − m·y + m·y − m²·x, with y = mass after speed.
  generalize mt (sp a b c x) = y
  simp only [psc]; ext <;> simp <;> constructive_ring

end LeaningHelix.Zigzag
