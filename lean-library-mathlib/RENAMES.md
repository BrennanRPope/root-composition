# Renames: mult-add to the circle operation (Dec 25, 2026)

The operation `a ✳ b = a + b + a * b` was called "mult-add" here and is called the circle operation, its name in ring theory, in the core library ([lean-library](../lean-library/README.md)). This edition now follows the core library's names for the operation, apart from the few listed under [Where the names differ](#where-the-names-differ-from-the-core-library). No statement or proof changed, only names and the wording of comments. There are no deprecated aliases for the old names.

## Whole names

| Was | Now |
|---|---|
| namespace `MultAdd` | `CircleOp` |
| namespace `MAFound` | `CircFound` |
| structure and namespace `MAFound.MARing` | `CircFound.CircRing` |
| structure and namespace `MAFound.MAField` | `CircFound.CircField` |
| namespace `LinearAlgebraMA` | `LinearAlgebraCirc` |
| namespace `PiMultAdd` | `PiCircle` |
| namespace `FinanceMultAdd` | `FinanceCircle` |
| `Foundations/MultAddRing.lean` | `Foundations/CircleRing.lean` |

Structure fields named `madd…` are now `circ…` (`CircRing.circ`, `CircRing.circ_comm`, `CircRing.circ_assoc`, `CircRing.circ_wall`, `CircRing.circ_add`; `FusedPeano.circ`, `circ_zero`, `circ_succ`). The symbol `✳` is unchanged; the core library writes the same operation `◯`.

## Where the names differ from the core library

| Here | Core library | Why |
|---|---|---|
| `CircFound.CircRing.circleOp_eq_circ` | `CircFound.CircRing.add_add_mul_eq_circ` | Here the left side is written `a ✳ b`; there it is written out as `a + b + a * b`. |
| `CircFound.FusedPeano.circleOp_eq_circ` | `CircFound.FusedPeano.circ_eq` | The same. |
| `LinearAlgebraCirc.algCircK` | `LinearAlgebraCirc.M2.circK`, `M3.circK` | One definition for any algebra, with the scalar `k` acting on the product. `CircleOp.circK` is open in the same file, so a second `circK` would be ambiguous. |

Facts restated in Mathlib's style also have their own names, chosen when the library was ported. They take the core library's names in small batches under [the naming rule](../docs/NAMING-RULE.md); [renames.tsv](../docs/naming/renames.tsv) lists each old and new name, starting with the facts that slopes multiply (`one_add_circ` is now `slope_of_circ_equal_product_of_slopes`, as there). The tables in `port-notes/` pair every original fact with its name here.

## Facts and definitions whose own name changed

A fact not listed here kept its own name and only moved with its namespace, for example `MultAdd.mpow_add` to `CircleOp.mpow_add` and `MAFound.MARing.mul_comm` to `CircFound.CircRing.mul_comm`.

| File | Was | Now |
|---|---|---|
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd` | `CircleOp.circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_def` | `CircleOp.circ_def` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_zero` | `CircleOp.circ_zero` |
| `FusedAlgebra/Basic.lean` | `MultAdd.zero_multAdd` | `CircleOp.zero_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.val_mul_eq_multAdd` | `CircleOp.val_mul_eq_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.equiv_multAdd` | `CircleOp.equiv_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_assoc` | `CircleOp.circ_assoc` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList` | `CircleOp.foldCirc` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList_nil` | `CircleOp.foldCirc_nil` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList_cons` | `CircleOp.foldCirc_cons` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList_append` | `CircleOp.foldCirc_append` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList_replicate` | `CircleOp.foldCirc_replicate` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_comm` | `CircleOp.circ_comm` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_left_comm` | `CircleOp.circ_left_comm` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_right_comm` | `CircleOp.circ_right_comm` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddList_perm` | `CircleOp.foldCirc_perm` |
| `FusedAlgebra/Basic.lean` | `MultAdd.one_add_multAdd` | `CircleOp.one_add_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_add_one` | `CircleOp.circ_add_one` |
| `FusedAlgebra/Basic.lean` | `MultAdd.one_add_multAddList` | `CircleOp.one_add_foldCirc` |
| `FusedAlgebra/Basic.lean` | `MultAdd.one_add_multAddList_eq_sum_sublists` | `CircleOp.one_add_foldCirc_eq_sum_sublists` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd` | `CircleOp.circK` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_def` | `CircleOp.circK_def` |
| `FusedAlgebra/Basic.lean` | `MultAdd.one_add_mul_wAdd` | `CircleOp.one_add_mul_circK` |
| `FusedAlgebra/Basic.lean` | `MultAdd.mul_wAdd` | `CircleOp.mul_circK` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_comm` | `CircleOp.circK_comm` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_assoc` | `CircleOp.circK_assoc` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_zero` | `CircleOp.circK_zero` |
| `FusedAlgebra/Basic.lean` | `MultAdd.zero_wAdd` | `CircleOp.zero_circK` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_weight_zero` | `CircleOp.circK_weight_zero` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_one` | `CircleOp.circK_one` |
| `FusedAlgebra/Basic.lean` | `MultAdd.neg_one_multAdd` | `CircleOp.neg_one_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_neg_one` | `CircleOp.circ_neg_one` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_eq_mul_sub_one` | `CircleOp.circ_eq_mul_sub_one` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_neg_one` | `CircleOp.circK_neg_one` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_neg_one_eq_neg_multAdd` | `CircleOp.circK_neg_one_eq_neg_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_neg_neg` | `CircleOp.circK_neg_neg` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddInv` | `CircleOp.circInv` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAdd_multAddInv` | `CircleOp.circ_circInv` |
| `FusedAlgebra/Basic.lean` | `MultAdd.multAddInv_multAdd` | `CircleOp.circInv_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.neg_one_multAdd_ne_zero` | `CircleOp.neg_one_circ_ne_zero` |
| `FusedAlgebra/Basic.lean` | `MultAdd.msub_multAdd` | `CircleOp.msub_circ` |
| `FusedAlgebra/Basic.lean` | `MultAdd.msub_eq_multAdd_multAddInv` | `CircleOp.msub_eq_circ_circInv` |
| `FusedAlgebra/Basic.lean` | `MultAdd.wAdd_wall` | `CircleOp.circK_wall` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.zero_madd` | `CircFound.FusedPeano.zero_circ` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.succ_madd` | `CircFound.FusedPeano.succ_circ` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.madd_comm` | `CircFound.FusedPeano.circ_comm` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.madd_sadd` | `CircFound.FusedPeano.circ_sadd` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.madd_assoc` | `CircFound.FusedPeano.circ_assoc` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.toN_madd` | `CircFound.FusedPeano.toN_circ` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.multAdd_eq` | `CircFound.FusedPeano.circleOp_eq_circ` |
| `FusedAlgebra/Foundations/FusedPeano.lean` | `MAFound.FusedPeano.madd_eq` | `CircFound.FusedPeano.circ_eq_add_add_mul` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.axioms_of_maRing` | `CircFound.Independence.axioms_of_circRing` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.maRingOfAxioms` | `CircFound.Independence.circRingOfAxioms` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.m2_multAdd` | `CircFound.Independence.m2_circ` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.m3_multAdd` | `CircFound.Independence.m3_circ` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.m4_multAdd` | `CircFound.Independence.m4_circ` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.wAdd_axioms` | `CircFound.Independence.circK_axioms` |
| `FusedAlgebra/Foundations/Independence.lean` | `MAFound.Independence.Tri.madd` | `CircFound.Independence.Tri.circ` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MARing` | `CircFound.CircRing` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MARing.madd_zero` | `CircFound.CircRing.circ_zero` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MARing.zero_madd` | `CircFound.CircRing.zero_circ` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MARing.madd_eq` | `CircFound.CircRing.circ_eq` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MARing.multAdd_eq` | `CircFound.CircRing.circleOp_eq_circ` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.roundtrip_madd` | `CircFound.roundtrip_circ` |
| `FusedAlgebra/Foundations/CircleRing.lean` | `MAFound.MAField` | `CircFound.CircField` |
| `FusedAlgebra/Rungs.lean` | `MultAdd.fexp_eq_multAdd` | `CircleOp.fexp_eq_circ` |
| `FusedAlgebra/Rungs.lean` | `MultAdd.fexp_multAdd_left` | `CircleOp.fexp_circ_left` |
| `FusedAlgebra/Rungs.lean` | `MultAdd.multAdd_succ` | `CircleOp.circ_succ` |
| `FusedAlgebra/Rungs.lean` | `MultAdd.ftet_multAdd_left_ne` | `CircleOp.ftet_circ_left_ne` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.multAdd_unit_iff` | `AbstractAlgebra.circ_unit_iff` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.multAdd_unit_iff_isQuasiregular` | `AbstractAlgebra.circ_unit_iff_isQuasiregular` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.isUnit_one_add_mul_of_wAdd_eq_zero` | `AbstractAlgebra.isUnit_one_add_mul_of_circK_eq_zero` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.int_multAdd_units` | `AbstractAlgebra.int_circ_units` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.multAdd_fadd` | `AbstractAlgebra.circ_fadd` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.multAdd_not_distrib_add` | `AbstractAlgebra.circ_not_distrib_add` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.mpow_multAdd` | `AbstractAlgebra.mpow_circ` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.tateRel_multAdd` | `AbstractAlgebra.tateRel_circ` |
| `FusedAlgebra/Topics/AbstractAlgebra.lean` | `AbstractAlgebra.multAdd_one_wall_mod7` | `AbstractAlgebra.circ_one_wall_mod7` |
| `FusedAlgebra/Topics/Calculus.lean` | `MultAdd.Calculus.mint_multAdd` | `CircleOp.Calculus.mint_circ` |
| `FusedAlgebra/Topics/Calculus.lean` | `MultAdd.Calculus.fwdDiff_multAdd` | `CircleOp.Calculus.fwdDiff_circ` |
| `FusedAlgebra/Topics/Chemistry/ChemConservation.lean` | `ChemConservation.fugacity_multAdd` | `ChemConservation.fugacity_circ` |
| `FusedAlgebra/Topics/Chemistry/ChemQuantum.lean` | `ChemQuantum.fragments_multAdd` | `ChemQuantum.fragments_circ` |
| `FusedAlgebra/Topics/DarkSector.lean` | `DarkSector.multAdd_growth_is_exponential` | `DarkSector.circ_growth_is_exponential` |
| `FusedAlgebra/Topics/DarkSector.lean` | `DarkSector.add_le_multAdd` | `DarkSector.add_le_circ` |
| `FusedAlgebra/Topics/DarkSector.lean` | `DarkSector.multAddList_nonneg` | `DarkSector.foldCirc_nonneg` |
| `FusedAlgebra/Topics/DarkSector.lean` | `DarkSector.sum_le_multAddList` | `DarkSector.sum_le_foldCirc` |
| `FusedAlgebra/Topics/DarkSector.lean` | `DarkSector.one_add_mul_one_add_of_multAdd_eq_zero` | `DarkSector.one_add_mul_one_add_of_circ_eq_zero` |
| `FusedAlgebra/Topics/DataCenter.lean` | `DataCenterFused.multAddList_add_one` | `DataCenterFused.foldCirc_add_one` |
| `FusedAlgebra/Topics/DataCenter.lean` | `DataCenterFused.multAddList_swap` | `DataCenterFused.foldCirc_swap` |
| `FusedAlgebra/Topics/DataCenter.lean` | `DataCenterFused.multAddList_split` | `DataCenterFused.foldCirc_split` |
| `FusedAlgebra/Topics/DialSweep.lean` | `DialSweep.smul_wmadd` | `DialSweep.smul_algCircK` |
| `FusedAlgebra/Topics/DialSweep.lean` | `DialSweep.kmadd` | `DialSweep.kcirc` |
| `FusedAlgebra/Topics/DialSweep.lean` | `DialSweep.one_add_kmadd_mul` | `DialSweep.one_add_kcirc_mul` |
| `FusedAlgebra/Topics/DialSweep.lean` | `DialSweep.wAdd_neg_div` | `DialSweep.circK_neg_div` |
| `FusedAlgebra/Topics/Elliptic.lean` | `EllipticLead.tate_q0_is_multAdd` | `EllipticLead.tate_q0_is_circ` |
| `FusedAlgebra/Topics/Elliptic.lean` | `EllipticLead.multAdd_curve_d` | `EllipticLead.circ_curve_d` |
| `FusedAlgebra/Topics/Fermat/Fermat3.lean` | `Fermat3.flt3_multAdd_iff` | `Fermat3.flt3_circ_iff` |
| `FusedAlgebra/Topics/Fermat/Fermat3.lean` | `Fermat3.flt3_multAdd` | `Fermat3.flt3_circ` |
| `FusedAlgebra/Topics/Fermat/FreyPieces.lean` | `FreyPieces.node_chord_multAdd` | `FreyPieces.node_chord_circ` |
| `FusedAlgebra/Topics/Fermat/FreyPieces.lean` | `FreyPieces.flt_multAdd` | `FreyPieces.flt_circ` |
| `FusedAlgebra/Topics/Finance.lean` | `FinanceMultAdd.multAddList_eq_growth` | `FinanceCircle.foldCirc_eq_growth` |
| `FusedAlgebra/Topics/Infinities.lean` | `Infinities.maddOnes_succ` | `Infinities.circOnes_succ` |
| `FusedAlgebra/Topics/InformationTheory.lean` | `InfoFused.union_is_flipped_madd` | `InfoFused.union_is_flipped_circ` |
| `FusedAlgebra/Topics/JetFields.lean` | `MultAdd.JetFields.WDual.units_multAdd` | `CircleOp.JetFields.WDual.units_circ` |
| `FusedAlgebra/Topics/Landscape.lean` | `LandscapeMap.multAdd_point` | `LandscapeMap.circ_is_point_with_walls_at_neg_one_and_infinity` |
| `FusedAlgebra/Topics/Landscape.lean` | `LandscapeMap.dial_is_multAdd` | `LandscapeMap.dial_is_circ_in_other_units` |
| `FusedAlgebra/Topics/LeeYangCluster.lean` | `LeeYangCluster.wAdd_units` | `LeeYangCluster.circK_units` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd` | `LinearAlgebraCirc.algCircK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd_def` | `LinearAlgebraCirc.algCircK_def` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.one_add_smul_wmadd` | `LinearAlgebraCirc.one_add_smul_algCircK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd_zero_weight` | `LinearAlgebraCirc.algCircK_zero_weight` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd_one` | `LinearAlgebraCirc.algCircK_one` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd_eq_wAdd` | `LinearAlgebraCirc.algCircK_eq_circK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.det_one_add_multAdd` | `LinearAlgebraCirc.det_one_add_circ` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.det_one_add_smul_wmadd` | `LinearAlgebraCirc.det_one_add_smul_algCircK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.wmadd_zero_transpose` | `LinearAlgebraCirc.algCircK_zero_transpose` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.multAdd_inv_sub_one` | `LinearAlgebraCirc.circ_inv_sub_one` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.msubM_multAdd` | `LinearAlgebraCirc.msubM_circ` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.dialTwo_wmadd` | `LinearAlgebraCirc.dialTwo_algCircK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.diagonal_is_multAdd` | `LinearAlgebraCirc.diagonal_is_circ` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.multAdd_not_comm` | `LinearAlgebraCirc.circ_not_comm` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.dialThree_wmadd` | `LinearAlgebraCirc.dialThree_algCircK` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.fl_multAdd` | `LinearAlgebraCirc.fl_circ` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.multAdd_is_zoom` | `LinearAlgebraCirc.circ_is_zoom` |
| `FusedAlgebra/Topics/LinearAlgebra.lean` | `LinearAlgebraMA.mono_multAdd` | `LinearAlgebraCirc.mono_circ` |
| `FusedAlgebra/Topics/NumberPlane.lean` | `SimpleLaws.multAdd_point_u` | `SimpleLaws.circ_point_u` |
| `FusedAlgebra/Topics/NumberPlane.lean` | `SimpleLaws.multAdd_point_re` | `SimpleLaws.circ_point_re` |
| `FusedAlgebra/Topics/NumberPlane.lean` | `SimpleLaws.norm_multAdd` | `SimpleLaws.norm_circ` |
| `FusedAlgebra/Topics/NumberPlane.lean` | `SimpleLaws.norm_multAdd_tilted` | `SimpleLaws.norm_circ_tilted` |
| `FusedAlgebra/Topics/NumberPlane.lean` | `SimpleLaws.norm_multAdd_lift` | `SimpleLaws.norm_circ_lift` |
| `FusedAlgebra/Topics/OsgoodInverse.lean` | `MultAdd.OsgoodInverse.ric_step_multAdd` | `CircleOp.OsgoodInverse.ric_step_circ` |
| `FusedAlgebra/Topics/Patterns.lean` | `Patterns.multAdd_den_one` | `Patterns.circ_denominator_one` |
| `FusedAlgebra/Topics/Patterns.lean` | `Patterns.iter_multAdd` | `Patterns.iter_circ` |
| `FusedAlgebra/Topics/Patterns.lean` | `Patterns.multAdd_iter` | `Patterns.circ_iterate_denominator_one` |
| `FusedAlgebra/Topics/Pi.lean` | `PiMultAdd.multAdd_self_eq_zero_iff` | `PiCircle.circ_self_eq_zero_iff` |
| `FusedAlgebra/Topics/QAcross/Partitions.lean` | `QPartitions.eulerMA` | `QPartitions.eulerCirc` |
| `FusedAlgebra/Topics/QAcross/Partitions.lean` | `QPartitions.euler_is_multAdd_30` | `QPartitions.euler_is_circ_30` |
| `FusedAlgebra/Topics/QAcross/Partitions.lean` | `QPartitions.one_add_multAddList_neg_pow` | `QPartitions.one_add_foldCirc_neg_pow` |
| `FusedAlgebra/Topics/QAcross/QCounting.lean` | `QCounting.ising_multAdd` | `QCounting.ising_circ` |
| `FusedAlgebra/Topics/QuantumNoise.lean` | `QuantumNoise.madd_inverse` | `QuantumNoise.circ_inverse` |
| `FusedAlgebra/Topics/Relativity.lean` | `Relativity.rung_one_is_multAdd` | `Relativity.rung_one_is_circ` |
| `FusedAlgebra/Topics/ShapeDirections.lean` | `ShapeDirections.tau2_eq_one_add_wAdd` | `ShapeDirections.tau2_eq_one_add_circK` |
| `FusedAlgebra/Topics/SolitonsRungs.lean` | `SolitonsRungs.tau2_eq_one_add_wAdd` | `SolitonsRungs.tau2_eq_one_add_circK` |
| `FusedAlgebra/Topics/SolitonsRungs.lean` | `SolitonsRungs.wAdd_three_corner` | `SolitonsRungs.circK_three_corner` |
| `FusedAlgebra/Topics/SolitonsRungs.lean` | `SolitonsRungs.glue_is_multAdd` | `SolitonsRungs.glue_is_circ` |
| `FusedAlgebra/Topics/SolitonsRungs.lean` | `SolitonsRungs.soliton_vs_wAdd_corner` | `SolitonsRungs.soliton_vs_circK_corner` |
| `FusedAlgebra/Topics/Statistics.lean` | `StatFused.unionL_eq_neg_multAddList` | `StatFused.unionL_eq_neg_foldCirc` |
| `FusedAlgebra/Topics/Statistics.lean` | `StatFused.evidence_multAdd` | `StatFused.evidence_circ` |
| `FusedAlgebra/Topics/Thermodynamics.lean` | `ThermoFused.qlog_wAdd` | `ThermoFused.qlog_circK` |
| `FusedAlgebra/Topics/Thermodynamics.lean` | `ThermoFused.chain3_multAdd` | `ThermoFused.chain3_circ` |
| `FusedAlgebra/Topics/Topology/HopfInvariantOne.lean` | `MultAdd.HopfOne.Trunc.multAdd_eq` | `CircleOp.HopfOne.Trunc.circ_eq` |
| `FusedAlgebra/Topics/Toric/ProjectivePlane.lean` | `MultAdd.Toric.P2.trans01_multAdd` | `CircleOp.Toric.P2.trans01_circ` |
| `FusedAlgebra/Topics/Toric/ProjectivePlane.lean` | `MultAdd.Toric.P2.trans02_multAdd` | `CircleOp.Toric.P2.trans02_circ` |
