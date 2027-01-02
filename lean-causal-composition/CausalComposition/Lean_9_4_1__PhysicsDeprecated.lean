/-
  Lean_9_4_1__PhysicsDeprecated: the physics pages' pre-1.0 names, kept beside `Lean_9_4_1__Deprecated`
  ======================================================================================================

  The physics half of the old-name list (split Dec 25, 2026, since a math file never imports a physics one). Each old
  name is a deprecated alias of the new one, made by the `deprecated_alias` command of `Lean_9_4_1__Deprecated`.
-/
import FusedAlgebra.Lean_9_4_1__Deprecated
import CausalComposition.Topics.Lean_5_5_3__DarkSector
import CausalComposition.Topics.Lean_8_5_2__DataCenter
import CausalComposition.Topics.Lean_5_2_1__Thermodynamics
import CausalComposition.Topics.Lean_4_1_1__Relativity
import CausalComposition.Topics.Lean_4_1_2__TwistedBoosts
import CausalComposition.Topics.Lean_4_1_2__GravityProbeB
import CausalComposition.Topics.Lean_4_1_2__BinaryPulsar
import CausalComposition.Topics.Chemistry.Lean_8_1_1__ChemQuantum
import CausalComposition.Topics.Chemistry.Lean_8_1_2__ChemConservation
import CausalComposition.Topics.Chemistry.Lean_8_1_3__ChemPeriodic
import CausalComposition.Topics.Chemistry.Lean_8_1_4__ChemBonding
import CausalComposition.Topics.Chemistry.Lean_8_1_5__ChemStoichiometry
import CausalComposition.Topics.Chemistry.Lean_8_1_6__ChemGas
import CausalComposition.Topics.Chemistry.Lean_8_1_7__ChemGibbs
import CausalComposition.Topics.Chemistry.Lean_8_1_8__ChemEquilibrium
import CausalComposition.Topics.Chemistry.Lean_8_1_9__ChemRates
import CausalComposition.Topics.Chemistry.Lean_8_1_10__ChemElectro
import CausalComposition.Topics.Chemistry.Lean_8_1_11__ChemAcids
import CausalComposition.Topics.Chemistry.Lean_8_1_12__ChemOrganic
import CausalComposition.Topics.Chemistry.Lean_8_1_13__ChemBiochem
import CausalComposition.Topics.Biology.Lean_8_2_1__MolecularBiology
import CausalComposition.Topics.Biology.Lean_8_2_2__Metabolism
import CausalComposition.Topics.Biology.Lean_8_2_3__CellBiology
import CausalComposition.Topics.Biology.Lean_8_2_4__Genetics
import CausalComposition.Topics.Biology.Lean_8_2_5__Development
import CausalComposition.Topics.Biology.Lean_8_2_6__Physiology
import CausalComposition.Topics.Biology.Lean_8_2_7__NeuroScience
import CausalComposition.Topics.Biology.Lean_8_2_8__Evolution
import CausalComposition.Topics.Biology.Lean_8_2_9__Population
import CausalComposition.Topics.Biology.Lean_8_2_10__Ecology
import CausalComposition.Topics.Biology.Lean_8_2_11__Behaviour
import CausalComposition.Topics.Lean_0_4_2__EarlyScience
import CausalComposition.Topics.Lean_3_5_2__EntropyNoise
import CausalComposition.Topics.Lean_3_5_1__QuantumNoise
import CausalComposition.Topics.Lean_2_1_3__Hypersphere
import CausalComposition.Topics.Lean_4_4_29_37__TwistCost
import CausalComposition.Topics.Lean_4_1_3__Precession
import CausalComposition.Topics.Lean_4_2_1__GeneralRelativity
import CausalComposition.Topics.Lean_4_2_2__GRBridges
import CausalComposition.Topics.Lean_5_1_1__Electromagnetism
import CausalComposition.Topics.Lean_5_5_2__DialPotential
import CausalComposition.Topics.Lean_3_1_2__Checkerboard
import CausalComposition.Topics.Lean_3_3_3_3_1__AlgebraicJoint
import CausalComposition.Topics.Lean_4_4_30__AppendOnly
import CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick
import CausalComposition.Topics.Lean_3_1_9__ReflectionPositivity

/-! ## The naming rule's renames (docs/NAMING-RULE.md; every old and new name is in docs/naming/renames.tsv)

The shared 2×2 matrix in place of each page's own (Dec 26, 2026). -/

-- CausalComposition.Topics.Lean_3_1_2__Checkerboard
deprecated_alias Checkerboard.M2 := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias Checkerboard.M2.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias Checkerboard.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias Checkerboard.M2.b := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias Checkerboard.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias Checkerboard.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias Checkerboard.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"
deprecated_alias Checkerboard.add := CircleOp.TwoByTwoMatrix.add on Int since "2026-12-26"
deprecated_alias Checkerboard.smul := CircleOp.TwoByTwoMatrix.smul on Int since "2026-12-26"
deprecated_alias Checkerboard.one := CircleOp.TwoByTwoMatrix.one on Int since "2026-12-26"
deprecated_alias Checkerboard.circ := CircleOp.TwoByTwoMatrix.circK on Int since "2026-12-26"
deprecated_alias Checkerboard.circ_three := Checkerboard.circK_circK_eq_add_add_smul_add_smul since "2026-12-26"
deprecated_alias Checkerboard.circK_circK_eq_add := Checkerboard.circK_circK_eq_add_add_smul_add_smul since "2026-12-26"

-- CausalComposition.Topics.Lean_3_1_3__CheckerboardPotential
deprecated_alias CheckerboardPotential.M2 := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.M2.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.M2.b := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.add := CircleOp.TwoByTwoMatrix.add on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.smul := CircleOp.TwoByTwoMatrix.smul on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.one := CircleOp.TwoByTwoMatrix.one on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.scalar := CircleOp.TwoByTwoMatrix.scalar on Int since "2026-12-26"
deprecated_alias CheckerboardPotential.circ := CircleOp.TwoByTwoMatrix.circK on Int since "2026-12-26"

-- CausalComposition.Topics.Lean_3_3_3_3_1__AlgebraicJoint
deprecated_alias AlgebraicJoint.M2 := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.b := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.add := CircleOp.TwoByTwoMatrix.add on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.smul := CircleOp.TwoByTwoMatrix.smul on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.one := CircleOp.TwoByTwoMatrix.one on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.det := CircleOp.TwoByTwoMatrix.determinant on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.num := CircleOp.TwoByTwoMatrix.scalar on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.M2.diag := CircleOp.TwoByTwoMatrix.diagonal on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.det_mul := CircleOp.TwoByTwoMatrix.determinant_of_product_equal_product_of_determinants on Int since "2026-12-26"
deprecated_alias AlgebraicJoint.MR := CircleOp.TwoByTwoMatrix since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.mk := CircleOp.TwoByTwoMatrix.mk since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.a := CircleOp.TwoByTwoMatrix.topLeft since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.b := CircleOp.TwoByTwoMatrix.topRight since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.c := CircleOp.TwoByTwoMatrix.bottomLeft since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.d := CircleOp.TwoByTwoMatrix.bottomRight since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.mul := CircleOp.TwoByTwoMatrix.mul since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.add := CircleOp.TwoByTwoMatrix.add since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.smul := CircleOp.TwoByTwoMatrix.smul since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.det := CircleOp.TwoByTwoMatrix.determinant since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.num := CircleOp.TwoByTwoMatrix.scalar since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.det_mul := CircleOp.TwoByTwoMatrix.determinant_of_product_equal_product_of_determinants since "2026-12-26"
deprecated_alias AlgebraicJoint.MR.smul_mul_smul := CircleOp.TwoByTwoMatrix.smul_mul_smul since "2026-12-26"

-- CausalComposition.Topics.Lean_3_4_2__QuantumAction
deprecated_alias QuantumAction.M2 := CircleOp.TwoByTwoMatrix on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.mk := CircleOp.TwoByTwoMatrix.mk on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.b := CircleOp.TwoByTwoMatrix.topRight on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.e := CircleOp.TwoByTwoMatrix.bottomRight on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.ext' := CircleOp.TwoByTwoMatrix.ext on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.ext'_iff := CircleOp.TwoByTwoMatrix.ext_iff on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.mul := CircleOp.TwoByTwoMatrix.mul on Moves.Fraction since "2026-12-26"
deprecated_alias QuantumAction.M2.smul := CircleOp.TwoByTwoMatrix.smul on Moves.Fraction since "2026-12-26"

-- CausalComposition.Topics.Lean_4_2_2__GRBridges
deprecated_alias GRBridges.M2 := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias GRBridges.M2.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias GRBridges.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias GRBridges.M2.b := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias GRBridges.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias GRBridges.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias GRBridges.M2.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"
deprecated_alias GRBridges.M2.add := CircleOp.TwoByTwoMatrix.add on Int since "2026-12-26"
deprecated_alias GRBridges.M2.one := CircleOp.TwoByTwoMatrix.one on Int since "2026-12-26"
deprecated_alias GRBridges.M2.ext' := CircleOp.TwoByTwoMatrix.ext on Int since "2026-12-26"

-- CausalComposition.Topics.Lean_4_4_26__WriterSignatures
deprecated_alias WriterSignatures.M2 := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.a := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.b := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"
deprecated_alias WriterSignatures.M2.add := CircleOp.TwoByTwoMatrix.add on Int since "2026-12-26"
deprecated_alias WriterSignatures.mcirc := CircleOp.TwoByTwoMatrix.circ on Int since "2026-12-26"
deprecated_alias WriterSignatures.matrix_order_shows := CircleOp.TwoByTwoMatrix.circ_not_comm since "2026-12-26"

-- CausalComposition.Topics.Lean_4_4_29_32_1__ReadingsFromCore
deprecated_alias ReadingsFromCore.M2 := CircleOp.TwoByTwoMatrix since "2026-12-26"
deprecated_alias ReadingsFromCore.M2.mk := CircleOp.TwoByTwoMatrix.mk since "2026-12-26"
deprecated_alias ReadingsFromCore.M2.p := CircleOp.TwoByTwoMatrix.topLeft since "2026-12-26"
deprecated_alias ReadingsFromCore.M2.q := CircleOp.TwoByTwoMatrix.topRight since "2026-12-26"
deprecated_alias ReadingsFromCore.M2.r := CircleOp.TwoByTwoMatrix.bottomLeft since "2026-12-26"
deprecated_alias ReadingsFromCore.M2.s := CircleOp.TwoByTwoMatrix.bottomRight since "2026-12-26"
deprecated_alias ReadingsFromCore.mmul := CircleOp.TwoByTwoMatrix.mul since "2026-12-26"
deprecated_alias ReadingsFromCore.msub := CircleOp.TwoByTwoMatrix.sub since "2026-12-26"
deprecated_alias ReadingsFromCore.madd := CircleOp.TwoByTwoMatrix.add since "2026-12-26"
deprecated_alias ReadingsFromCore.msmul := CircleOp.TwoByTwoMatrix.smul since "2026-12-26"
deprecated_alias ReadingsFromCore.mone := CircleOp.TwoByTwoMatrix.one since "2026-12-26"
deprecated_alias ReadingsFromCore.mcirc := CircleOp.TwoByTwoMatrix.circK since "2026-12-26"
deprecated_alias ReadingsFromCore.circN := CircleOp.LawNonComm.circN since "2027-01-01"
deprecated_alias ReadingsFromCore.lift := CircleOp.LawNonComm.lift since "2027-01-01"
deprecated_alias ReadingsFromCore.circ_order_gap := CircleOp.LawNonComm.order_gap since "2027-01-01"

-- CausalComposition.Topics.Lean_4_4_30__AppendOnly
deprecated_alias AppendOnly.M2 := CircleOp.TwoByTwoMatrix since "2026-12-26"
deprecated_alias AppendOnly.M2.mk := CircleOp.TwoByTwoMatrix.mk since "2026-12-26"
deprecated_alias AppendOnly.M2.a := CircleOp.TwoByTwoMatrix.topLeft since "2026-12-26"
deprecated_alias AppendOnly.M2.b := CircleOp.TwoByTwoMatrix.topRight since "2026-12-26"
deprecated_alias AppendOnly.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft since "2026-12-26"
deprecated_alias AppendOnly.M2.d := CircleOp.TwoByTwoMatrix.bottomRight since "2026-12-26"
deprecated_alias AppendOnly.M2.mul := CircleOp.TwoByTwoMatrix.mul since "2026-12-26"
deprecated_alias AppendOnly.M2.one := CircleOp.TwoByTwoMatrix.one since "2026-12-26"
deprecated_alias AppendOnly.M2.det := CircleOp.TwoByTwoMatrix.determinant since "2026-12-26"
deprecated_alias AppendOnly.M2.det_mul := CircleOp.TwoByTwoMatrix.determinant_of_product_equal_product_of_determinants since "2026-12-26"
deprecated_alias AppendOnly.det_stepMat := AppendOnly.determinant_stepMat since "2026-12-26"
deprecated_alias AppendOnly.det_steps := AppendOnly.determinant_steps since "2026-12-26"

-- CausalComposition.Topics.Lean_4_1_1__Relativity
deprecated_alias Relativity.B2 := CircleOp.TwoByTwoMatrix on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.mk := CircleOp.TwoByTwoMatrix.mk on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.a := CircleOp.TwoByTwoMatrix.topLeft on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.b := CircleOp.TwoByTwoMatrix.topRight on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.c := CircleOp.TwoByTwoMatrix.bottomLeft on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.d := CircleOp.TwoByTwoMatrix.bottomRight on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.B2.mul := CircleOp.TwoByTwoMatrix.mul on Moves.Fraction since "2026-12-26"

-- CausalComposition.Topics.Lean_0_4_2__EarlyScience
deprecated_alias SimpleLaws.Ray := CircleOp.TwoByTwoMatrix on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.mk := CircleOp.TwoByTwoMatrix.mk on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.A := CircleOp.TwoByTwoMatrix.topLeft on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.B := CircleOp.TwoByTwoMatrix.topRight on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.C := CircleOp.TwoByTwoMatrix.bottomLeft on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.D := CircleOp.TwoByTwoMatrix.bottomRight on Int since "2026-12-26"
deprecated_alias SimpleLaws.Ray.mul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"

-- CausalComposition.Topics.Lean_3_1_9__ReflectionPositivity
deprecated_alias CircleOp.ReflectionPositivity.add4 := CircleOp.TwoByTwoMatrix.add on Moves.Fraction since "2026-12-26"
deprecated_alias CircleOp.ReflectionPositivity.smul4 := CircleOp.TwoByTwoMatrix.smul on Moves.Fraction since "2026-12-26"
deprecated_alias CircleOp.ReflectionPositivity.mul4 := CircleOp.TwoByTwoMatrix.mul on Moves.Fraction since "2026-12-26"

-- CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick
deprecated_alias OwnZeroTick.turnMul := CircleOp.TwoByTwoMatrix.mul on Int since "2026-12-26"

-- CausalComposition.Topics.Biology.Lean_8_2_1__MolecularBiology
deprecated_alias MolecularBiology.tr_swap := MolecularBiology.trace_swap since "2026-12-26"
deprecated_alias MolecularBiology.zb_tr := MolecularBiology.trace_zb since "2026-12-26"
deprecated_alias MolecularBiology.zb_det := MolecularBiology.determinant_zb since "2026-12-26"

-- Facts about the matrix alone, now beside the shared matrix
deprecated_alias AlgebraicJoint.smul_mul_smul := CircleOp.TwoByTwoMatrix.smul_mul_smul since "2026-12-26"
deprecated_alias ReadingsFromCore.commutator_trace_zero := CircleOp.TwoByTwoMatrix.trace_mul_sub_mul_eq_zero since "2026-12-26"

/-! ## The 1.0 rename -/

-- CausalComposition.Topics.Biology.Lean_8_2_3__CellBiology
deprecated_alias CellBiology.ci_is_wAdd := CellBiology.ci_is_circK

-- CausalComposition.Topics.Biology.Lean_8_2_2__Metabolism
deprecated_alias Metabolism.bisub_is_wAdd := Metabolism.bisub_is_circK
deprecated_alias Metabolism.wAdd_comm' := CircleOp.circK_comm

-- CausalComposition.Topics.Biology.Lean_8_2_1__MolecularBiology
deprecated_alias MolecularBiology.bind2_is_wAdd := MolecularBiology.bind2_is_circK

-- CausalComposition.Topics.Chemistry.Lean_8_1_2__ChemConservation
deprecated_alias ChemConservation.fugacity_multAdd := ChemConservation.fugacity_circ

-- CausalComposition.Topics.Chemistry.Lean_8_1_7__ChemGibbs
deprecated_alias ChemGibbs.independent_multAdd := ChemGibbs.independent_circ

-- CausalComposition.Topics.Chemistry.Lean_8_1_1__ChemQuantum
deprecated_alias ChemQuantum.fragments_multAdd := ChemQuantum.fragments_circ

-- CausalComposition.Topics.Lean_5_5_3__DarkSector
deprecated_alias DarkSector.foldMA_ge_sum := DarkSector.foldCirc_ge_sum
deprecated_alias DarkSector.multAdd_ge_add := DarkSector.circ_ge_add
deprecated_alias DarkSector.multAdd_growth_is_exponential := DarkSector.circ_growth_is_exponential

-- CausalComposition.Topics.Lean_8_5_2__DataCenter
deprecated_alias DataCenterFused.foldMA_lift_nat := DataCenterFused.foldCirc_lift_nat
deprecated_alias DataCenterFused.foldMA_split := DataCenterFused.foldCirc_split
deprecated_alias DataCenterFused.foldMA_swap := DataCenterFused.foldCirc_swap

-- CausalComposition.Topics.Lean_5_1_1__Electromagnetism
deprecated_alias Electromagnetism.doppler_multAdd := Electromagnetism.doppler_circ
deprecated_alias Electromagnetism.stokes_multAdd := Electromagnetism.stokes_circ

-- CausalComposition.Topics.Lean_4_2_2__GRBridges
deprecated_alias GRBridges.backward_part_multAdd := GRBridges.backward_part_circ
deprecated_alias GRBridges.forward_part_multAdd := GRBridges.forward_part_circ

-- CausalComposition.Topics.Lean_3_5_1__QuantumNoise
deprecated_alias QuantumNoise.madd_inverse := QuantumNoise.circ_inverse

-- CausalComposition.Topics.Lean_5_2_1__Thermodynamics
deprecated_alias ThermoFused.chain3_multAdd := ThermoFused.chain3_circ

-- CausalComposition.Topics.Lean_4_4_20_1__LeaningHelix: the shared matrix and complex number
deprecated_alias LeaningHelix.Zigzag.M2 := CircleOp.TwoByTwoMatrix on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.mk := CircleOp.TwoByTwoMatrix.mk on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.a := CircleOp.TwoByTwoMatrix.topLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.b := CircleOp.TwoByTwoMatrix.topRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2 := CircleOp.TwoByTwoMatrix on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.mk := CircleOp.TwoByTwoMatrix.mk on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.a := CircleOp.TwoByTwoMatrix.topLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.b := CircleOp.TwoByTwoMatrix.topRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.c := CircleOp.TwoByTwoMatrix.bottomLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.d := CircleOp.TwoByTwoMatrix.bottomRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.M2.mul := CircleOp.TwoByTwoMatrix.mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.eye := CircleOp.TwoByTwoMatrix.one on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.zero2 := CircleOp.TwoByTwoMatrix.zero on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.m_a := CircleOp.TwoByTwoMatrix.topLeft_mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.m_b := CircleOp.TwoByTwoMatrix.topRight_mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.m_c := CircleOp.TwoByTwoMatrix.bottomLeft_mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.m_d := CircleOp.TwoByTwoMatrix.bottomRight_mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.s_a := CircleOp.TwoByTwoMatrix.topLeft_sub on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.s_b := CircleOp.TwoByTwoMatrix.topRight_sub on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.s_c := CircleOp.TwoByTwoMatrix.bottomLeft_sub on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.s_d := CircleOp.TwoByTwoMatrix.bottomRight_sub on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.p_a := CircleOp.TwoByTwoMatrix.topLeft_add on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.p_b := CircleOp.TwoByTwoMatrix.topRight_add on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.p_c := CircleOp.TwoByTwoMatrix.bottomLeft_add on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.p_d := CircleOp.TwoByTwoMatrix.bottomRight_add on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G := CircleOp.ComplexNumber on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G.mk := CircleOp.ComplexNumber.mk on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G.re := CircleOp.ComplexNumber.re on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G.im := CircleOp.ComplexNumber.im on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G.mul := CircleOp.ComplexNumber.mul on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Walker.G.add := CircleOp.ComplexNumber.add on Moves.Fraction since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.ext := CircleOp.TwoByTwoMatrix.ext on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias LeaningHelix.Zigzag.M2.ext_iff := CircleOp.TwoByTwoMatrix.ext_iff on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"

-- CausalComposition.Topics.Lean_4_1_2__TwistedBoosts and Lean_5_1_1__Electromagnetism: the shared matrix and complex number
deprecated_alias TwistedBoosts.C := CircleOp.ComplexNumber on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.mk := CircleOp.ComplexNumber.mk on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.re := CircleOp.ComplexNumber.re on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.im := CircleOp.ComplexNumber.im on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.one := CircleOp.ComplexNumber.one on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.add := CircleOp.ComplexNumber.add on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.mul := CircleOp.ComplexNumber.mul on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.conj := CircleOp.ComplexNumber.conjugate on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.nsq := CircleOp.ComplexNumber.squaredNorm on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.C.ext'_iff := CircleOp.ComplexNumber.ext_iff on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.M := CircleOp.TwoByTwoMatrix on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.mk := CircleOp.TwoByTwoMatrix.mk on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.a := CircleOp.TwoByTwoMatrix.topLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.b := CircleOp.TwoByTwoMatrix.topRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.c := CircleOp.TwoByTwoMatrix.bottomLeft on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.d := CircleOp.TwoByTwoMatrix.bottomRight on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.mul := CircleOp.TwoByTwoMatrix.mul on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias TwistedBoosts.M.ext'_iff := CircleOp.TwoByTwoMatrix.ext_iff on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias Electromagnetism.maC := CircleOp.circ on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias Electromagnetism.maC_conj := Electromagnetism.circ_conjugate_eq_ofReal_squaredNorm_one_add_sub_one since "2026-12-26"
deprecated_alias TwistedBoosts.C.ext' := CircleOp.ComplexNumber.ext on Moves.Fraction since "2026-12-26"
deprecated_alias TwistedBoosts.M.ext' := CircleOp.TwoByTwoMatrix.ext on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias Electromagnetism.maC_lift := CircleOp.slope_of_circ_equal_product_of_slopes on (CircleOp.ComplexNumber Moves.Fraction) since "2026-12-26"
deprecated_alias Electromagnetism.nsq_mul := CircleOp.ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms on Moves.Fraction since "2026-12-26"
deprecated_alias Relativity.boost_mul := Relativity.product_of_boosts_equal_matrix_with_entries_one_plus_product_and_sum since "2026-12-26"
deprecated_alias Relativity.dop_vel := Relativity.velocity_addition_equal_composition_through_squared_light_shift since "2026-12-26"
deprecated_alias Hypersphere.norm_mul := Hypersphere.norm_of_product_equal_product_of_norms since "2026-12-26"
deprecated_alias QuantumNoise.comp_lx := QuantumNoise.first_coordinate_of_composition_equal_product_of_first_coordinates since "2026-12-26"
deprecated_alias QuantumNoise.comp_ly := QuantumNoise.second_coordinate_of_composition_equal_product_of_second_coordinates since "2026-12-26"
deprecated_alias QuantumNoise.comp_lz := QuantumNoise.third_coordinate_of_composition_equal_product_of_third_coordinates since "2026-12-26"
deprecated_alias TwistedBoosts.sdet_mul := TwistedBoosts.determinant_of_shape_product_equal_product_of_determinants since "2026-12-26"
deprecated_alias Precession.nsq_mul := Precession.squared_norm_of_product_equal_product_of_squared_norms since "2026-12-26"
deprecated_alias Electromagnetism.vD_mul := Electromagnetism.speed_of_composed_boosts_equal_velocity_addition since "2026-12-26"
deprecated_alias Electromagnetism.inv1_boost := Electromagnetism.boost_keeps_difference_of_squared_fields since "2026-12-26"
deprecated_alias Electromagnetism.inv2_boost := Electromagnetism.boost_keeps_dot_product_of_fields since "2026-12-26"
deprecated_alias CircleOp.TwistCost.four_mul_le := CircleOp.TwistCost.four_times_product_at_most_square_of_sum since "2026-12-26"
deprecated_alias Genetics.lens := CircleOp.composeOnTwoDials since "2027-01-02"
deprecated_alias Genetics.lens_unlinked := Genetics.composeOnTwoDials_one_div_two_eq_one_div_two since "2027-01-02"
deprecated_alias Genetics.lens_haldane := Genetics.composeOnTwoDials_neg_two_zero_eq_circK since "2027-01-02"
deprecated_alias Genetics.lens_kosambi := Genetics.composeOnTwoDials_zero_neg_four_eq_add_div since "2027-01-02"
deprecated_alias NeuroScience.lens := CircleOp.composeOnTwoDials since "2027-01-02"
deprecated_alias NeuroScience.lens_dial := NeuroScience.composeOnTwoDials_zero_eq_add_add_mul since "2027-01-02"
deprecated_alias NeuroScience.twoport_lens := NeuroScience.mul_add_mul_eq_composeOnTwoDials since "2027-01-02"
