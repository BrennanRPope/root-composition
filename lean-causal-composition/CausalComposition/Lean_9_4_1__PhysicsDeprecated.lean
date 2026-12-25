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
import CausalComposition.Topics.Lean_4_2_1__GeneralRelativity
import CausalComposition.Topics.Lean_4_2_2__GRBridges
import CausalComposition.Topics.Lean_5_1_1__Electromagnetism
import CausalComposition.Topics.Lean_5_5_2__DialPotential

-- CausalComposition.Topics.Biology.Lean_8_2_3__CellBiology
deprecated_alias CellBiology.ci_is_wAdd := CellBiology.ci_is_circK

-- CausalComposition.Topics.Biology.Lean_8_2_2__Metabolism
deprecated_alias Metabolism.bisub_is_wAdd := Metabolism.bisub_is_circK
deprecated_alias Metabolism.wAdd_comm' := Metabolism.circK_comm'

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
