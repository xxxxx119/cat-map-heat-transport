import OscBracketMoment
import OscCurrent
import OscForward
import OscMaxGrid
import OscModes
import OscModulus
import OscBracketLocal
import OscCalibration
import OscCurrentPath
import OscEnergyBounds
import OscMax
import OscBracketCost
import OscPathDecomposition
import OscProbability
import Oscillation
import OscBoundary
import ExpectedOscillation

namespace H2Path.Model.ResearchQuestion
section
#check osc_site_energy_second
#print axioms osc_site_energy_second
#check osc_slow_second_moment
#print axioms osc_slow_second_moment
end
section
open private oscPair osc_all_rotations_twice from OscCurrent
#check oscBond
#print axioms oscBond
#check oscPair
#print axioms oscPair
#check oscLocalCorrector
#print axioms oscLocalCorrector
#check oscLocalCorrector_apply
#print axioms oscLocalCorrector_apply
#check oscLocalCorrector_value
#print axioms oscLocalCorrector_value
#check oscCorrector
#print axioms oscCorrector
#check oscCorrector_symmetric
#print axioms oscCorrector_symmetric
#check oscLocalU
#print axioms oscLocalU
#check oscWeightedU
#print axioms oscWeightedU
#check osc_all_rotations_twice
#print axioms osc_all_rotations_twice
#check oscLocal_fdr
#print axioms oscLocal_fdr
#check oscWeighted_fdr
#print axioms oscWeighted_fdr
end
section
#check oscForward
#print axioms oscForward
#check oscForward_martingale
#print axioms oscForward_martingale
#check oscForward_continuous
#print axioms oscForward_continuous
#check oscForward_zero
#print axioms oscForward_zero
end
section
#check oscDyadic
#print axioms oscDyadic
#check oscDyadic_mono
#print axioms oscDyadic_mono
#check oscDyadic_last
#print axioms oscDyadic_last
#check oscDyadic_refine
#print axioms oscDyadic_refine
#check oscGridEvent
#print axioms oscGridEvent
#check oscGridEvent_mono
#print axioms oscGridEvent_mono
#check measurableSet_oscGridEvent
#print axioms measurableSet_oscGridEvent
#check osc_dyadic_finite_max
#print axioms osc_dyadic_finite_max
end
section
open private osc_site_step osc_prev_step from OscModes
#check oscModeWeight
#print axioms oscModeWeight
#check osc_site_step
#print axioms osc_site_step
#check osc_prev_step
#print axioms osc_prev_step
#check oscModeWeight_abs_le
#print axioms oscModeWeight_abs_le
#check oscModeWeight_delta
#print axioms oscModeWeight_delta
#check oscModeWeight_const
#print axioms oscModeWeight_const
end
section
#check osc_modulus_ae
#print axioms osc_modulus_ae
#check osc_zero_horizon_event
#print axioms osc_zero_horizon_event
end
section
open private osc_coord_energy osc_turn_component_bound from OscBracketLocal
#check oscCorrector_site_derivative
#print axioms oscCorrector_site_derivative
#check osc_coord_energy
#print axioms osc_coord_energy
#check osc_turn_component_bound
#print axioms osc_turn_component_bound
#check oscCorrector_square_local
#print axioms oscCorrector_square_local
#check oscCorrector_bracket_local
#print axioms oscCorrector_bracket_local
end
section
#check osc_zero_frequency_weights
#print axioms osc_zero_frequency_weights
#check osc_zero_frequency_corrector
#print axioms osc_zero_frequency_corrector
#check osc_zero_frequency_terms
#print axioms osc_zero_frequency_terms
#check osc_reference_zero_window_event
#print axioms osc_reference_zero_window_event
#check osc_actual_equal_time_increments
#print axioms osc_actual_equal_time_increments
end
section
open private osc_energyAt_deriv osc_energyAt_rotate osc_gauge_flux osc_weighted_flux from OscCurrentPath
#check osc_energyAt_deriv
#print axioms osc_energyAt_deriv
#check osc_energyAt_rotate
#print axioms osc_energyAt_rotate
#check osc_gauge_flux
#print axioms osc_gauge_flux
#check osc_reference_energy_deriv
#print axioms osc_reference_energy_deriv
#check osc_reference_local_continuity
#print axioms osc_reference_local_continuity
#check osc_weighted_flux
#print axioms osc_weighted_flux
#check continuous_oscWeightedU
#print axioms continuous_oscWeightedU
#check oscCurrent_decomposition
#print axioms oscCurrent_decomposition
end
section
open private oscDensity oscDensity_sum osc_scalar_corrector osc_scalar_u osc_local_sum_bound osc_weighted_energy_bound from OscEnergyBounds
#check oscDensity
#print axioms oscDensity
#check oscDensity_sum
#print axioms oscDensity_sum
#check osc_scalar_corrector
#print axioms osc_scalar_corrector
#check osc_scalar_u
#print axioms osc_scalar_u
#check osc_local_sum_bound
#print axioms osc_local_sum_bound
#check osc_local_corrector_bound
#print axioms osc_local_corrector_bound
#check osc_local_u_bound
#print axioms osc_local_u_bound
#check osc_weighted_energy_bound
#print axioms osc_weighted_energy_bound
#check osc_corrector_bound
#print axioms osc_corrector_bound
#check osc_u_bound
#print axioms osc_u_bound
end
section
open private oscDyadic_approx from OscMax
#check oscDyadic_approx
#print axioms oscDyadic_approx
#check osc_continuous_max_eq_dyadic
#print axioms osc_continuous_max_eq_dyadic
#check measurableSet_continuous_max
#print axioms measurableSet_continuous_max
#check continuous_martingale_weak_max
#print axioms continuous_martingale_weak_max
#check modeErrorEvent_martingale_weak_max
#print axioms modeErrorEvent_martingale_weak_max
end
section
#check oscCostCoefficient
#print axioms oscCostCoefficient
#check oscCostCoefficient_nonneg
#print axioms oscCostCoefficient_nonneg
#check osc_corrector_bracket_mean
#print axioms osc_corrector_bracket_mean
#check osc_corrector_microscopic_cost
#print axioms osc_corrector_microscopic_cost
#check osc_corrector_diffusive_cost
#print axioms osc_corrector_diffusive_cost
end
section
#check osc_path_increment_identity
#print axioms osc_path_increment_identity
#check osc_path_increment
#print axioms osc_path_increment
end
section
#check osc_corrector_max_cost
#print axioms osc_corrector_max_cost
#check osc_corrector_max_vanishes
#print axioms osc_corrector_max_vanishes
end
section
#check reference_mode_modulus_rate
#print axioms reference_mode_modulus_rate
#check referenceHydro_oscillation_proved
#print axioms referenceHydro_oscillation_proved
#check referenceHydroInputs_of_meanResponse
#print axioms referenceHydroInputs_of_meanResponse
end
section
#check OriginalReferenceMeanResponse
#print axioms OriginalReferenceMeanResponse
#check referenceHydroTheorem_of_meanResponse
#print axioms referenceHydroTheorem_of_meanResponse
#check originalSupply_of_skeleton_and_meanResponse
#print axioms originalSupply_of_skeleton_and_meanResponse
#check cat_lln_of_skeleton_and_meanResponse
#print axioms cat_lln_of_skeleton_and_meanResponse
end
section
end
#print ReferenceHydroInputs
#print referenceHydro_oscillation_proved
end H2Path.Model.ResearchQuestion
run_cmd do
  let env ← Lean.getEnv
  let wanted : List String := ["OscBracketMoment", "OscCurrent", "OscForward", "OscMaxGrid", "OscModes", "OscModulus", "OscBracketLocal", "OscCalibration", "OscCurrentPath", "OscEnergyBounds", "OscMax", "OscBracketCost", "OscPathDecomposition", "OscProbability", "Oscillation", "OscBoundary", "ExpectedOscillation"]
  for mod in wanted do
    let some idx := env.getModuleIdx? (.str .anonymous mod) | throwError "module absent"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let axioms ← Lean.collectAxioms ci.name
      let type ← Lean.Elab.Command.liftTermElabM do Lean.Meta.ppExpr ci.type
      let entry := Lean.Json.mkObj [("module", Lean.toJson mod), ("name", Lean.toJson ci.name.toString),
        ("type", Lean.toJson type.pretty), ("axioms", Lean.toJson (axioms.map (·.toString)))]
      Lean.logInfo ("OSC_KERNEL " ++ entry.compress)
