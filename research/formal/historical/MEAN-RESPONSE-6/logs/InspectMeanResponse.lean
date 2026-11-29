import MeanCorrelations
import MeanGreen
import MeanOccupation
import MeanShift
import MeanVolterraFourier
import MeanVolterraStability
import MeanGreenLocal
import MeanLocalGenerator
import MeanPairBounds
import MeanVolterraFDR
import MeanWindow
import MeanGreenOccupation
import MeanPoisson
import MeanPoissonLimit
import MeanVolterra
import MeanPoissonBounds
import MeanRecurrence
import MeanGreenReplacement
import MeanResponse
import ExpectedMeanResponse

namespace H2Path.Model.ResearchQuestion
section
#check meanNext
#print axioms meanNext
#check meanSiteSum
#print axioms meanSiteSum
#check meanPair
#print axioms meanPair
#check meanQQ
#print axioms meanQQ
#check meanPP
#print axioms meanPP
#check meanBond
#print axioms meanBond
#check meanQ
#print axioms meanQ
#check meanP
#print axioms meanP
#check meanProd
#print axioms meanProd
#check meanProd_apply
#print axioms meanProd_apply
#check meanVirialLocal
#print axioms meanVirialLocal
#check meanCrossEnergyLocal
#print axioms meanCrossEnergyLocal
#check meanForm
#print axioms meanForm
#check meanVirial
#print axioms meanVirial
#check meanCrossEnergy
#print axioms meanCrossEnergy
#check meanForm_value
#print axioms meanForm_value
#check meanForm_gen
#print axioms meanForm_gen
#check meanVirial_symmetric
#print axioms meanVirial_symmetric
#check meanCrossEnergy_symmetric
#print axioms meanCrossEnergy_symmetric
#check meanVirial_value
#print axioms meanVirial_value
#check meanCrossEnergy_value
#print axioms meanCrossEnergy_value
end
section
#check mean_pinned_stability
#print axioms mean_pinned_stability
#check mean_green_inversion
#print axioms mean_green_inversion
#check mean_green_energy_coefficient
#print axioms mean_green_energy_coefficient
#check mean_green_current_coefficient
#print axioms mean_green_current_coefficient
#check meanGreenExpression
#print axioms meanGreenExpression
#check mean_green_observable_tendsto
#print axioms mean_green_observable_tendsto
end
section
open private mean_microtime meanOcc_integrable from MeanOccupation
#check meanOcc
#print axioms meanOcc
#check mean_microtime
#print axioms mean_microtime
#check meanOcc_integrable
#print axioms meanOcc_integrable
#check meanOcc_add
#print axioms meanOcc_add
#check meanOcc_smul
#print axioms meanOcc_smul
#check meanOccLinear
#print axioms meanOccLinear
#check meanOcc_bound
#print axioms meanOcc_bound
#check meanOcc_dynkin_bound
#print axioms meanOcc_dynkin_bound
end
section
open private mean_next_cast from MeanShift
#check meanShift
#print axioms meanShift
#check mean_next_cast
#print axioms mean_next_cast
#check meanShift_zero
#print axioms meanShift_zero
#check meanShift_succ
#print axioms meanShift_succ
#check meanShift_pred
#print axioms meanShift_pred
#check meanShift_commutes
#print axioms meanShift_commutes
#check meanShift_ne_eventually
#print axioms meanShift_ne_eventually
end
section
#check meanModeAverage
#print axioms meanModeAverage
#check meanModeU
#print axioms meanModeU
#check meanReplacementObservable
#print axioms meanReplacementObservable
#check meanModeEigenvalue
#print axioms meanModeEigenvalue
#check meanReplacementObservable_eq
#print axioms meanReplacementObservable_eq
#check continuous_meanModeU
#print axioms continuous_meanModeU
#check continuous_meanReplacementObservable
#print axioms continuous_meanReplacementObservable
#check meanModeWeight_diff
#print axioms meanModeWeight_diff
#check oscWeightedU_mode_eigenvalue
#print axioms oscWeightedU_mode_eigenvalue
#check meanModeEigenvalue_nonneg
#print axioms meanModeEigenvalue_nonneg
#check meanModeEigenvalue_le
#print axioms meanModeEigenvalue_le
#check meanModeEigenvalue_tendsto
#print axioms meanModeEigenvalue_tendsto
end
section
open private mean_exponential_equation from MeanVolterraStability
#check mean_exponential_equation
#print axioms mean_exponential_equation
#check meanVolterra_stability
#print axioms meanVolterra_stability
end
section
open private siteFunctional qqAt ppAt shiftedQQ shift1 shift2 from MeanGreenLocal
#check meanGreenDelta
#print axioms meanGreenDelta
#check siteFunctional
#print axioms siteFunctional
#check qqAt
#print axioms qqAt
#check ppAt
#print axioms ppAt
#check shiftedQQ
#print axioms shiftedQQ
#check shift1
#print axioms shift1
#check shift2
#print axioms shift2
#check meanGreen_energy_exact
#print axioms meanGreen_energy_exact
#check meanGreen_u_exact
#print axioms meanGreen_u_exact
end
section
#check meanCrossFlux
#print axioms meanCrossFlux
#check meanVirialLocal_generator
#print axioms meanVirialLocal_generator
#check meanCrossEnergyLocal_generator
#print axioms meanCrossEnergyLocal_generator
end
section
#check meanSq
#print axioms meanSq
#check meanSq_nonneg
#print axioms meanSq_nonneg
#check mean_energy_decomp
#print axioms mean_energy_decomp
#check meanPair_bound
#print axioms meanPair_bound
#check meanPair_shell_bound
#print axioms meanPair_shell_bound
#check meanSq_shell_bounds
#print axioms meanSq_shell_bounds
#check meanQQ_bound
#print axioms meanQQ_bound
#check meanPP_bound
#print axioms meanPP_bound
end
section
open private validMicro from MeanVolterraFDR
#check meanMacroPath
#print axioms meanMacroPath
#check meanY
#print axioms meanY
#check meanY_original
#print axioms meanY_original
#check continuous_mean_observe
#print axioms continuous_mean_observe
#check validMicro
#print axioms validMicro
#check continuousOn_meanY
#print axioms continuousOn_meanY
#check meanOcc_micro_scale
#print axioms meanOcc_micro_scale
#check oscForward_fixed_centered
#print axioms oscForward_fixed_centered
#check meanY_fdr
#print axioms meanY_fdr
end
section
#check MeanWindow
#print axioms MeanWindow
#check meanWindows
#print axioms meanWindows
#check meanPhi
#print axioms meanPhi
#check meanWinOcc
#print axioms meanWinOcc
#check meanWQ
#print axioms meanWQ
#check meanWP
#print axioms meanWP
#check meanWindows_n
#print axioms meanWindows_n
#check meanWindows_size
#print axioms meanWindows_size
#check meanWindows_uniform
#print axioms meanWindows_uniform
#check meanPhi_bound
#print axioms meanPhi_bound
#check meanPhi_step
#print axioms meanPhi_step
#check meanShift_trans_next
#print axioms meanShift_trans_next
#check meanShift_trans_prev
#print axioms meanShift_trans_prev
end
section
open private greenWeight_nonneg meanGreen_shell greenWeightP greenWeightQ from MeanGreenOccupation
#check meanGreenWeight
#print axioms meanGreenWeight
#check greenWeight_nonneg
#print axioms greenWeight_nonneg
#check meanGreen_shell
#print axioms meanGreen_shell
#check greenWeightP
#print axioms greenWeightP
#check greenWeightQ
#print axioms greenWeightQ
#check meanGreen_occupation_bound
#print axioms meanGreen_occupation_bound
#check meanGreen_occupation_tendsto
#print axioms meanGreen_occupation_tendsto
end
section
open private mv_add mv_sub mv_smul mv_weight_sub mv_prev mv_next from MeanPoisson
#check mv_add
#print axioms mv_add
#check mv_sub
#print axioms mv_sub
#check mv_smul
#print axioms mv_smul
#check mv_weight_sub
#print axioms mv_weight_sub
#check mv_prev
#print axioms mv_prev
#check mv_next
#print axioms mv_next
#check mean_perm_prev
#print axioms mean_perm_prev
#check meanVirial_generator
#print axioms meanVirial_generator
#check meanOutgoing
#print axioms meanOutgoing
#check meanCrossEnergy_generator
#print axioms meanCrossEnergy_generator
end
section
#check meanOcc_sub
#print axioms meanOcc_sub
#check mean_window_poisson
#print axioms mean_window_poisson
#check continuous_meanQQ
#print axioms continuous_meanQQ
#check continuous_meanPP
#print axioms continuous_meanPP
end
section
open private meanOcc_split baseBudget_tendsto from MeanVolterra
#check meanOcc_split
#print axioms meanOcc_split
#check meanVolterra_residual
#print axioms meanVolterra_residual
#check baseBudget_tendsto
#print axioms baseBudget_tendsto
#check meanResponse_uniform_of_integrated_replacement
#print axioms meanResponse_uniform_of_integrated_replacement
#check meanResponse_of_integrated_replacement
#print axioms meanResponse_of_integrated_replacement
end
section
#check meanVirial_bound
#print axioms meanVirial_bound
#check meanCrossEnergy_bound
#print axioms meanCrossEnergy_bound
#check meanVirial_generator_bound
#print axioms meanVirial_generator_bound
#check meanCrossEnergy_generator_bound
#print axioms meanCrossEnergy_generator_bound
end
section
#check meanWQ_recurrence
#print axioms meanWQ_recurrence
#check meanWP_off
#print axioms meanWP_off
#check meanWQ_green
#print axioms meanWQ_green
end
section
#check meanReplacement_uniform
#print axioms meanReplacement_uniform
end
section
#check backwardHeatMode_uniform
#print axioms backwardHeatMode_uniform
#check conditionalHeatMode_uniform
#print axioms conditionalHeatMode_uniform
#check referenceHydro_meanResponse_proved
#print axioms referenceHydro_meanResponse_proved
#check referenceHydroInputs_proved
#print axioms referenceHydroInputs_proved
#check referenceHydroTheorem_proved
#print axioms referenceHydroTheorem_proved
#check originalSupply_of_skeleton
#print axioms originalSupply_of_skeleton
#check cat_lln_of_skeleton
#print axioms cat_lln_of_skeleton
end
section
end
#print ReferenceHydroInputs
#print referenceHydro_meanResponse_proved
#check referenceHydroTheorem_proved
#check cat_lln_of_skeleton
end H2Path.Model.ResearchQuestion
run_cmd do
  let env ← Lean.getEnv
  let wanted : List String := ["MeanCorrelations", "MeanGreen", "MeanOccupation", "MeanShift", "MeanVolterraFourier", "MeanVolterraStability", "MeanGreenLocal", "MeanLocalGenerator", "MeanPairBounds", "MeanVolterraFDR", "MeanWindow", "MeanGreenOccupation", "MeanPoisson", "MeanPoissonLimit", "MeanVolterra", "MeanPoissonBounds", "MeanRecurrence", "MeanGreenReplacement", "MeanResponse", "ExpectedMeanResponse"]
  for mod in wanted do
    let some idx := env.getModuleIdx? (.str .anonymous mod) | throwError "module absent"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let axioms ← Lean.collectAxioms ci.name
      let type ← Lean.Elab.Command.liftTermElabM do Lean.Meta.ppExpr ci.type
      let entry := Lean.Json.mkObj [("module", Lean.toJson mod), ("name", Lean.toJson ci.name.toString),
        ("type", Lean.toJson type.pretty), ("axioms", Lean.toJson (axioms.map (·.toString)))]
      Lean.logInfo ("MEAN_KERNEL " ++ entry.compress)
