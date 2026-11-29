import ConditionalCompensator
import ConditionalFiltration
import ConditionalProduct
import ConditionalRestart
import ConditionalAdapted
import ConditionalCalibration
import ConditionalMean
import ConditionalNatural
import ConditionalPathIncrement
import ConditionalSlowLaw
import ConditionalQuadraticDynkin
import ConditionalSlowQuadraticDynkin
import ExpectedConditional

namespace H2Path.Model.ResearchQuestion
section
#check referenceCompensator
#print axioms referenceCompensator
#check referenceMartingaleProcess
#print axioms referenceMartingaleProcess
#check continuousOn_referenceCompensator
#print axioms continuousOn_referenceCompensator
#check continuousOn_referenceMartingaleProcess
#print axioms continuousOn_referenceMartingaleProcess
#check continuous_drivenPath_joint_at_time
#print axioms continuous_drivenPath_joint_at_time
#check measurable_referenceCompensator_joint
#print axioms measurable_referenceCompensator_joint
#check integrable_referenceCompensator
#print axioms integrable_referenceCompensator
#check integrable_referenceMartingaleProcess
#print axioms integrable_referenceMartingaleProcess
#check referenceMartingaleProcess_sub
#print axioms referenceMartingaleProcess_sub
end
section
open private wienerPath_comap_eval measurable_toWienerPath from ConditionalFiltration
#check stoppedWienerPath
#print axioms stoppedWienerPath
#check futureWienerPath
#print axioms futureWienerPath
#check stoppedWienerField
#print axioms stoppedWienerField
#check futureWienerField
#print axioms futureWienerField
#check measurable_stoppedWienerPath
#print axioms measurable_stoppedWienerPath
#check measurable_futureWienerPath
#print axioms measurable_futureWienerPath
#check measurable_stoppedWienerField
#print axioms measurable_stoppedWienerField
#check measurable_futureWienerField
#print axioms measurable_futureWienerField
#check physicalFiltration
#print axioms physicalFiltration
#check measurable_stoppedWienerField_physical
#print axioms measurable_stoppedWienerField_physical
#check wienerPath_comap_eval
#print axioms wienerPath_comap_eval
#check futureWienerPath_hasLaw
#print axioms futureWienerPath_hasLaw
#check measurable_toWienerPath
#print axioms measurable_toWienerPath
#check indepFun_stopped_futureWienerPath
#print axioms indepFun_stopped_futureWienerPath
#check futureWienerField_hasLaw
#print axioms futureWienerField_hasLaw
#check indepFun_stopped_futureWienerField
#print axioms indepFun_stopped_futureWienerField
#check indep_physical_futureWienerField
#print axioms indep_physical_futureWienerField
#check wienerAngle_add_eq_future
#print axioms wienerAngle_add_eq_future
end
section
#check centered_future_condExp
#print axioms centered_future_condExp
end
section
open private rotate_zero_restart velocity_gauge_change from ConditionalRestart
#check referenceState_causal
#print axioms referenceState_causal
#check referenceState_horizon_consistent
#print axioms referenceState_horizon_consistent
#check restartAngle
#print axioms restartAngle
#check continuous_restartAngle
#print axioms continuous_restartAngle
#check rotate_zero_restart
#print axioms rotate_zero_restart
#check velocity_gauge_change
#print axioms velocity_gauge_change
#check referenceState_restart_on
#print axioms referenceState_restart_on
#check referenceState_restart
#print axioms referenceState_restart
end
section
#check drivenPath_stopped
#print axioms drivenPath_stopped
#check referenceCompensator_stopped
#print axioms referenceCompensator_stopped
#check measurable_drivenPath_from_history
#print axioms measurable_drivenPath_from_history
#check measurable_referenceCompensator_from_history
#print axioms measurable_referenceCompensator_from_history
#check measurable_referenceMartingaleProcess_from_history
#print axioms measurable_referenceMartingaleProcess_from_history
#check stronglyMeasurable_referenceMartingaleProcess_physical
#print axioms stronglyMeasurable_referenceMartingaleProcess_physical
#check stronglyMeasurable_referenceMartingaleProcess_joint
#print axioms stronglyMeasurable_referenceMartingaleProcess_joint
end
section
#check referenceMartingaleProcess_zero_time
#print axioms referenceMartingaleProcess_zero_time
#check referenceMartingaleProcess_zero_horizon
#print axioms referenceMartingaleProcess_zero_horizon
#check referenceCompensatedIncrement_equal_times
#print axioms referenceCompensatedIncrement_equal_times
#check referenceMartingaleProcess_zero_form
#print axioms referenceMartingaleProcess_zero_form
#check referenceMartingaleProcess_energy
#print axioms referenceMartingaleProcess_energy
end
section
#check integral_referenceCompensator
#print axioms integral_referenceCompensator
#check referenceMartingale_centered
#print axioms referenceMartingale_centered
#check measurable_referenceMartingale_joint
#print axioms measurable_referenceMartingale_joint
end
section
open private toField_measurable realField_measurable measurable_rawEval measurable_physicalAngle from ConditionalNatural
#check toField_measurable
#print axioms toField_measurable
#check realField_measurable
#print axioms realField_measurable
#check measurable_rawEval
#print axioms measurable_rawEval
#check measurable_physicalAngle
#print axioms measurable_physicalAngle
#check physicalFiltration_eq_raw_natural
#print axioms physicalFiltration_eq_raw_natural
#check physicalFiltration_eq_natural_wienerAngle
#print axioms physicalFiltration_eq_natural_wienerAngle
end
section
open private closed_interval_primitive from ConditionalPathIncrement
#check drivenPath_restart_window
#print axioms drivenPath_restart_window
#check closed_interval_primitive
#print axioms closed_interval_primitive
#check referenceDynkinIncrement
#print axioms referenceDynkinIncrement
#check referenceDynkinIncrement_eq_sub
#print axioms referenceDynkinIncrement_eq_sub
#check referenceDynkinIncrement_restart
#print axioms referenceDynkinIncrement_restart
end
section
open private setIntegral_sections observable_bound_on_initial_shell from ConditionalSlowLaw
#check setIntegral_sections
#print axioms setIntegral_sections
#check prod_condExp_eq_of_sections
#print axioms prod_condExp_eq_of_sections
#check slowLaw_ae_energy
#print axioms slowLaw_ae_energy
#check slowWienerLaw_ae_energy
#print axioms slowWienerLaw_ae_energy
#check observable_bound_on_initial_shell
#print axioms observable_bound_on_initial_shell
#check referenceMartingaleProcess_shell_bound
#print axioms referenceMartingaleProcess_shell_bound
#check integrable_slow_referenceMartingaleProcess
#print axioms integrable_slow_referenceMartingaleProcess
#check uniformIntegrable_slow_referenceMartingaleProcess
#print axioms uniformIntegrable_slow_referenceMartingaleProcess
end
section
#check referenceWindowFiltration
#print axioms referenceWindowFiltration
#check fixedInitial_conditional_quadratic_dynkin
#print axioms fixedInitial_conditional_quadratic_dynkin
#check fixedInitial_reference_martingale
#print axioms fixedInitial_reference_martingale
end
section
#check jointPhysicalFiltration
#print axioms jointPhysicalFiltration
#check jointReferenceWindowFiltration
#print axioms jointReferenceWindowFiltration
#check slowLaw_reference_martingale
#print axioms slowLaw_reference_martingale
#check slowLaw_conditional_quadratic_dynkin
#print axioms slowLaw_conditional_quadratic_dynkin
end
section
end
#print referenceDynkinIncrement
#print referenceMartingaleProcess
#print physicalFiltration
#print fixedInitial_conditional_quadratic_dynkin
#print fixedInitial_reference_martingale
#print slowLaw_conditional_quadratic_dynkin
#print slowLaw_reference_martingale
end H2Path.Model.ResearchQuestion
