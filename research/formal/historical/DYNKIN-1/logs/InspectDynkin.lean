import BridgeQuestionB
import DynkinIncrements
import DynkinIntegrable
import DynkinRiemann
import DynkinSplit
import DynkinCalibration
import DynkinElasticBudget
import DynkinFourthMoment
import DynkinGaussian
import DynkinIncrementHistory
import DynkinSplitConvergence
import DynkinCellExtension
import DynkinDirectionalTaylor
import DynkinLimit
import DynkinMeshState
import DynkinSpinMoments
import DynkinTelescope
import DynkinTaylorStep
import DynkinWeakStep
import DynkinHomogeneousBudget
import FixedInitialQuadraticDynkin
import DynkinEndpoints

namespace H2Path.Model.ResearchQuestion
section
#check BilinearForm
#print axioms BilinearForm
#check quadraticValue
#print axioms quadraticValue
#check elasticDrift
#print axioms elasticDrift
#check siteRotation
#print axioms siteRotation
#check quadraticGenerator
#print axioms quadraticGenerator
#check FixedInitialQuadraticDynkin
#print axioms FixedInitialQuadraticDynkin
end
section
#check angleAt
#print axioms angleAt
#check wienerAngle_coe_time
#print axioms wienerAngle_coe_time
#check measurable_angleAt
#print axioms measurable_angleAt
#check angleAt_increments
#print axioms angleAt_increments
#check angleAt_increment_hasLaw
#print axioms angleAt_increment_hasLaw
#check wienerAngle_mesh_hasLaw
#print axioms wienerAngle_mesh_hasLaw
end
section
#check boundedForm
#print axioms boundedForm
#check continuous_bilinear_state
#print axioms continuous_bilinear_state
#check continuous_quadraticValue
#print axioms continuous_quadraticValue
#check continuous_elasticDrift
#print axioms continuous_elasticDrift
#check continuous_siteRotation
#print axioms continuous_siteRotation
#check continuous_quadraticGenerator
#print axioms continuous_quadraticGenerator
#check norm_le_of_energy_eq
#print axioms norm_le_of_energy_eq
#check drivenPath
#print axioms drivenPath
#check continuous_drivenPath
#print axioms continuous_drivenPath
#check bound_on_energy_level
#print axioms bound_on_energy_level
#check continuous_drivenPath_at_time
#print axioms continuous_drivenPath_at_time
#check reference_observable_integral
#print axioms reference_observable_integral
#check reference_quadratic_integrable
#print axioms reference_quadratic_integrable
end
section
#check mesh
#print axioms mesh
#check mesh_tendsto_zero
#print axioms mesh_tendsto_zero
#check mesh_end
#print axioms mesh_end
#check mesh_mem
#print axioms mesh_mem
#check left_sum_converges
#print axioms left_sum_converges
end
section
#check elasticOperator
#print axioms elasticOperator
#check gaugeOperator
#print axioms gaugeOperator
#check rotationOperator
#print axioms rotationOperator
#check rotateState_compose
#print axioms rotateState_compose
#check gauge_intertwines_elastic
#print axioms gauge_intertwines_elastic
#check elasticStep
#print axioms elasticStep
#check gaugeStep
#print axioms gaugeStep
#check gaugeStep_hasDerivAt
#print axioms gaugeStep_hasDerivAt
#check elasticStep_hasDerivAt
#print axioms elasticStep_hasDerivAt
#check rotate_elasticStep
#print axioms rotate_elasticStep
#check referenceSplit
#print axioms referenceSplit
#check gaugeSplit
#print axioms gaugeSplit
#check reference_split_gauge_identity
#print axioms reference_split_gauge_identity
#check elasticStep_totalEnergy
#print axioms elasticStep_totalEnergy
#check referenceSplit_totalEnergy
#print axioms referenceSplit_totalEnergy
end
section
#check energyForm
#print axioms energyForm
#check energyForm_symmetric
#print axioms energyForm_symmetric
#check quadraticValue_energyForm
#print axioms quadraticValue_energyForm
#check quadraticGenerator_energyForm
#print axioms quadraticGenerator_energyForm
#check elastic_site_rotation_noncommute
#print axioms elastic_site_rotation_noncommute
end
section
open private siteTurnOperator smooth_rotationPart elastic_lipschitz_on_level from DynkinElasticBudget
#check rotationPart
#print axioms rotationPart
#check siteTurnOperator
#print axioms siteTurnOperator
#check smooth_rotationPart
#print axioms smooth_rotationPart
#check elastic_lipschitz_on_level
#print axioms elastic_lipschitz_on_level
#check quadratic_elastic_derivative
#print axioms quadratic_elastic_derivative
#check quadratic_elastic_budget
#print axioms quadratic_elastic_budget
end
section
open private gaussianReal_third_fourth from DynkinFourthMoment
#check gaussianReal_integral_pow_two
#print axioms gaussianReal_integral_pow_two
#check gaussianReal_third_fourth
#print axioms gaussianReal_third_fourth
#check gaussianReal_integral_pow_three
#print axioms gaussianReal_integral_pow_three
#check gaussianReal_integral_pow_four
#print axioms gaussianReal_integral_pow_four
#check gaussianReal_pow_integrable
#print axioms gaussianReal_pow_integrable
#check gaussian_field_sum_pow_four
#print axioms gaussian_field_sum_pow_four
#check gaussianField_neg_preserving
#print axioms gaussianField_neg_preserving
#check gaussianField_integral_odd
#print axioms gaussianField_integral_odd
#check site_norm_pow_four_le_sum
#print axioms site_norm_pow_four_le_sum
#check gaussian_field_norm4_integrable
#print axioms gaussian_field_norm4_integrable
#check gaussian_field_norm_pow_four_le
#print axioms gaussian_field_norm_pow_four_le
#check gaussian_field_mixed_integrable
#print axioms gaussian_field_mixed_integrable
#check gaussian_field_mixed_second
#print axioms gaussian_field_mixed_second
#check gaussian_field_integral_quadratic
#print axioms gaussian_field_integral_quadratic
end
section
open private coeff_cont coeff_bound int_cos int_sin integral_angle_eval exp_small coeffMean_abs quadratic_sum_expansion rotationGenerator_expansion integrated_quadratic_rotation weighted_sum_error from DynkinGaussian
#check gaussian_rotation_character
#print axioms gaussian_rotation_character
#check angleCoeff
#print axioms angleCoeff
#check coeff_cont
#print axioms coeff_cont
#check coeff_bound
#print axioms coeff_bound
#check int_cos
#print axioms int_cos
#check int_sin
#print axioms int_sin
#check gaussian_angle_coeff
#print axioms gaussian_angle_coeff
#check gaussian_angle_coeff_pair
#print axioms gaussian_angle_coeff_pair
#check angleIncrementLaw
#print axioms angleIncrementLaw
#check integral_angle_eval
#print axioms integral_angle_eval
#check coeffMean
#print axioms coeffMean
#check coeffFirst
#print axioms coeffFirst
#check coeffSecond
#print axioms coeffSecond
#check angleCoeff_mean
#print axioms angleCoeff_mean
#check exp_small
#print axioms exp_small
#check angleCoeff_mean_error
#print axioms angleCoeff_mean_error
#check coeffMean_abs
#print axioms coeffMean_abs
#check angleCoeff_pair_error
#print axioms angleCoeff_pair_error
#check angleVector
#print axioms angleVector
#check physical_rotation_expansion
#print axioms physical_rotation_expansion
#check siteRotation_twice
#print axioms siteRotation_twice
#check quadratic_sum_expansion
#print axioms quadratic_sum_expansion
#check physical_quadratic_rotation_expansion
#print axioms physical_quadratic_rotation_expansion
#check rotationGenerator
#print axioms rotationGenerator
#check rotationBudget
#print axioms rotationBudget
#check rotationGenerator_expansion
#print axioms rotationGenerator_expansion
#check integrated_quadratic_rotation
#print axioms integrated_quadratic_rotation
#check weighted_sum_error
#print axioms weighted_sum_error
#check quadratic_gaussian_rotation_step
#print axioms quadratic_gaussian_rotation_step
#check continuous_rotationBudget
#print axioms continuous_rotationBudget
end
section
#check angleHistory
#print axioms angleHistory
#check newAngleField
#print axioms newAngleField
#check measurable_angleHistory
#print axioms measurable_angleHistory
#check measurable_newAngleField
#print axioms measurable_newAngleField
#check wienerAngle_increment_history_law
#print axioms wienerAngle_increment_history_law
#check integral_wienerAngle_increment_history
#print axioms integral_wienerAngle_increment_history
end
section
open private gronwall_join gauge_cell_estimate velocity_modulus grid_gauge_bound rotate_dist_le from DynkinSplitConvergence
#check gronwall_join
#print axioms gronwall_join
#check gauge_cell_estimate
#print axioms gauge_cell_estimate
#check velocity_modulus
#print axioms velocity_modulus
#check grid_gauge_bound
#print axioms grid_gauge_bound
#check rotate_dist_le
#print axioms rotate_dist_le
#check reference_split_converges
#print axioms reference_split_converges
end
section
#check splitOnCell
#print axioms splitOnCell
#check splitOnCell_continuous
#print axioms splitOnCell_continuous
#check splitOnCell_left
#print axioms splitOnCell_left
#check splitOnCell_right
#print axioms splitOnCell_right
#check reference_split_cell_converges
#print axioms reference_split_cell_converges
end
section
open private directionalSpin_norm directionPath_norm spinPower_bound spinPair_hasDerivAt directionPath_derivatives fourth_bound taylor_three_bound directionalSpin_neg continuous_spinPower bound_by_four from DynkinDirectionalTaylor
#check directionalSpin
#print axioms directionalSpin
#check directionPath
#print axioms directionPath
#check directionPath_zero
#print axioms directionPath_zero
#check directionPath_hasDerivAt
#print axioms directionPath_hasDerivAt
#check directionalSpin_norm
#print axioms directionalSpin_norm
#check directionPath_norm
#print axioms directionPath_norm
#check spinPower
#print axioms spinPower
#check spinPower_bound
#print axioms spinPower_bound
#check spinPair
#print axioms spinPair
#check spinPair_hasDerivAt
#print axioms spinPair_hasDerivAt
#check spinTaylorOne
#print axioms spinTaylorOne
#check spinTaylorTwo
#print axioms spinTaylorTwo
#check spinTaylorThree
#print axioms spinTaylorThree
#check spinTaylorFour
#print axioms spinTaylorFour
#check directionPath_derivatives
#print axioms directionPath_derivatives
#check spinPair_bound
#print axioms spinPair_bound
#check fourth_bound
#print axioms fourth_bound
#check taylor_three_bound
#print axioms taylor_three_bound
#check physical_quadratic_taylor_three
#print axioms physical_quadratic_taylor_three
#check directionalSpin_sum
#print axioms directionalSpin_sum
#check spinTaylorTwo_eq_sum
#print axioms spinTaylorTwo_eq_sum
#check directionalSpin_neg
#print axioms directionalSpin_neg
#check spinTaylorOne_neg
#print axioms spinTaylorOne_neg
#check spinTaylorThree_neg
#print axioms spinTaylorThree_neg
#check continuous_spinPower
#print axioms continuous_spinPower
#check continuous_spinPair
#print axioms continuous_spinPair
#check continuous_spinTaylorOne
#print axioms continuous_spinTaylorOne
#check continuous_spinTaylorTwo
#print axioms continuous_spinTaylorTwo
#check continuous_spinTaylorThree
#print axioms continuous_spinTaylorThree
#check bound_by_four
#print axioms bound_by_four
#check spinTaylorOne_growth
#print axioms spinTaylorOne_growth
#check spinTaylorThree_growth
#print axioms spinTaylorThree_growth
end
section
open private meshDifference meshDifference_bound from DynkinLimit
#check splitAt
#print axioms splitAt
#check continuous_splitAt
#print axioms continuous_splitAt
#check uniform_mesh_observable
#print axioms uniform_mesh_observable
#check split_endpoint_integral_limit
#print axioms split_endpoint_integral_limit
#check meshDifference
#print axioms meshDifference
#check meshDifference_bound
#print axioms meshDifference_bound
#check split_drift_integral_limit
#print axioms split_drift_integral_limit
end
section
#check physicalMeshStep
#print axioms physicalMeshStep
#check continuous_physicalMeshStep
#print axioms continuous_physicalMeshStep
#check physicalMeshStep_energy
#print axioms physicalMeshStep_energy
#check sampledSplit
#print axioms sampledSplit
#check continuous_sampledSplit
#print axioms continuous_sampledSplit
#check sampledSplit_energy
#print axioms sampledSplit_energy
#check sampledSplit_eq_referenceSplit
#print axioms sampledSplit_eq_referenceSplit
#check randomSplit
#print axioms randomSplit
#check history_to_randomSplit
#print axioms history_to_randomSplit
#check measurable_randomSplit
#print axioms measurable_randomSplit
#check randomSplit_succ
#print axioms randomSplit_succ
end
section
open private integrable_of_angle_growth from DynkinSpinMoments
#check integrable_of_angle_growth
#print axioms integrable_of_angle_growth
#check spinTaylorOne_integrable
#print axioms spinTaylorOne_integrable
#check spinTaylorThree_integrable
#print axioms spinTaylorThree_integrable
#check spinTaylorTwo_integrable
#print axioms spinTaylorTwo_integrable
#check integral_spinTaylorOne
#print axioms integral_spinTaylorOne
#check integral_spinTaylorThree
#print axioms integral_spinTaylorThree
#check integral_spinTaylorTwo
#print axioms integral_spinTaylorTwo
end
section
#check expected_split_step_bound
#print axioms expected_split_step_bound
#check quadratic_split_telescope
#print axioms quadratic_split_telescope
end
section
#check taylorRotationBudget
#print axioms taylorRotationBudget
#check continuous_taylorRotationBudget
#print axioms continuous_taylorRotationBudget
#check quadratic_gaussian_rotation_taylor_step
#print axioms quadratic_gaussian_rotation_taylor_step
end
section
#check quadratic_elastic_rotation_step
#print axioms quadratic_elastic_rotation_step
end
section
open private quadraticValue_smul quadraticGenerator_smul stepDefect stepDefect_smul unitMomentum unitMomentum_energy from DynkinHomogeneousBudget
#check quadraticValue_smul
#print axioms quadraticValue_smul
#check quadraticGenerator_smul
#print axioms quadraticGenerator_smul
#check stepDefect
#print axioms stepDefect
#check stepDefect_smul
#print axioms stepDefect_smul
#check unitMomentum
#print axioms unitMomentum
#check unitMomentum_energy
#print axioms unitMomentum_energy
#check quadratic_elastic_rotation_homogeneous
#print axioms quadratic_elastic_rotation_homogeneous
end
section
#check reference_dynkin_expectation
#print axioms reference_dynkin_expectation
#check fixedInitialQuadraticDynkin_proved
#print axioms fixedInitialQuadraticDynkin_proved
end
section
#check zero_form_pair
#print axioms zero_form_pair
#check initial_time_identity
#print axioms initial_time_identity
#check zero_horizon_identity
#print axioms zero_horizon_identity
end
#print FixedInitialQuadraticDynkin
#check (fixedInitialQuadraticDynkin_proved : FixedInitialQuadraticDynkin)
example : FixedInitialQuadraticDynkin := fixedInitialQuadraticDynkin_proved
run_cmd do
  let ci ← Lean.getConstInfo ``fixedInitialQuadraticDynkin_proved
  unless ci.type == Lean.mkConst ``FixedInitialQuadraticDynkin do
    throwError "unexpected final theorem type"
#print fixedInitialQuadraticDynkin_proved
end H2Path.Model.ResearchQuestion
