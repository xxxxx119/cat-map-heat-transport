import HeatCoordinates
import HeatDiffusiveClock
import HeatDissipation
import HeatExpansionAlgebra
import HeatFourthMoment
import HeatMeanContinuity
import HeatReferenceClock
import HeatWeightedMean
import HeatExpansion
import HeatGeneratorBridge
import HeatRankFour
import HeatReverse
import HeatTest
import HeatVarianceConversion
import HeatWeightedCost
import HeatBackwardExpansion
import HeatCoordinateMoment
import HeatWeightedMartingale
import HeatWeightedSlowCost
import HeatBracket
import HeatModeCenter
import HeatIntegratedBracket
import HeatModeProcess
import HeatModeCost
import HeatVariance
import ExpectedHeatCost

namespace H2Path.Model.ResearchQuestion
section
open private heatElasticMap heatTurnMap heat_next_eq from HeatCoordinates
#check HeatIndex
#print axioms HeatIndex
#check heatCoords
#print axioms heatCoords
#check heatCoordinates_energyAt
#print axioms heatCoordinates_energyAt
#check heatEnergyForm
#print axioms heatEnergyForm
#check heatEnergyForm_apply
#print axioms heatEnergyForm_apply
#check heatEnergyForm_symmetric
#print axioms heatEnergyForm_symmetric
#check heatElasticMap
#print axioms heatElasticMap
#check heatHamiltonian
#print axioms heatHamiltonian
#check heatTurnMap
#print axioms heatTurnMap
#check heatSiteMatrix
#print axioms heatSiteMatrix
#check heatSiteMatrix_apply
#print axioms heatSiteMatrix_apply
#check heatSiteMatrix_skew
#print axioms heatSiteMatrix_skew
#check heat_next_eq
#print axioms heat_next_eq
#check heatHamiltonian_skew
#print axioms heatHamiltonian_skew
#check heatCoords_elasticDrift
#print axioms heatCoords_elasticDrift
#check heatCoords_siteRotation
#print axioms heatCoords_siteRotation
end
section
#check heatClock
#print axioms heatClock
#check heatClock_mono
#print axioms heatClock_mono
#check diffusiveHeatFiltration
#print axioms diffusiveHeatFiltration
#check martingale_heatClock
#print axioms martingale_heatClock
end
section
open private bracketLinear bracket_transpose hs_comm_heat heatPairing heatGenerator_pairing heat_hs_derivAt from HeatDissipation
#check heatMatrixGenerator
#print axioms heatMatrixGenerator
#check bracketLinear
#print axioms bracketLinear
#check heatGeneratorOperator
#print axioms heatGeneratorOperator
#check heatGeneratorOperator_apply
#print axioms heatGeneratorOperator_apply
#check heatBackward
#print axioms heatBackward
#check heatBackward_zero
#print axioms heatBackward_zero
#check heatBackward_hasDerivAt
#print axioms heatBackward_hasDerivAt
#check bracket_transpose
#print axioms bracket_transpose
#check heatBackward_symmetric
#print axioms heatBackward_symmetric
#check heat_hs_entries
#print axioms heat_hs_entries
#check heat_hs_nonneg
#print axioms heat_hs_nonneg
#check hs_comm_heat
#print axioms hs_comm_heat
#check heatPairing
#print axioms heatPairing
#check heatGenerator_pairing
#print axioms heatGenerator_pairing
#check heat_hs_derivAt
#print axioms heat_hs_derivAt
#check heatBackward_dissipation
#print axioms heatBackward_dissipation
end
section
#check heatFormSum_apply
#print axioms heatFormSum_apply
#check heatFormSum_value
#print axioms heatFormSum_value
#check heatFormSum_generator
#print axioms heatFormSum_generator
#check heatFormSum_bracket
#print axioms heatFormSum_bracket
end
section
#check dualFourthBound
#print axioms dualFourthBound
#check legalInitial_dualFourthBound
#print axioms legalInitial_dualFourthBound
#check physicalReferenceLinear
#print axioms physicalReferenceLinear
#check physicalReference_linear_fourth
#print axioms physicalReference_linear_fourth
#check drivenPath_linear_fourth
#print axioms drivenPath_linear_fourth
#check drivenPath_mixed_probe
#print axioms drivenPath_mixed_probe
end
section
#check continuousOn_slow_driven_mean
#print axioms continuousOn_slow_driven_mean
end
section
#check heat_reference_horizon
#print axioms heat_reference_horizon
end
section
open private hasDerivAt_of_window_primitive from HeatWeightedMean
#check hasDerivAt_of_window_primitive
#print axioms hasDerivAt_of_window_primitive
#check finite_weighted_primitive
#print axioms finite_weighted_primitive
#check weightedHeatValue
#print axioms weightedHeatValue
#check weightedHeatBracket
#print axioms weightedHeatBracket
#check heat_mean_finset
#print axioms heat_mean_finset
#check heat_weighted_dynkin
#print axioms heat_weighted_dynkin
end
section
#check HeatPair
#print axioms HeatPair
#check heatPairForm
#print axioms heatPairForm
#check heatPairForm_symmetric
#print axioms heatPairForm_symmetric
#check heatPair_reconstruct
#print axioms heatPair_reconstruct
#check heatPair_diagonal_value
#print axioms heatPair_diagonal_value
end
section
open private bracket_pullback heatMatrixValueLinear from HeatGeneratorBridge
#check bracket_pullback
#print axioms bracket_pullback
#check heatEnergyForm_rotation
#print axioms heatEnergyForm_rotation
#check heatMatrixValueLinear
#print axioms heatMatrixValueLinear
#check heatGenerator_pullback
#print axioms heatGenerator_pullback
end
section
open private row_column_split outsideColumn from HeatRankFour
#check row_column_split
#print axioms row_column_split
#check outsideColumn
#print axioms outsideColumn
#check two_row_column_fourth_bound
#print axioms two_row_column_fourth_bound
#check site_commutator_support
#print axioms site_commutator_support
#check physical_strip_matrix_fourth
#print axioms physical_strip_matrix_fourth
end
section
#check heat_reverse_setIntegral
#print axioms heat_reverse_setIntegral
#check heatBackward_reverse_dissipation
#print axioms heatBackward_reverse_dissipation
#check heatBackward_reverse_budget
#print axioms heatBackward_reverse_budget
end
section
#check terminalHeatMatrix
#print axioms terminalHeatMatrix
#check terminalHeatMatrix_symmetric
#print axioms terminalHeatMatrix_symmetric
#check terminalHeatMatrix_value
#print axioms terminalHeatMatrix_value
#check terminalHeatMatrix_hs_bound
#print axioms terminalHeatMatrix_hs_bound
end
section
#check heat_average_variance_eq_joint
#print axioms heat_average_variance_eq_joint
#check heat_variance_limit_of_bound
#print axioms heat_variance_limit_of_bound
end
section
open private pair_square_cancel from HeatWeightedCost
#check continuous_weightedHeatValue
#print axioms continuous_weightedHeatValue
#check weightedHeatValue_sq
#print axioms weightedHeatValue_sq
#check weightedHeatBracket_prod
#print axioms weightedHeatBracket_prod
#check pair_square_cancel
#print axioms pair_square_cancel
#check heat_first_mean
#print axioms heat_first_mean
#check heat_second_mean
#print axioms heat_second_mean
#check heat_fixed_cost
#print axioms heat_fixed_cost
end
section
#check heatRemaining
#print axioms heatRemaining
#check heatCoeff
#print axioms heatCoeff
#check heatCoeffPrime
#print axioms heatCoeffPrime
#check heatCoeff_derivative
#print axioms heatCoeff_derivative
#check heatRemaining_symmetric
#print axioms heatRemaining_symmetric
#check heatCoeff_value
#print axioms heatCoeff_value
#check heatCoeff_bracket
#print axioms heatCoeff_bracket
#check heatCoeff_cancel
#print axioms heatCoeff_cancel
end
section
#check heatCoords_squared_norm
#print axioms heatCoords_squared_norm
#check heat_site_commutator_fourth
#print axioms heat_site_commutator_fourth
#check continuousOn_heat_bracket_mean
#print axioms continuousOn_heat_bracket_mean
end
section
#check heat_fixed_martingale
#print axioms heat_fixed_martingale
#check heat_slow_martingale
#print axioms heat_slow_martingale
end
section
#check slow_energy_window_fubini
#print axioms slow_energy_window_fubini
#check heat_slow_cost
#print axioms heat_slow_cost
end
section
#check heat_bracket_expectation_le
#print axioms heat_bracket_expectation_le
end
section
#check heatModeValue
#print axioms heatModeValue
#check heatModeValue_terminal
#print axioms heatModeValue_terminal
#check heatMode_conditionalMean
#print axioms heatMode_conditionalMean
end
section
#check heat_integrated_bracket_le
#print axioms heat_integrated_bracket_le
end
section
#check heatModeProcess
#print axioms heatModeProcess
#check heatMode_martingale
#print axioms heatMode_martingale
#check heatModeProcess_zero
#print axioms heatModeProcess_zero
#check heatModeProcess_terminal
#print axioms heatModeProcess_terminal
end
section
#check heatMode_cost_eq
#print axioms heatMode_cost_eq
#check heatMode_diffusive_cost
#print axioms heatMode_diffusive_cost
#check heatMode_increment_cost
#print axioms heatMode_increment_cost
#check heatMode_cost_of_legalInitial
#print axioms heatMode_cost_of_legalInitial
end
section
#check heatMode_averaged_conditionalVariance
#print axioms heatMode_averaged_conditionalVariance
#check referenceHydro_variance_proved
#print axioms referenceHydro_variance_proved
end
section
end
#print dualFourthBound
#print terminalHeatMatrix
#print heatBackward
#print heatMode_martingale
#print heatMode_diffusive_cost
end H2Path.Model.ResearchQuestion
