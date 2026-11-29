import ProductConditionalWindow
import ProductLimit
import ProductObservable
import ProductSquareCross
import ProductSquarePrimitive
import QuarticRotationTaylor
import ProductCalibration
import ProductConditionalTransfer
import ProductElastic
import QuarticRotation
import ProductConditionalSquareKernel
import ProductFixed
import ProductConditionalFormula
import ProductSquareMean
import ProductConditionalSquare
import ProductOriginalMean
import ExpectedProductSquare

namespace H2Path.Model.ResearchQuestion
section
open private continuous_joint_window_path from ProductConditionalWindow
#check pathWindowIntegral
#print axioms pathWindowIntegral
#check continuous_joint_window_path
#print axioms continuous_joint_window_path
#check measurable_pathWindowIntegral_joint
#print axioms measurable_pathWindowIntegral_joint
#check pathWindowIntegral_norm_bound
#print axioms pathWindowIntegral_norm_bound
#check integrable_pathWindowIntegral
#print axioms integrable_pathWindowIntegral
#check continuousObservable_shell_bound
#print axioms continuousObservable_shell_bound
#check integrable_slow_pathWindowIntegral
#print axioms integrable_slow_pathWindowIntegral
#check integrable_slow_stateObservable
#print axioms integrable_slow_stateObservable
#check integral_pathWindowIntegral
#print axioms integral_pathWindowIntegral
#check pathWindowIntegral_restart
#print axioms pathWindowIntegral_restart
#check condExp_restart_cost
#print axioms condExp_restart_cost
end
section
open private mesh_telescope from ProductLimit
#check mesh_telescope
#print axioms mesh_telescope
#check reference_expectation_of_mesh_step
#print axioms reference_expectation_of_mesh_step
end
section
#check productValue
#print axioms productValue
#check quadraticBracket
#print axioms quadraticBracket
#check productRotation
#print axioms productRotation
#check productGenerator
#print axioms productGenerator
#check continuous_productValue
#print axioms continuous_productValue
#check continuous_quadraticBracket
#print axioms continuous_quadraticBracket
#check continuous_productGenerator
#print axioms continuous_productGenerator
#check quadraticBracket_self
#print axioms quadraticBracket_self
#check quadraticBracket_self_nonneg
#print axioms quadraticBracket_self_nonneg
end
section
#check fixed_referenceMartingaleProcess_bound
#print axioms fixed_referenceMartingaleProcess_bound
#check square_cross_centered
#print axioms square_cross_centered
end
section
#check square_primitive_integral
#print axioms square_primitive_integral
#check square_compensation_identity
#print axioms square_compensation_identity
end
section
open private jet_deriv jet_bound product_jet_deriv from QuarticRotationTaylor
#check quadraticSpinJet
#print axioms quadraticSpinJet
#check jet_deriv
#print axioms jet_deriv
#check jet_bound
#print axioms jet_bound
#check productSpinJet
#print axioms productSpinJet
#check product_jet_deriv
#print axioms product_jet_deriv
#check productTaylorBudget
#print axioms productTaylorBudget
#check quartic_rotation_taylor_three
#print axioms quartic_rotation_taylor_three
end
section
open private componentForm from ProductCalibration
#check quadraticBracket_energy_left
#print axioms quadraticBracket_energy_left
#check componentForm
#print axioms componentForm
#check kinetic_coordinate_bracket
#print axioms kinetic_coordinate_bracket
end
section
#check observableDynkinIncrement
#print axioms observableDynkinIncrement
#check measurable_observableDynkinIncrement_joint
#print axioms measurable_observableDynkinIncrement_joint
#check integrable_observableDynkinIncrement
#print axioms integrable_observableDynkinIncrement
#check integrable_slow_observableDynkinIncrement
#print axioms integrable_slow_observableDynkinIncrement
#check observableDynkinIncrement_centered
#print axioms observableDynkinIncrement_centered
#check observableDynkinIncrement_restart
#print axioms observableDynkinIncrement_restart
#check conditional_observableDynkinIncrement
#print axioms conditional_observableDynkinIncrement
end
section
open private smooth_value smooth_bracket smooth_productElastic smooth_productRotation from ProductElastic
#check productElastic
#print axioms productElastic
#check productGenerator_decompose
#print axioms productGenerator_decompose
#check smooth_value
#print axioms smooth_value
#check smooth_bracket
#print axioms smooth_bracket
#check smooth_productElastic
#print axioms smooth_productElastic
#check smooth_productRotation
#print axioms smooth_productRotation
#check product_elastic_budget
#print axioms product_elastic_budget
end
section
open private spinOne_sum spinOne_prod_sum productRotation_even_error productRotation_half_second from QuarticRotation
#check spinOne_sum
#print axioms spinOne_sum
#check spinOne_prod_sum
#print axioms spinOne_prod_sum
#check gaussian_spin_product
#print axioms gaussian_spin_product
#check productRotation_even_error
#print axioms productRotation_even_error
#check productRotation_half_second
#print axioms productRotation_half_second
#check product_gaussian_rotation_step
#print axioms product_gaussian_rotation_step
end
section
#check referenceSquareIncrement
#print axioms referenceSquareIncrement
#check measurable_referenceSquareIncrement_joint
#print axioms measurable_referenceSquareIncrement_joint
#check referenceSquareIncrement_bound
#print axioms referenceSquareIncrement_bound
#check integrable_referenceSquareIncrement
#print axioms integrable_referenceSquareIncrement
#check integrable_slow_referenceSquareIncrement
#print axioms integrable_slow_referenceSquareIncrement
#check square_condExp_of_centered
#print axioms square_condExp_of_centered
#check equal_condExp_of_sub_zero
#print axioms equal_condExp_of_sub_zero
end
section
#check product_elastic_rotation_step
#print axioms product_elastic_rotation_step
#check fixedInitial_product_expectation
#print axioms fixedInitial_product_expectation
end
section
#check fixedInitial_conditional_product_dynkin
#print axioms fixedInitial_conditional_product_dynkin
#check slowLaw_conditional_product_dynkin
#print axioms slowLaw_conditional_product_dynkin
end
section
#check referenceSquare_centered
#print axioms referenceSquare_centered
end
section
#check fixedInitial_conditional_square_increment
#print axioms fixedInitial_conditional_square_increment
#check slowLaw_conditional_square_increment
#print axioms slowLaw_conditional_square_increment
end
section
#check slowLaw_product_expectation
#print axioms slowLaw_product_expectation
end
section
end
#print productValue
#print productGenerator
#print quadraticBracket
#print referenceMartingaleProcess
#print fixedInitial_product_expectation
#print slowLaw_product_expectation
#print fixedInitial_conditional_product_dynkin
#print slowLaw_conditional_product_dynkin
#print fixedInitial_conditional_square_increment
#print slowLaw_conditional_square_increment
end H2Path.Model.ResearchQuestion
