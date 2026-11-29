import H2Analysis.FinalSupply
import H2Analysis.ActualSolution
import H2Analysis.Strong
import H2Analysis.Response
import Mathlib.Probability.Kernel.CondDistrib

open H2Path.Model

#print oneSiteSkeletonApprox
#print ReferenceHydroTheorem
#print ReferenceHydroInputs
#print OriginalSupply
#print catDynamicLLNTarget
#check ReferenceHydroInputs.meanResponse
#check ReferenceHydroInputs.variance
#check ReferenceHydroInputs.oscillation
#check (original_supply_of_skeleton_and_reference :
  oneSiteSkeletonApprox → ReferenceHydroTheorem → OriginalSupply)
#check (cat_lln_of_skeleton_and_reference :
  oneSiteSkeletonApprox → ReferenceHydroTheorem → catDynamicLLNTarget)
#check H2Path.Model.lift_observed_coupling
#check H2Path.Model.wienerGridLaw_isGaussian
#check H2Path.Model.oneSiteStrongApprox_iff_skeleton
#check H2Path.finite_memory_log_assembly
#check ProbabilityTheory.compProd_map_condDistrib
#check MeasureTheory.Measure.condKernel
#check MeasureTheory.Measure.disintegrate
#check ProbabilityTheory.IsPreBrownianReal.indepFun_shift
#check ProbabilityTheory.IsPreBrownianReal.hasIndepIncrements
#check ProbabilityTheory.IsBrownianReal.smul
#check ProbabilityTheory.charFun_gaussianReal
#check H2Path.Model.scaled_wiener_isBrownian
#check H2Path.Model.referenceState_totalEnergy
#check H2Path.Model.referenceCurveLinear
#check H2Path.Model.referenceCurve_dual_second_moment
#check H2Path.Model.conditionalReferenceVariance_ofReal
#check H2Path.Model.exists_linearEval
#check H2Path.green_transport_coefficient
#print axioms H2Path.Model.catState_unique_measurable_solution
#print axioms H2Path.Model.physicalJoint_slow_wiener
#print axioms H2Path.Model.physical_comparison_from_strong_approx
#print axioms H2Path.Model.lift_observed_coupling
#print axioms H2Path.Model.oneSiteStrongApprox_iff_skeleton
#print axioms H2Path.Model.scaled_wiener_isBrownian
#print axioms H2Path.Model.referenceState_totalEnergy
#print axioms H2Path.Model.referenceCurve_dual_second_moment
#print axioms H2Path.Model.original_supply_of_skeleton_and_reference
#print axioms H2Path.Model.cat_lln_of_skeleton_and_reference
