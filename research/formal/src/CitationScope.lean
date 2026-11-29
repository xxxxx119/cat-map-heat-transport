import BridgeQuestionA
import H2Analysis.Strong
import MeanResponse
import ZaitsevMomentExample

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace H2Path.Model

-- Expand the requested horizon, both original marginals, and the squared cost independently.
example : oneSiteSkeletonApprox ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ μ : ProbabilityMeasure (Plane × WienerGrid L),
      (μ : Measure (Plane × WienerGrid L)).fst = Measure.pi (fun _ : Fin 2 => coordinateHaar) ∧
      (μ : Measure (Plane × WienerGrid L)).snd = (wienerLaw : Measure WienerPath).map (wienerGrid L) ∧
      (∫⁻ x, skeletonSquared L x ∂(μ : Measure (Plane × WienerGrid L))) ≤
        ENNReal.ofReal (C*(1+Real.log (2+(L:ℝ)))^4) := Iff.rfl

-- Signatures distinguish the external theorem's specification from the downstream implication.
#print H2Path.ResearchQuestion.sakhanenkoFiniteExponentialCoupling
#check @H2Path.ResearchQuestion.zaitsev_second_moment
#print axioms H2Path.ResearchQuestion.zaitsev_second_moment
#print oneSiteSkeletonApprox
#print skeletonSquared
#print wienerGridLaw
#check @haar_orbit_product
#check @lift_observed_coupling
#check @H2Path.finite_memory_log_assembly
#check oneSiteStrongApprox_iff_skeleton
#check ResearchQuestion.cat_lln_of_skeleton
#print axioms H2Path.finite_memory_log_assembly
#print axioms haar_orbit_product
#print axioms lift_observed_coupling
#print axioms ResearchQuestion.cat_lln_of_skeleton

example : oneSiteSkeletonApprox → catDynamicLLNTarget := ResearchQuestion.cat_lln_of_skeleton

end H2Path.Model
