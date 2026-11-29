import MeanCorrelations

noncomputable section
namespace H2Path.Model.ResearchQuestion
open private osc_all_rotations_twice from OscCurrent

def meanCrossFlux {n} (x : State n) (i k : Site n) : ℝ :=
  -(∑ d : Fin 2, (x.2 i d*oscBond x k d + x.2 k d*oscBond x i d))/2

theorem meanVirialLocal_generator {n} (ω : ℝ) (i k : Site n) (x : State n) :
    quadraticGenerator ω (meanVirialLocal i k) x =
      ∑ d : Fin 2, (x.2 i d*x.2 k d +
        (elasticForce ω x.1 i d*x.1 k d + x.1 i d*elasticForce ω x.1 k d)/2) := by
  have zero (j : Site n) : meanVirialLocal i k (siteRotation j x) (siteRotation j x) = 0 := by
    simp [meanVirialLocal,meanProd_apply,meanP,meanQ,siteRotation,Fin.sum_univ_two]
  simp only [quadraticGenerator,zero,zero_add,←map_sum,osc_all_rotations_twice]
  simp [meanVirialLocal,meanProd_apply,meanP,meanQ,elasticDrift,Fin.sum_univ_two]; ring

/-- For distinct sites the Brownian generator damps p_i·p_k at rate 1/2.
The factor 1/2 in the polarized local energy leaves the coefficient 1/4. -/
theorem meanCrossEnergyLocal_generator {n} (ω : ℝ) (i k : Site n) (hk : k ≠ i) (x : State n) :
    quadraticGenerator ω (meanCrossEnergyLocal ω i k) x =
      meanCrossFlux x (prev i) (prev k) - meanCrossFlux x i k -
      (1/4:ℝ)*(∑ d : Fin 2, x.2 i d*x.2 k d) := by
  have zero (j : Site n) : meanCrossEnergyLocal ω i k (siteRotation j x) (siteRotation j x) = 0 := by
    by_cases h : j=i
    · subst j
      simp [meanCrossEnergyLocal,meanProd_apply,meanP,meanQ,siteRotation,Fin.sum_univ_two,hk]
    · simp [meanCrossEnergyLocal,meanProd_apply,meanP,meanQ,siteRotation,Fin.sum_univ_two,Ne.symm h]
  simp only [quadraticGenerator,zero,zero_add,←map_sum,osc_all_rotations_twice]
  simp [meanCrossEnergyLocal,meanProd_apply,meanP,meanQ,meanCrossFlux,oscBond,elasticDrift,elasticForce,
    Fin.sum_univ_two,next_prev]; ring

end H2Path.Model.ResearchQuestion
