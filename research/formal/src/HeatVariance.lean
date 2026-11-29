import HeatVarianceConversion
import HeatModeCost

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

/-- Quantitative bound in the exact ENNReal conditional variance of ReferenceFixed. -/
theorem heatMode_averaged_conditionalVariance {ω K : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hK : dualFourthBound ω laws K) (hK0 : 0 ≤ K) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j n : ℕ) :
    (∫⁻ z, conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z ∂slowLaw laws n)
      ≤ ENNReal.ofReal (6*K/size n) := by
  rw [heat_average_variance_eq_joint hl ε hT ht j n]
  exact ENNReal.ofReal_le_ofReal (heatMode_diffusive_cost hω hl hK hK0 ε he hT ht j n)

/-- The original variance field of ReferenceHydroInputs under only the model's
legal initial law. Its fourth-moment witness is obtained internally. -/
theorem referenceHydro_variance_proved {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, Tendsto (fun n =>
      ∫⁻ z, conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z ∂slowLaw laws n) atTop (𝓝 0) := by
  obtain ⟨K,hK0,hK⟩ := legalInitial_dualFourthBound hl
  intro j _ t ht
  exact heat_variance_limit_of_bound (K:=K)
    (heatMode_averaged_conditionalVariance hω hl hK hK0 ε he hT ⟨ht.1.le,ht.2⟩ j)

end H2Path.Model.ResearchQuestion
