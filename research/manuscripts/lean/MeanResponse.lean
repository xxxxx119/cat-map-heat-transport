import MeanVolterra
import MeanGreenReplacement
import Oscillation

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

/-- Deterministic backward evolution of a heat mode converges uniformly on the
whole original shell and on the closed interval of macroscopic times. -/
theorem backwardHeatMode_uniform {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      ∀ t ∈ Icc 0 T, |heatModeValue ω j ((size n)^2*t) 0 z -
        heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ := by
  have h := meanResponse_uniform_of_integrated_replacement hω (fun _ => 1) (fun _ => zero_lt_one) hT j
    (fun _ hη => (meanReplacement_uniform hω hT j hη).mono fun _ hn => hn 1 zero_lt_one) δ hδ
  filter_upwards [h] with n hn
  intro z hz t ht
  simpa only [heatMode_conditionalMean hω (fun _ => 1) zero_lt_one hT ht j z] using hn z hz t ht

/-- A single size threshold works for every positive scale, time and initial state. -/
theorem conditionalHeatMode_uniform {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ (ε : ℕ → ℝ), 0 < ε n →
      ∀ z : State n, totalEnergy ω z = size n → ∀ t ∈ Icc 0 T,
      |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
        heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ := by
  filter_upwards [backwardHeatMode_uniform hω hT j hδ] with n hn
  intro ε he z hz t ht
  rw [heatMode_conditionalMean hω ε he hT ht j z]
  exact hn z hz t ht

theorem referenceHydro_meanResponse_proved {ω : ℝ} (hω : 0 < ω)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ z : State n, totalEnergy ω z = size n →
      |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
        heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ := by
  intro j _ t ht δ hδ
  filter_upwards [conditionalHeatMode_uniform hω hT j hδ] with n hn
  exact fun z hz => hn ε (he n) z hz t ⟨ht.1.le,ht.2⟩

theorem referenceHydroInputs_proved {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ReferenceHydroInputs ω laws T hT ε :=
  referenceHydroInputs_of_meanResponse hω hl ε he hT (referenceHydro_meanResponse_proved hω ε he hT)

theorem referenceHydroTheorem_proved : ReferenceHydroTheorem := by
  intro ω hω laws ρ hl α hα T hT ε he
  exact referenceHydroInputs_proved hω hl ε (fun n => (he n).1) hT.le

theorem originalSupply_of_skeleton (hA : oneSiteSkeletonApprox) : OriginalSupply :=
  original_supply_of_skeleton_and_reference hA referenceHydroTheorem_proved

theorem cat_lln_of_skeleton (hA : oneSiteSkeletonApprox) : catDynamicLLNTarget :=
  cat_dynamic_lln_conditional (originalSupply_of_skeleton hA)

end H2Path.Model.ResearchQuestion
