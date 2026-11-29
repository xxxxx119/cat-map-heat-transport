import MeanResponse

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

-- Independent expansion onto the Wiener integral on the original physical trajectory,
-- the original shell, and the explicit continuum multiplier.
example {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ε : ℕ → ℝ, 0 < ε n → ∀ z : State n, totalEnergy ω z = size n →
      ∀ t ∈ Icc 0 T,
      |(∫ b, observe ω (physicalReference ω ε T hT n ((z,0,0),b) t) (trigTest j)
          ∂siteWienerLaw n) - Real.exp (-(2 * diffusion ω * (waveNumber j)^2 * t)) *
        observe ω z (trigTest j)| ≤ δ := conditionalHeatMode_uniform hω hT j hδ

example {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ReferenceHydroInputs ω laws T hT ε where
  meanResponse := referenceHydro_meanResponse_proved hω ε he hT
  variance := referenceHydro_variance_proved hω hl ε he hT
  oscillation := referenceHydro_oscillation_proved hω hl ε he hT

example : ReferenceHydroTheorem := referenceHydroTheorem_proved
example : oneSiteSkeletonApprox → OriginalSupply := originalSupply_of_skeleton
example : oneSiteSkeletonApprox → catDynamicLLNTarget := cat_lln_of_skeleton

example (hA : oneSiteSkeletonApprox) : catDynamicLLNTarget := by
  fail_if_success exact cat_lln_of_skeleton
  exact cat_lln_of_skeleton hA

example {n : ℕ} (ω : ℝ) (j : ℕ) (z : State n) :
    heatModeValue ω j 0 0 z = heatMultiplier ω 0 j * observe ω z (trigTest j) := by
  simp [heatMultiplier,heatModeValue_terminal]

end H2Path.Model.ResearchQuestion
