import OscBoundary
import OscCalibration

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace H2Path.Model.ResearchQuestion

-- Expand the event and the observation on the original fixed-horizon physical trajectory.
example {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, 2 ≤ j → ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, ((slowLaw laws n).prod (siteWienerLaw n))
        {p : State n × WienerField n | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, dist s t < h ∧
          r < |observe ω (physicalReference ω ε T hT n ((p.1,0,0),p.2) s) (trigTest j) -
               observe ω (physicalReference ω ε T hT n ((p.1,0,0),p.2) t) (trigTest j)|} ≤ η :=
  referenceHydro_oscillation_proved hω hl ε he hT

-- Direct construction in the unmodified record checks the dependency on its original fields.
example {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T)
    (hm : ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ z : State n, totalEnergy ω z = size n →
        |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
          heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ) :
    ReferenceHydroInputs ω laws T hT ε where
  meanResponse := hm
  variance := referenceHydro_variance_proved hω hl ε he hT
  oscillation := referenceHydro_oscillation_proved hω hl ε he hT

-- Both remaining hypotheses of the original cat theorem are written at their original range.
example (hA : oneSiteSkeletonApprox)
    (hm : ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
      ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ z : State n, totalEnergy ω z = size n →
          |conditionalReferenceMean (referenceTestValue ω ε T hp.le j t n) z -
            heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ) :
    catDynamicLLNTarget := cat_lln_of_skeleton_and_meanResponse hA hm

end H2Path.Model.ResearchQuestion
