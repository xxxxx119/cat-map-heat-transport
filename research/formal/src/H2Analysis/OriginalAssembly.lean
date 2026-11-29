import H2Analysis.ReferenceHydro
import H2Analysis.ModeProbability

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace H2Path.Model

/-- Assemble the fields on one original-law extension using a comparison of
the physical observables and estimates for the independent Wiener reference. -/
def originalModeCouplingOfComparison (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (T : ℝ) (hT : 0 ≤ T)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (H : ReferenceHydroInputs ω laws T hT ε)
    (hc : ∀ (j : ℕ) (r : ℝ), 0 < r →
      Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
        (modeErrorEvent T r (fun x t => catMode ω (ε n) x.1 t j -
          observe ω (physicalReference ω ε T hT n x t) (trigTest j)))) atTop (𝓝 0)) :
    ModeCoupling ω laws ρ T ε DrivenSample where
  joint := physicalJoint hA laws ε T
  sample _ := Prod.fst
  reference := physicalReference ω ε T hT
  sampleMeasurable _ := measurable_fst
  exactMarginal _ := fastDriverJoint_original _ _
  badMeasurable _ δ _ := measurableSet_badEvent ω (he _) T δ ρ
  comparison := hc
  refLimit := reference_limit_from_hydro hA hl T hT ε he H

end H2Path.Model

