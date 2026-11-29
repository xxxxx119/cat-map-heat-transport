import Oscillation
import H2Analysis.FinalSupply

noncomputable section
open Set Filter MeasureTheory
namespace H2Path.Model.ResearchQuestion

/-- The globally quantified, original mean-response field; the outer arguments
are those of the original reference hydrodynamic theorem. -/
def OriginalReferenceMeanResponse : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ), legalInitial ω laws ρ →
    ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) → ∀ ε : ℕ → ℝ,
    (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
    ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ z : State n, totalEnergy ω z = size n →
        |conditionalReferenceMean (referenceTestValue ω ε T hp.le j t n) z -
          heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ

theorem referenceHydroTheorem_of_meanResponse (hmean : OriginalReferenceMeanResponse) : ReferenceHydroTheorem := by
  intro ω hω laws ρ hl α hα T hp ε he
  exact referenceHydroInputs_of_meanResponse hω hl ε (fun n => (he n).1) hp.le
    (hmean ω hω laws ρ hl α hα T hp ε he)

theorem originalSupply_of_skeleton_and_meanResponse (hA : oneSiteSkeletonApprox)
    (hmean : OriginalReferenceMeanResponse) : OriginalSupply :=
  original_supply_of_skeleton_and_reference hA (referenceHydroTheorem_of_meanResponse hmean)

theorem cat_lln_of_skeleton_and_meanResponse (hA : oneSiteSkeletonApprox)
    (hmean : OriginalReferenceMeanResponse) : catDynamicLLNTarget :=
  cat_dynamic_lln_conditional (originalSupply_of_skeleton_and_meanResponse hA hmean)

end H2Path.Model.ResearchQuestion
