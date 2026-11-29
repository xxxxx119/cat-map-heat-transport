import H2Analysis.OriginalAssembly
import H2Analysis.PCProbability
import H2Analysis.PhysicalPCMajorant
import H2Analysis.ResponseAverage
import H2Analysis.SkeletonCoupling

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace H2Path.Model

/-- For the specified physical cat and Wiener paths, the strong approximation
and the original initial-law assumptions imply the full comparison field.
No hydrodynamic input or comparison estimate appears among the hypotheses. -/
theorem physical_comparison_from_strong_approx (hA : oneSiteStrongApprox)
    {ω α T : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) (j : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
      (modeErrorEvent T r (fun x t => catMode ω (ε n) x.1 t j -
        observe ω (physicalReference ω ε T hT n x t) (trigTest j)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hcost⟩ := physicalPCMajorant_expected_bound hA hl hω
  apply path_error_probability_of_mean _ T _ (physicalPCMajorant ω ε T hT)
      (fun n => (measurable_physicalPCMajorant ω ε T hT n).aemeasurable) ?_ ?_ r hr
  · intro n
    filter_upwards [physicalJoint_pc_pathwise hA hl ε T hT n (he n).1] with x hx
    exact hx j
  · exact response_mean_tendsto_of_angle_budget hA hl hα hT ε he _ C hC (hcost ε T hT)

/-- A fully specified supplier at fixed parameters from the two mathematical
inputs: the one-site quantitative coupling and the independent reference estimates. -/
def supplyFromStrongAndReference (hA : oneSiteStrongApprox) {ω α T : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α))
    (H : ReferenceHydroInputs ω laws T hT ε) : ModeCoupling ω laws ρ T ε DrivenSample :=
  originalModeCouplingOfComparison hA hl T hT ε (fun n => (he n).1) H
    (physical_comparison_from_strong_approx hA hω hl hα hT ε he)

/-- The theorem has exactly the original hydrodynamic target as its conclusion.
Both still-open mathematical inputs are visible in its type. -/
theorem cat_lln_from_strong_and_reference (hA : oneSiteStrongApprox)
    (hydro : ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
      ReferenceHydroInputs ω laws T hp.le ε) : catDynamicLLNTarget := by
  apply cat_dynamic_lln_conditional
  intro ω hω laws ρ hl α hα T hT ε he
  rcases eq_or_lt_of_le hT with rfl | hp
  · exact supply_at_zero hl (fun n => (he n).1)
  · exact ⟨DrivenSample, inferInstance, ⟨supplyFromStrongAndReference hA hω hl hα hp.le ε he
        (hydro ω hω laws ρ hl α hα T hp ε he)⟩⟩

/-- The argument type of the original conditional theorem, with its quantifier order. -/
def OriginalSupply : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
    legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℕ → ℝ,
    (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
      ∃ (Ω : ℕ → Type) (m : ∀ n, MeasurableSpace (Ω n)), Nonempty (@ModeCoupling ω laws ρ T ε Ω m)

def ReferenceHydroTheorem : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
    legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) → ReferenceHydroInputs ω laws T hp.le ε

theorem original_supply_of_skeleton_and_reference
    (hA : oneSiteSkeletonApprox) (hR : ReferenceHydroTheorem) : OriginalSupply := by
  intro ω hω laws ρ hl α hα T hT ε he
  rcases eq_or_lt_of_le hT with rfl | hp
  · exact supply_at_zero hl (fun n => (he n).1)
  · exact ⟨DrivenSample, inferInstance,
      ⟨supplyFromStrongAndReference (oneSiteStrongApprox_of_skeleton hA) hω hl hα hp.le ε he
        (hR ω hω laws ρ hl α hα T hp ε he)⟩⟩

theorem cat_lln_of_skeleton_and_reference
    (hA : oneSiteSkeletonApprox) (hR : ReferenceHydroTheorem) : catDynamicLLNTarget :=
  cat_dynamic_lln_conditional (original_supply_of_skeleton_and_reference hA hR)

end H2Path.Model

