import InitialProfileMode
import InitialLocalTemperature
import InitialShellLaw

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

/-- Independent Rademacher momentum coordinates, product Haar fast field, and clock zero. -/
def twoTemperatureLaws : Laws := fun n => initialFullLaw (kineticSlowLaw (initialProfileEnergy n))

theorem twoTemperature_localEnergy (ω : ℝ) (n : ℕ) :
    ∀ᵐ w ∂(twoTemperatureLaws n : Measure (Sample n)), ∀ i : Site n,
      energyAt ω w.1 i = initialProfileEnergy n i := by
  apply ae_all_iff.mpr
  intro i
  have hm : Measurable (fun z : State n => energyAt ω z i) := by unfold energyAt; fun_prop
  have hsl : ∀ᵐ z ∂(kineticSlowLaw (initialProfileEnergy n) : Measure (State n)),
      energyAt ω z i = initialProfileEnergy n i :=
    (ae_map_iff (signedKineticState_measurable _).aemeasurable
      (measurableSet_eq_fun hm measurable_const)).mpr
      (ae_of_all _ fun s => signedKinetic_energyAt ω (initialProfileEnergy_nonneg n) s i)
  exact Measure.quasiMeasurePreserving_fst.ae hsl

theorem twoTemperature_fourth_bound {n : ℕ} (ω : ℝ) (a : State n)
    (ha : ∀ z, (linearEval a z)^2 ≤ 2*totalEnergy ω z) :
    (∫ w, |linearEval a w.1|^4 ∂(twoTemperatureLaws n : Measure (Sample n))) ≤ 27/4 := by
  have h := kineticLaw_fourth (initialProfileEnergy_nonneg n) (by norm_num : 0 ≤ (3/2:ℝ))
    (initialProfileEnergy_le_three_halves n) a ha
  norm_num at h
  exact h

theorem twoTemperature_legalInitial (ω : ℝ) : legalInitial ω twoTemperatureLaws initialProfile := by
  refine ⟨initialProfile_unit,fun n => initialFullLaw_fields ω _
    (kineticSlowLaw_shell ω (initialProfileEnergy_nonneg n) (initialProfileEnergy_sum n)),?_,?_,?_⟩
  · intro φ hφ _
    simpa only [twoTemperatureLaws,kineticLaw_mean ω (initialProfileEnergy_nonneg _) φ] using
      initialProfile_mean φ hφ
  · refine ⟨0,fun δ hδ => ⟨0,?_⟩⟩
    intro n _ φ _
    simpa only [twoTemperatureLaws,kineticLaw_var ω (initialProfileEnergy_nonneg n) φ] using hδ
  · exact ⟨27/4,by norm_num,fun _ a ha => twoTemperature_fourth_bound ω a ha⟩

/-- A single sequence of original sample laws supplies a nonconstant temperature
profile for every positive pinning parameter. -/
theorem nonuniform_legalInitial_exists :
    ∃ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      (∀ ω : ℝ, 0 < ω → legalInitial ω laws ρ) ∧
      (ρ : Measure ℝ) (Ico 0 (1/2)) = 3/4 ∧ (ρ : Measure ℝ) ≠ volume.restrict unitInterval ∧
      (∫ x, trigTest 3 x ∂(ρ : Measure ℝ)) = 1/Real.pi :=
  ⟨twoTemperatureLaws,initialProfile,fun ω _ => twoTemperature_legalInitial ω,
    initialProfile_left,initialProfile_ne_uniform,initialProfile_sine⟩

end H2Path.Model.ResearchQuestion
