import H2Analysis.PhysicalSupply
import H2Analysis.ReferenceEnergy
import H2Analysis.MassMode

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace H2Path.Model

/-- Both laws of motion preserve the constant-energy mode and the zero sine mode.
The same full-measure set works for the entire macroscopic time interval. -/
theorem physical_zero_modes_ae (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n)
    (T : ℝ) (hT : 0 ≤ T) (n j : ℕ) (hj : j < 2) :
    ∀ᵐ x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n)), ∀ t ∈ Icc 0 T,
      catMode ω (ε n) x.1 t j = heatMode ω ρ t j ∧
      observe ω (physicalReference ω ε T hT n x t) (trigTest j) = heatMode ω ρ t j ∧
      heatMode ω ρ t j = if j = 0 then 1 else 0 := by
  filter_upwards [fastDriverJoint_ae_original (laws n) (physicalKernel hA ε T n) (hl.2.1 n).1] with x hx
  intro t ht
  have hc := cat_zero_frequency_exact ω (he n) ρ x.1 hx.2 hx.1 ht.1
  have hE : totalEnergy ω (physicalReference ω ε T hT n x t) = size n :=
    (referenceState_totalEnergy ω _ _ x.1.1 _ _ ⟨mul_nonneg (sq_nonneg _) ht.1,
      mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩).trans hx.1
  have hsize : size n ≠ 0 := by dsimp [size]; positivity
  have hc0 : trigTest 0 = fun _ => (1:ℝ) := by funext; simp [trigTest, waveNumber]
  have hs0 : trigTest 1 = fun _ => (0:ℝ) := by funext; simp [trigTest, waveNumber]
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · refine ⟨hc.1, ?_, by simp [heatMode,hc0,waveNumber]⟩
    have hz : heatMode ω ρ t 0 = 1 := by simp [heatMode,hc0,waveNumber]
    rw [hz,hc0]
    simp only [observe,mul_one]
    change totalEnergy ω (physicalReference ω ε T hT n x t) / size n = 1
    rw [hE,div_self hsize]
  · exact ⟨hc.2, by simp [heatMode,hs0,observe], by simp [heatMode,hs0]⟩

/-- Only strictly positive spatial frequencies require analytical estimates. -/
theorem complete_zero_modes (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n)
    (T : ℝ) (hT : 0 ≤ T) (H : PhysicalEstimates hA ω laws ρ T hT ε 2) :
    PhysicalEstimates hA ω laws ρ T hT ε := by
  constructor
  · intro j _
    by_cases hj : 2 ≤ j
    · exact H.pc j hj
    refine ⟨0, fun _ _ => 0, fun _ => measurable_const.aemeasurable, ?_, by simp⟩
    intro n
    filter_upwards [physical_zero_modes_ae hA hl ε he T hT n j (by omega)] with w hw
    intro t ht
    simp [(hw t ht).1,(hw t ht).2.1]
  · intro j _ t ht r hr
    by_cases hj : 2 ≤ j
    · exact H.fixed j hj t ht r hr
    have hz (n : ℕ) : (physicalJoint hA laws ε T n : Measure (DrivenSample n))
        {x | r < |observe ω (physicalReference ω ε T hT n x t) (trigTest j) - heatMode ω ρ t j|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [physical_zero_modes_ae hA hl ε he T hT n j (by omega)] with w hw
      simp [(hw t ⟨ht.1.le,ht.2⟩).2.1,hr.le.not_gt]
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · intro j _ r hr η hη
    by_cases hj : 2 ≤ j
    · exact H.modulus j hj r hr η hη
    refine ⟨1,one_pos,Eventually.of_forall fun n => ?_⟩
    apply le_trans (le_of_eq ?_) (show 0 ≤ η from zero_le)
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [physical_zero_modes_ae hA hl ε he T hT n j (by omega)] with w hw
    rintro ⟨s,hs,t,ht,_,hh⟩
    have h1 := (hw s hs).2.1.trans (hw s hs).2.2
    have h2 := (hw t ht).2.1.trans (hw t ht).2.2
    dsimp only at hh
    simp [h1,h2,hr.le.not_gt] at hh

theorem cat_lln_of_nonconstant_estimates (hA : oneSiteStrongApprox)
    (estimate : ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) → ∀ ε : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) → PhysicalEstimates hA ω laws ρ T hp.le ε 2) :
    catDynamicLLNTarget := by
  apply cat_dynamic_lln_of_physical_estimates hA
  intro ω hω laws ρ hl α hα T hp ε he
  exact complete_zero_modes hA hl ε (fun n => (he n).1) T hp.le
    (estimate ω hω laws ρ hl α hα T hp ε he)

end H2Path.Model

