import H2Analysis.ReferenceFixed
import H2Analysis.PositiveSupply

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace H2Path.Model

theorem continuous_referenceTestValue (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    Continuous (referenceTestValue ω ε T hT j t n) := by
  let q : State n × WienerField n → DrivenSample n × Icc 0 T :=
    fun p => (((p.1,0,0),p.2),⟨t,ht⟩)
  have hq : Continuous q := ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).prodMk continuous_const
  have ho : Continuous (fun z : State n => observe ω z (trigTest j)) := by
    unfold observe energyAt; fun_prop
  exact ho.comp ((continuous_physicalReference hT ω ε n).comp hq)

theorem isOpen_reference_modulus (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j n : ℕ) (h r : ℝ) :
    IsOpen (modeModulusEvent T h r (fun p t => referenceTestValue ω ε T hT j t n p)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨s,hs,t,ht,hd,hx⟩
  have ho := isOpen_lt (continuous_const (y := r))
    (((continuous_referenceTestValue ω ε T hT j hs n).sub (continuous_referenceTestValue ω ε T hT j ht n)).abs)
  exact Filter.mem_of_superset (ho.mem_nhds hx) (fun y hy => ⟨s,hs,t,ht,hd,hy⟩)

/-- Remaining estimates for the reference alone. Its driving Wiener field is
independent of the original slow initial law. All three estimates concern only
nonzero spatial frequencies; fixed-time hypotheses concern strictly positive times. -/
structure ReferenceHydroInputs (ω : ℝ) (laws : Laws) (T : ℝ) (hT : 0 ≤ T) (ε : ℕ → ℝ) : Prop where
  meanResponse : ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ z : State n, totalEnergy ω z = size n →
    |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
      heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ
  variance : ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T,
    Tendsto (fun n => ∫⁻ z, conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z
      ∂slowLaw laws n) atTop (𝓝 0)
  oscillation : ∀ j : ℕ, 2 ≤ j → ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
    ∀ᶠ n in atTop, ((slowLaw laws n).prod (siteWienerLaw n))
      (modeModulusEvent T h r (fun p t => referenceTestValue ω ε T hT j t n p)) ≤ η

theorem reference_limit_from_hydro (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (T : ℝ) (hT : 0 ≤ T)
    (ε : ℕ → ℝ) (he : ∀ n,0 < ε n) (H : ReferenceHydroInputs ω laws T hT ε)
    (j : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
      (modeErrorEvent T r (fun x t => observe ω (physicalReference ω ε T hT n x t) (trigTest j) -
        heatMode ω ρ t j))) atTop (𝓝 0) := by
  by_cases hj : 2 ≤ j
  · apply mode_path_limit_of_grid _ _ T (fun t => heatMode ω ρ t j) _ ?_ ?_ r hr
    · exact (show Continuous (fun t => heatMode ω ρ t j) by unfold heatMode; fun_prop).continuousOn
    · intro t ht a ha
      rcases eq_or_lt_of_le ht.1 with rfl | hp
      · exact physical_fixed_at_zero hA hl ε T hT j a ha
      · exact physical_fixed_of_conditional_moments hA hl ε hT j ht
          (H.meanResponse j hj t ⟨hp,ht.2⟩) (H.variance j hj t ⟨hp,ht.2⟩) a ha
    · intro a ha η hη
      obtain ⟨h,hh,hb⟩ := H.oscillation j hj a ha η hη
      refine ⟨h,hh,?_⟩
      filter_upwards [hb] with n hn
      let p := fun x : DrivenSample n => (x.1.1,x.2)
      let A := modeModulusEvent T h a (fun v t => referenceTestValue ω ε T hT j t n v)
      change (physicalJoint hA laws ε T n : Measure (DrivenSample n)) (p ⁻¹' A) ≤ η
      have hp : Measurable p := measurable_fst.fst.prodMk measurable_snd
      rw [← Measure.map_apply hp (isOpen_reference_modulus ω ε T hT j n h a).measurableSet]
      exact (physicalJoint_slow_wiener hA hl ε T n) ▸ hn
  · have hz (n : ℕ) : (physicalJoint hA laws ε T n : Measure (DrivenSample n))
        (modeErrorEvent T r (fun x t => observe ω (physicalReference ω ε T hT n x t) (trigTest j) -
          heatMode ω ρ t j)) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [physical_zero_modes_ae hA hl ε he T hT n j (by omega)] with x hx
      rintro ⟨t,ht,hh⟩
      dsimp only at hh
      simp [(hx t ht).2.1,hr.le.not_gt] at hh
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end H2Path.Model

