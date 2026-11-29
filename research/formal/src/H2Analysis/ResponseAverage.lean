import H2Analysis.RawWienerCurve
import H2Analysis.CoupledAngleCost
import H2Analysis.WienerBudget
import H2Analysis.ResponseIntegrand
import H2Analysis.ResponseMoment
import H2Analysis.PhysicalPCMajorant

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace H2Path.Model

/-- Integrate the slow state after conditioning on a joint fast field and its drivers.
The cost Z can depend on the complete fast field and all Wiener trajectories. -/
private theorem weight_against_independent_slow {S D Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace Ω]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure D) [IsProbabilityMeasure ν]
    (P : Measure Ω) (φ : Ω → S × D) (hφ : Measurable φ) (hmap : P.map φ = μ.prod ν)
    (Z : D → ℝ≥0∞) (hZ : Measurable Z) (V : S × D → ℝ≥0∞) (hV : Measurable V) (A : ℝ≥0∞)
    (hbound : ∀ d, (∫⁻ z, V (z,d) ∂μ) ≤ A) :
    (∫⁻ x, Z (φ x).2 * V (φ x) ∂P) ≤ A * ∫⁻ x, Z (φ x).2 ∂P := by
  let G (p : S × D) := Z p.2 * V p
  have hG : Measurable G := (hZ.comp measurable_snd).mul hV
  have hden : (∫⁻ x, Z (φ x).2 ∂P) = ∫⁻ d, Z d ∂ν := by
    calc
      _ = ∫⁻ p : S × D, Z p.2 ∂P.map φ := (lintegral_map (hZ.comp measurable_snd) hφ).symm
      _ = _ := by rw [hmap, lintegral_prod_symm' (fun p : S × D => Z p.2) (hZ.comp measurable_snd)]; simp
  rw [hden]
  calc
    _ = ∫⁻ p : S × D, G p ∂P.map φ := (lintegral_map hG hφ).symm
    _ = ∫⁻ d, ∫⁻ z, Z d * V (z,d) ∂μ ∂ν := by rw [hmap, lintegral_prod_symm' _ hG]
    _ ≤ ∫⁻ d, A * Z d ∂ν := by
      apply lintegral_mono
      intro d
      change (∫⁻ z, Z d * V (z,d) ∂μ) ≤ A * Z d
      rw [lintegral_const_mul (Z d) (f := fun z : S => V (z,d))
        (hV.comp (measurable_id.prodMk measurable_const)), mul_comm A]
      exact mul_le_mul_of_nonneg_left (hbound d) zero_le
    _ = _ := lintegral_const_mul A hZ

/-- A uniform time-point moment bound costs exactly one time-interval length
when integrated over the slow variable and physical time. -/
private theorem time_slow_moment {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (τ : ℝ) (F : S × ℝ → ℝ≥0∞) (hF : Measurable F)
    (C : ℝ≥0∞) (hW : ∀ s ∈ Ioc 0 τ, (∫⁻ z, F (z,s) ∂μ) ≤ C) :
    (∫⁻ z, ∫⁻ s in Ioc 0 τ, F (z,s) ∂volume ∂μ) ≤ ENNReal.ofReal τ*C := by
  rw [lintegral_lintegral_swap (f := fun z s => F (z,s)) hF.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) τ, C ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hW s hs
    _ = _ := by simp [Real.volume_Ioc, mul_comm]

/-- Uniform in the entire driver and the chain size, the original slow marginal
controls the expected site response weight at each physical time. -/
theorem slow_response_weight_bound {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (hω : 0 < ω) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (n : ℕ) (θ : ℝ → Site n → ℝ)
      (hθ : ∀ i, Continuous (fun t => θ t i)) (τ : ℝ) (hτ : 0 ≤ τ)
      (s : ℝ) (_hs : s ∈ Icc 0 τ) (i : Site n),
      (∫⁻ z, ENNReal.ofReal (siteResponseWeight ω (referenceCurve ω θ hθ z τ hτ s) i)
        ∂slowLaw laws n) ≤ A := by
  obtain ⟨C,hC,h⟩ := referenceCurve_local_second_moments hl hω
  refine ⟨ENNReal.ofReal (2*C+(4+ω^2)*(2*C)),ENNReal.ofReal_ne_top,?_⟩
  intro n θ hθ τ hτ s hs i
  let v (z : State n) := referenceCurve ω θ hθ z τ hτ s
  let p (d : Fin 2) (z : State n) := ((v z).2 i d)^2
  let f (d : Fin 2) (z : State n) := (elasticForce ω (v z).1 i d)^2
  have hp (d : Fin 2) : Integrable (p d) (slowLaw laws n) := (h n θ hθ τ hτ s hs i d).1
  have hf (d : Fin 2) : Integrable (f d) (slowLaw laws n) := (h n θ hθ τ hτ s hs i d).2.2.1
  have hp' (d : Fin 2) : (∫ z, p d z ∂slowLaw laws n) ≤ C := (h n θ hθ τ hτ s hs i d).2.1
  have hf' (d : Fin 2) : (∫ z, f d z ∂slowLaw laws n) ≤ C := (h n θ hθ τ hτ s hs i d).2.2.2
  let V (z : State n) := f 0 z+f 1 z + (4+ω^2)*(p 0 z+p 1 z)
  have heq (z : State n) : siteResponseWeight ω (v z) i = V z := by simp [siteResponseWeight,V,p,f,Fin.sum_univ_two]
  have hi : Integrable V (slowLaw laws n) :=
    ((hf 0).add (hf 1)).add (((hp 0).add (hp 1)).const_mul _)
  change (∫⁻ z, ENNReal.ofReal (siteResponseWeight ω (v z) i) ∂slowLaw laws n) ≤ _
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => heq z ▸ siteResponseWeight_nonneg ω (v z) i)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [V]
  rw [integral_add (f := fun z => f 0 z+f 1 z) (g := fun z => (4+ω^2)*(p 0 z+p 1 z))
    ((hf 0).add (hf 1)) (((hp 0).add (hp 1)).const_mul _),
    integral_const_mul,integral_add (hf 0) (hf 1),integral_add (hp 0) (hp 1)]
  apply add_le_add (by linarith [hf' 0,hf' 1])
  exact mul_le_mul_of_nonneg_left (by linarith [hp' 0,hp' 1]) (by positivity)

/-- Integrating a chosen physical Wiener-field response costs at most A times
the horizon per site, even when its multiplying envelope depends on both fast data and driver. -/
theorem physicalJoint_site_response_average (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hω : 0 < ω) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (i : Site n),
      let L := meshHorizon n (ε n) T
      let Z := fun x : DrivenSample n => coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
      (∫⁻ x, Z x * referenceWeightIntegral ω (ε n) τ hτ i (x.1.1,x.2)
        ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤
        (ENNReal.ofReal τ*A)*(∫⁻ x, Z x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) := by
  obtain ⟨A,hA',hall⟩ := slow_response_weight_bound hl hω
  refine ⟨A,hA',?_⟩
  intro ε T n τ hτ i
  let D := Field n × WienerField n
  let φ (x : DrivenSample n) := (x.1.1,(x.1.2.1,x.2))
  have hφ : Measurable φ := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  let P := (physicalJoint hA laws ε T n : Measure (DrivenSample n))
  let ν := fieldHaar n ⊗ₘ physicalKernel hA ε T n
  let μ := slowLaw laws n
  have hmap : P.map φ = μ.prod ν := legalInitial_slow_fastDriver_marginal hl n _
  let Z (d : Field n × WienerField n) := coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T) (d.1 i,d.2 i)
  have hZ : Measurable Z := (measurable_coupledAngleEnvelope _ _).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  let V (p : State n × (Field n × WienerField n)) := referenceWeightIntegral ω (ε n) τ hτ i (p.1,p.2.2)
  have hV : Measurable V := (measurable_time_integrated_response _ _ _ _ _).comp (measurable_fst.prodMk measurable_snd.snd)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  apply weight_against_independent_slow μ ν P φ hφ hmap Z hZ V hV
  intro d
  let F (v : State n × ℝ) := clippedResponseWeight ω (ε n) τ hτ i ((v.1,d.2),v.2)
  have hF : Measurable F := (measurable_clippedResponseWeight _ _ _ _ _).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  change (∫⁻ z, referenceWeightIntegral ω (ε n) τ hτ i (z,d.2) ∂μ) ≤ _
  simp_rw [referenceWeightIntegral_eq_clipped]
  apply time_slow_moment μ τ F hF
  intro s hs
  have ht : s ∈ Icc 0 τ := Ioc_subset_Icc_self hs
  simpa only [F,clippedResponseWeight,projIcc_of_mem hτ ht] using
    hall n (wienerAngle (ε n) d.2) (continuous_wienerAngle (ε n) d.2) τ hτ s ht i

/-- The full site sum of the independent-slow response bound costs a factor τ²
times the mean angular envelope. The normalization by n+3 is exact. -/
theorem physical_response_majorant_integral (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hω : 0 < ω) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (n : ℕ),
      let τ := (size n)^2*T
      let Z := fun (i : Site n) (x : DrivenSample n) =>
        coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T) (x.1.2.1 i,x.2 i)
      let V := fun (i : Site n) (x : DrivenSample n) =>
        referenceWeightIntegral ω (ε n) τ (mul_nonneg (sq_nonneg _) hT) i (x.1.1,x.2)
      (∫⁻ x, ENNReal.ofReal (32*τ/size n) * ∑ i, Z i x * V i x
        ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤
      C * ENNReal.ofReal (τ^2) * physicalAngleMean hA laws ε T n := by
  obtain ⟨A,hA',hall⟩ := physicalJoint_site_response_average hA hl hω
  refine ⟨32*A, ENNReal.mul_ne_top (by norm_num) hA', ?_⟩
  intro ε T hT n
  let τ := (size n)^2*T
  have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) hT
  let L := meshHorizon n (ε n) T
  let P := (physicalJoint hA laws ε T n : Measure (DrivenSample n))
  let Z (i : Site n) (x : DrivenSample n) := coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
  let V (i : Site n) (x : DrivenSample n) := referenceWeightIntegral ω (ε n) τ hτ i (x.1.1,x.2)
  have hZ (i : Site n) : Measurable (Z i) := (measurable_coupledAngleEnvelope _ _).comp
    (((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hV (i : Site n) : Measurable (V i) := (measurable_time_integrated_response _ _ _ _ _).comp
    (measurable_fst.fst.prodMk measurable_snd)
  have hmean : physicalAngleMean hA laws ε T n = (∑ i, ∫⁻ x, Z i x ∂P) / (n+3:ℕ) := by
    change (∫⁻ x, (∑ i, Z i x) / (n+3:ℕ) ∂P) = _
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun i _ => hZ i)),
      lintegral_finsetSum' Finset.univ (fun i _ => (hZ i).aemeasurable)]
  have hN : 0 < size n := by unfold size; positivity
  have hsize : ENNReal.ofReal (size n) = ((n+3:ℕ):ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; norm_num [size]
  have hc : ENNReal.ofReal (32*τ/size n) = 32 * ENNReal.ofReal τ / (n+3:ℕ) := by
    rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul (by norm_num),hsize]
    norm_num
  change (∫⁻ x, ENNReal.ofReal (32*τ/size n) * ∑ i, Z i x * V i x ∂P) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' Finset.univ
    (f := fun i : Site n => fun x => Z i x * V i x) (fun i _ => ((hZ i).mul (hV i)).aemeasurable)]
  calc
    _ ≤ ENNReal.ofReal (32*τ/size n) * ∑ i, (ENNReal.ofReal τ*A)*(∫⁻ x, Z i x ∂P) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hall ε T n τ hτ i)) zero_le
    _ = _ := by
      rw [← Finset.mul_sum, hc, hmean, ENNReal.ofReal_pow hτ, sq, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

/-- Moment estimate for the exact pathwise comparison majorant. The fixed constant
depends only on the pinned energy parameter and the fourth-moment bound of the slow laws. -/
theorem physicalPCMajorant_expected_bound (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hω : 0 < ω) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (n : ℕ),
      (∫⁻ x, physicalPCMajorant ω ε T hT n x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤
        C * ENNReal.ofReal (((size n)^2*T)^2) * physicalAngleMean hA laws ε T n :=
  physical_response_majorant_integral hA hl hω

end H2Path.Model
