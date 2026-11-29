import H2Analysis.ClockComparison
import H2Analysis.ResponseIntegrand
import H2Analysis.CoupledAngleCost

noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators
namespace H2Path.Model

open private velocity_along_continuousOn from H2Analysis.WeightedForcing

/-- One nonnegative time-uniform majorant shared by all unit-bounded observation tests. -/
def physicalPCMajorant (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (x : DrivenSample n) :
    ℝ≥0∞ :=
  let τ := (size n)^2*T
  ENNReal.ofReal (32*τ/size n) * ∑ i : Site n,
    coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T) (x.1.2.1 i,x.2 i) *
      referenceWeightIntegral ω (ε n) τ (mul_nonneg (sq_nonneg _) hT) i (x.1.1,x.2)

theorem measurable_physicalPCMajorant (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    Measurable (physicalPCMajorant ω ε T hT n) := by
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_coupledAngleEnvelope _ _).comp
    (((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk ((measurable_pi_apply i).comp measurable_snd))).mul
    ((measurable_time_integrated_response _ _ _ _ _).comp (measurable_fst.fst.prodMk measurable_snd))

private theorem response_integral_majorization {n : ℕ} (ω : ℝ) (θ η : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (hη : ∀ i, Continuous (fun t => η t i))
    (z : State n) (τ : ℝ) (hτ : 0 ≤ τ) (Z : Site n → ℝ≥0∞)
    (hZ : ∀ i, ∀ t ∈ Icc 0 τ, ENNReal.ofReal ((θ t i - η t i)^2) ≤ Z i)
    {s : ℝ} (hs : s ∈ Icc 0 τ) :
    ENNReal.ofReal (∫ t in (0:ℝ)..s, let v := referenceCurve ω η hη z τ hτ t
      totalEnergy ω (referenceVelocity ω (θ t) v-referenceVelocity ω (η t) v)) ≤
      2*∑ i, Z i * ∫⁻ t in Ioc (0:ℝ) τ, ENNReal.ofReal
        (siteResponseWeight ω (referenceCurve ω η hη z τ hτ t) i) := by
  let v := referenceCurve ω η hη z τ hτ
  let B := fun t => totalEnergy ω (referenceVelocity ω (θ t) (v t)-referenceVelocity ω (η t) (v t))
  let W (i : Site n) (t : ℝ) := siteResponseWeight ω (v t) i
  let μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have hv : ContinuousOn v (Icc 0 τ) := (referenceCurve_solves ω η hη z τ hτ).continuousOn
  have hB : ContinuousOn B (Icc 0 τ) :=
    (show Continuous (totalEnergy (n := n) ω) by unfold totalEnergy energyAt; fun_prop).comp_continuousOn
      ((velocity_along_continuousOn ω hθ hv).sub (velocity_along_continuousOn ω hη hv))
  have hw (i : Site n) : AEMeasurable (fun t => ENNReal.ofReal (W i t)) μ := by
    have hF : Continuous (fun z : State n => siteResponseWeight ω z i) := by
      unfold siteResponseWeight elasticForce; fun_prop
    exact ((ENNReal.continuous_ofReal.comp hF).comp_continuousOn
      (hv.mono Ioc_subset_Icc_self)).aemeasurable measurableSet_Ioc
  have hZW (i : Site n) : AEMeasurable (fun t => Z i * ENNReal.ofReal (W i t)) μ :=
    aemeasurable_const.mul (hw i)
  change ENNReal.ofReal (∫ t in (0:ℝ)..s, B t) ≤ _
  calc
    _ = ∫⁻ t in Ioc (0:ℝ) s, ENNReal.ofReal (B t) := by
      rw [intervalIntegral.integral_of_le hs.1]
      apply ofReal_integral_eq_lintegral_ofReal
      · exact ((hB.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1).1
      · apply Eventually.of_forall
        intro t
        dsimp [B,totalEnergy,energyAt]; positivity
    _ ≤ ∫⁻ t, ENNReal.ofReal (B t) ∂μ := lintegral_mono_set (Ioc_subset_Ioc_right hs.2)
    _ ≤ ∫⁻ t, (2:ℝ≥0∞)*∑ i, Z i*ENNReal.ofReal (W i t) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc] with t ht
      have h := ENNReal.ofReal_le_ofReal (weighted_referenceVelocity_energy ω (θ t) (η t) (v t))
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (sq_nonneg _) (siteResponseWeight_nonneg _ _ _))] at h
      norm_num only [ENNReal.ofReal_ofNat] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply Finset.sum_le_sum; intro i _
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hZ i t ⟨ht.1.le,ht.2⟩) zero_le
    _ = _ := by
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ (fun i _ => hZW i)),
        lintegral_finsetSum' _ (fun i _ => hZW i)]
      simp_rw [lintegral_const_mul'' _ (hw _)]
      rfl

private theorem driver_zero_ae (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n)), ∀ i : Site n, x.2 i 0 = 0 := by
  apply ae_of_ae_map (f := (Prod.snd : DrivenSample n → WienerField n))
    (p := fun b => ∀ i : Site n, b i 0 = 0) measurable_snd.aemeasurable
  rw [physicalJoint_driver hA hl ε T n]
  apply ae_all_iff.mpr
  intro i
  have he := measurePreserving_eval (fun _ : Site n => (wienerLaw : Measure WienerPath)) i
  apply ae_of_ae_map (f := Function.eval i) (p := fun b : WienerPath => b 0 = 0) he.measurable.aemeasurable
  rw [he.map_eq]
  exact wienerLaw_isBrownian.eval_zero_ae_eq_zero

set_option maxHeartbeats 800000 in
theorem physicalJoint_pc_pathwise (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (he : 0 < ε n) :
    ∀ᵐ x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n)), ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 T →
      ENNReal.ofReal ((catMode ω (ε n) x.1 t j-observe ω (physicalReference ω ε T hT n x t) (trigTest j))^2)
        ≤ physicalPCMajorant ω ε T hT n x := by
  filter_upwards [physicalJoint_angle_majorant hA hl ε T n he,
    fastDriverJoint_ae_original (laws n) (physicalKernel hA ε T n) (hl.2.1 n).1,
    driver_zero_ae hA hl ε T n] with x henv hx hb0
  intro j t ht
  let τ := (size n)^2*T
  let s := (size n)^2*t
  have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) hT
  have hs : s ∈ Icc 0 τ := ⟨mul_nonneg (sq_nonneg _) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  let θ := fun r (i : Site n) => clockAngle (x.1.2.1 i) (ε n) x.1.2.2 r
  let η := wienerAngle (ε n) x.2
  have hθ (i : Site n) : Continuous (fun r => θ r i) := continuous_clockAngle _ _ _
  have hη (i : Site n) : Continuous (fun r => η r i) := continuous_wienerAngle _ _ _
  let u := referenceCurve ω θ hθ x.1.1 τ hτ
  let v := referenceCurve ω η hη x.1.1 τ hτ
  let B := fun r => totalEnergy ω (referenceVelocity ω (θ r) (v r) - referenceVelocity ω (η r) (v r))
  let I := ∫ r in (0:ℝ)..s, B r
  have hθ0 : rotateState (θ 0) x.1.1 = x.1.1 := by
    ext i d <;> fin_cases d <;> simp [rotateState,undoClockRotation,θ,clockAngle]
  have hη0 : rotateState (η 0) x.1.1 = x.1.1 := by
    ext i d <;> fin_cases d <;> simp [rotateState,undoClockRotation,η,wienerAngle,hb0]
  have hcat := referenceState_clockAngle_eq_catState ω he x.1 hx.2 τ hτ hs
  have e1 : catMode ω (ε n) x.1 t j = observe ω (u s) (trigTest j) := by
    change observe ω (catState ω (ε n) x.1 s) _ = _
    rw [← hcat]
    change observe ω (rotateState _ (referenceCurve ω θ hθ (rotateState (θ 0) x.1.1) τ hτ s)) _ = _
    rw [observe_rotateState,hθ0]
  have e2 : observe ω (physicalReference ω ε T hT n x t) (trigTest j) = observe ω (v s) (trigTest j) := by
    change observe ω (rotateState _ (referenceCurve ω η hη (rotateState (η 0) x.1.1) τ hτ s)) _ = _
    rw [observe_rotateState,hη0]
  have hφ (q : ℝ) : |trigTest j q| ≤ 1 := by
    unfold trigTest
    split
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  have ho := observe_shell_squared_stability ω (u s) (v s) (trigTest j) hφ
    ((referenceCurve_totalEnergy ω θ hθ x.1.1 τ hτ hs).trans hx.1)
    ((referenceCurve_totalEnergy ω η hη x.1.1 τ hτ hs).trans hx.1)
  have hforce : totalEnergy ω (u s-v s) ≤ 4*s*I := referenceCurve_integrated_forcing ω θ η hθ hη _ τ hτ hs
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hs.1 (fun r _ => by dsimp [B,totalEnergy,energyAt]; positivity)
  have hn : 0 < size n := by unfold size; positivity
  have hscalar : (observe ω (u s) (trigTest j)-observe ω (v s) (trigTest j))^2 ≤ (16*τ/size n)*I := by
    apply ho.trans
    apply (div_le_iff₀ hn).mpr
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']
    nlinarith only [hforce,mul_le_mul_of_nonneg_right hs.2 hI]
  let Z := fun i : Site n => coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T) (x.1.2.1 i,x.2 i)
  have hJ := response_integral_majorization ω θ η hθ hη x.1.1 τ hτ Z henv hs
  rw [e1,e2]
  apply (ENNReal.ofReal_le_ofReal hscalar).trans
  rw [ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ ENNReal.ofReal (16*τ/size n)*(2*∑ i, Z i * referenceWeightIntegral ω (ε n) τ hτ i (x.1.1,x.2)) :=
      mul_le_mul_of_nonneg_left hJ zero_le
    _ = _ := by
      rw [← mul_assoc]
      change _ * _ = ENNReal.ofReal (32*τ/size n) * _
      congr 1
      rw [show 32*τ/size n = (16*τ/size n)*2 by ring, ENNReal.ofReal_mul (by positivity)]
      norm_num

end H2Path.Model
