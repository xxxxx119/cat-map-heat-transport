import H2Analysis.PhysicalReferenceBorel
import H2Analysis.ReferenceEnergy
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace H2Path.Model

abbrev slowLaw (laws : Laws) (n : ℕ) : Measure (State n) :=
  (laws n : Measure (Sample n)).map Prod.fst

abbrev siteWienerLaw (n : ℕ) : Measure (WienerField n) :=
  Measure.pi (fun _ : Site n => (wienerLaw : Measure WienerPath))

/-- Only the initial slow state and Wiener paths enter the physical reference. -/
theorem physicalJoint_slow_wiener (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    (physicalJoint hA laws ε T n : Measure (DrivenSample n)).map (fun x => (x.1.1,x.2)) =
      (slowLaw laws n).prod (siteWienerLaw n) := by
  let K := physicalKernel hA ε T n
  let fastDriverLaw := fieldHaar n ⊗ₘ K
  let joint : Measure (DrivenSample n) := physicalJoint hA laws ε T n
  let f := fun x : DrivenSample n => (x.1.1,(x.1.2.1,x.2))
  have hf : Measurable f := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  have hfull : joint.map f = (slowLaw laws n).prod fastDriverLaw := legalInitial_slow_fastDriver_marginal hl n K
  have hd : joint.map (fun x => (x.1.2.1,x.2)) = fastDriverLaw := by
    rw [show joint.map (fun x => (x.1.2.1,x.2)) =
      ((laws n : Measure (Sample n)).map (fun w => w.2.1)) ⊗ₘ K from fastDriverJoint_fastDriver _ _,
      legalInitial_fast_marginal hl n]
  have hp : Measurable (fun x : DrivenSample n => (x.1.2.1,x.2)) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  have hdr : fastDriverLaw.map Prod.snd = siteWienerLaw n := by
    rw [← hd, Measure.map_map measurable_snd hp]
    exact physicalJoint_driver hA hl ε T n
  have he := congrArg (Measure.map (Prod.map (id : State n → State n)
      (Prod.snd : Field n × WienerField n → WienerField n))) hfull
  rw [Measure.map_map (measurable_id.prodMap measurable_snd) hf,
    ← Measure.map_prod_map (slowLaw laws n) fastDriverLaw measurable_id measurable_snd,
    Measure.map_id, hdr] at he
  exact he

/-- Fourier observation depending on exactly one slow initial condition and the independent Wiener field. -/
def referenceTestValue (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) (t : ℝ) (n : ℕ) (p : State n × WienerField n) : ℝ :=
  observe ω (physicalReference ω ε T hT n ((p.1,0,0),p.2) t) (trigTest j)

theorem measurable_referenceTestValue (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    Measurable (referenceTestValue ω ε T hT j t n) := by
  let q : State n × WienerField n → DrivenSample n × Icc 0 T :=
    fun p => (((p.1,0,0),p.2),⟨t,ht⟩)
  have hq : Measurable q := ((measurable_fst.prodMk measurable_const).prodMk measurable_snd).prodMk measurable_const
  have ho : Measurable (fun z : State n => observe ω z (trigTest j)) := by
    unfold observe energyAt; fun_prop
  exact ho.comp ((measurable_physicalReference hT ω ε n).comp hq)

/-- Expectation over the product Wiener field with the whole slow state held fixed. -/
def conditionalReferenceMean {n : ℕ} (Y : State n × WienerField n → ℝ) (z : State n) : ℝ :=
  ∫ b, Y (z,b) ∂siteWienerLaw n

/-- Conditional variance in its integral-of-a-square form. Taking the nonnegative
integral also permits Tonelli before averaging over the slow initial state. -/
def conditionalReferenceVariance {n : ℕ} (Y : State n × WienerField n → ℝ) (z : State n) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal ((Y (z,b) - conditionalReferenceMean Y z)^2) ∂siteWienerLaw n

theorem conditionalReferenceVariance_eq {n : ℕ} (Y : State n × WienerField n → ℝ) (z : State n) :
    conditionalReferenceVariance Y z = evariance (fun b => Y (z,b)) (siteWienerLaw n) :=
  (evariance_eq_lintegral_ofReal _ _).symm

/-- The Wiener averages are ordinary finite moments even for a deterministic initial
condition off the unit-energy shell. The bound follows from pathwise energy conservation. -/
theorem referenceTestValue_memLp (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (z : State n) :
    MemLp (fun b => referenceTestValue ω ε T hT j t n (z,b)) 2 (siteWienerLaw n) := by
  apply MemLp.of_bound ((measurable_referenceTestValue ω ε T hT j ht n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (totalEnergy ω z / size n)
  apply ae_of_all
  intro b
  let v := physicalReference ω ε T hT n ((z,0,0),b) t
  have hs : 0 < size n := by dsimp [size]; positivity
  have hev : totalEnergy ω v = totalEnergy ω z := referenceState_totalEnergy _ _ _ _ _ _
    ⟨mul_nonneg (sq_nonneg _) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  change |observe ω v (trigTest j)| ≤ totalEnergy ω z / size n
  rw [observe,abs_div,abs_of_pos hs, ← hev]
  apply div_le_div_of_nonneg_right _ hs.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ energyAt ω v i := by unfold energyAt; positivity
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (trig_le_one _ _)

theorem conditionalReferenceVariance_ofReal (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (z : State n) :
    conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z =
      ENNReal.ofReal (variance (fun b => referenceTestValue ω ε T hT j t n (z,b)) (siteWienerLaw n)) := by
  rw [conditionalReferenceVariance_eq, (referenceTestValue_memLp ω ε T hT j ht n z).ofReal_variance_eq]

/-- The heat multiplier in the original target normalization. -/
def heatMultiplier (ω t : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(2 * diffusion ω * (waveNumber j)^2 * t))

private theorem heatMode_split (ω : ℝ) (ρ : ProbabilityMeasure ℝ) (t : ℝ) (j : ℕ) :
    heatMode ω ρ t j = heatMultiplier ω t j * heatMode ω ρ 0 j := by simp [heatMode,heatMultiplier]

/-- Conditional mean response on the original energy shell and averaged
conditional variance suffice for the fixed-time field of PhysicalEstimates. -/
theorem physical_fixed_of_conditional_moments (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hmean : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
        heatMultiplier ω t j * observe ω z (trigTest j)| ≤ η)
    (hvar : Tendsto (fun n => ∫⁻ z, conditionalReferenceVariance
      (referenceTestValue ω ε T hT j t n) z ∂slowLaw laws n) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
      {x | r < |observe ω (physicalReference ω ε T hT n x t) (trigTest j) - heatMode ω ρ t j|})
        atTop (𝓝 0) := by
  let m := heatMultiplier ω t j
  have hm : 0 < m := Real.exp_pos _
  let a := r/3
  have ha : 0 < a := by dsimp [a]; positivity
  let b := a/m
  have hb : 0 < b := div_pos ha hm
  let Y := referenceTestValue ω ε T hT j t
  let M := fun n => conditionalReferenceMean (Y n)
  let J := fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
  let P := fun n (x : DrivenSample n) => (x.1.1,x.2)
  let V := fun n => ∫⁻ z, conditionalReferenceVariance (Y n) z ∂slowLaw laws n
  let Z := fun n (p : State n × WienerField n) => ENNReal.ofReal ((Y n p-M n p.1)^2)
  have hP (n : ℕ) : Measurable (P n) := measurable_fst.fst.prodMk measurable_snd
  have hZ (n : ℕ) : Measurable (Z n) := by
    have hY := measurable_referenceTestValue ω ε T hT j ht n
    have hM : Measurable (M n) := hY.stronglyMeasurable.integral_prod_right'.measurable
    exact ((hY.sub (hM.comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hmass (n : ℕ) : (∫⁻ x, Z n (P n x) ∂J n) = V n := by
    rw [← lintegral_map (hZ n) (hP n), physicalJoint_slow_wiener hA hl ε T n]
    exact lintegral_prod _ (hZ n).aemeasurable
  let B := fun n => {x : DrivenSample n | b < |observe ω x.1.1 (trigTest j)-heatMode ω ρ 0 j|}
  have hzero : Tendsto (fun n => J n (B n)) atTop (𝓝 0) := by
    simpa only [physicalReference_zero] using physical_fixed_at_zero hA hl ε T hT j b hb
  let A := fun n => {x : DrivenSample n | ENNReal.ofReal (a^2) ≤ Z n (P n x)}
  have ha2 : 0 < ENNReal.ofReal (a^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)
  have htail (n : ℕ) : J n (A n) ≤ V n / ENNReal.ofReal (a^2) := by
    rw [← hmass]
    exact meas_ge_le_lintegral_div ((hZ n).comp (hP n)).aemeasurable ha2.ne' ENNReal.ofReal_ne_top
  have hV : Tendsto (fun n => V n / ENNReal.ofReal (a^2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,zero_mul] using ENNReal.Tendsto.mul_const hvar
      (Or.inr (ENNReal.inv_ne_top.mpr ha2.ne'))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hV.add hzero) (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hmean a ha] with n hn
  have hshell : ∀ᵐ x ∂J n, totalEnergy ω x.1.1 = size n :=
    fastDriverJoint_ae_original _ _ ((hl.2.1 n).1.mono fun _ h => h.1)
  calc
    _ ≤ J n (A n ∪ B n) := by
      apply measure_mono_ae
      filter_upwards [hshell] with x hx
      intro hbad
      by_contra hnone
      have hnotA : x ∉ A n := fun h => hnone (Or.inl h)
      have hnotB : x ∉ B n := fun h => hnone (Or.inr h)
      have hdev : |Y n (P n x)-M n x.1.1| ≤ a := by
        by_contra! hn'
        apply hnotA
        exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ha.le hn'.le 2).trans_eq (sq_abs _))
      have hinit : |observe ω x.1.1 (trigTest j)-heatMode ω ρ 0 j| ≤ b := le_of_not_gt hnotB
      have hscale : |m * observe ω x.1.1 (trigTest j) - m * heatMode ω ρ 0 j| ≤ a := by
        rw [← mul_sub, abs_mul, abs_of_pos hm]
        exact (mul_le_mul_of_nonneg_left hinit hm.le).trans_eq (mul_div_cancel₀ _ hm.ne')
      have h₁ := abs_sub_le (Y n (P n x)) (M n x.1.1) (m*observe ω x.1.1 (trigTest j))
      have h₂ := abs_sub_le (Y n (P n x)) (m*observe ω x.1.1 (trigTest j)) (m*heatMode ω ρ 0 j)
      have hmean' : |M n x.1.1-m*observe ω x.1.1 (trigTest j)| ≤ a := hn x.1.1 hx
      change r < |Y n (P n x)-heatMode ω ρ t j| at hbad
      rw [heatMode_split] at hbad
      change r < |Y n (P n x)-m*heatMode ω ρ 0 j| at hbad
      dsimp only [a] at hdev hscale hmean'
      linarith
    _ ≤ J n (A n) + J n (B n) := measure_union_le _ _
    _ ≤ _ := add_le_add (htail n) le_rfl

end H2Path.Model
