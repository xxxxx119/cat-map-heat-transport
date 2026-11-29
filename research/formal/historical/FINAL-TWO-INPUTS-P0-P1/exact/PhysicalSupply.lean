import H2Analysis.ReferenceFlow
import H2Analysis.StrongDriver
import H2Analysis.InitialSupply

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace H2Path.Model

abbrev WienerField (n : ℕ) := Site n → WienerPath
abbrev DrivenSample (n : ℕ) := Sample n × WienerField n

/-- The continuous angle used in the gauge, in microscopic physical time s. -/
def wienerAngle {n : ℕ} (ε : ℝ) (b : WienerField n) (s : ℝ) (i : Site n) : ℝ :=
  Real.sqrt ε * b i (s/ε).toNNReal / Real.sqrt 2

theorem continuous_wienerAngle {n : ℕ} (ε : ℝ) (b : WienerField n) (i : Site n) :
    Continuous (fun s => wienerAngle ε b s i) := by
  unfold wienerAngle
  fun_prop

/-- The microscopic Brownian scaling used by the independent site drivers. -/
theorem scaled_wiener_isBrownian {e : ℝ≥0} (he : e ≠ 0) :
    IsBrownianReal (fun (t : ℝ≥0) (u : WienerPath) => Real.sqrt (e:ℝ) * u (t/e))
      (wienerLaw : Measure WienerPath) := by
  have h := wienerLaw_isBrownian.smul (c := e⁻¹) (inv_ne_zero he)
  simpa [Real.sqrt_inv, div_eq_mul_inv, mul_comm] using h

/-- The actual rotated ODE solution evaluated at the target macroscopic time t. -/
def physicalReference (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (x : DrivenSample n) (t : ℝ) : State n :=
  referenceState ω (wienerAngle (ε n) x.2) (continuous_wienerAngle (ε n) x.2)
    x.1.1 ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT) ((size n)^2*t)

theorem physicalReference_zero (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (x : DrivenSample n) : physicalReference ω ε T hT n x 0 = x.1.1 := by
  simp [physicalReference, referenceState_initial]

def meshHorizon (n : ℕ) (ε T : ℝ) : ℕ := ⌈(size n)^2*T/ε⌉₊ + 2

def strongConstant (hA : oneSiteStrongApprox) := Classical.choose hA

def chosenSite (hA : oneSiteStrongApprox) (L : ℕ) : ProbabilityMeasure (Plane × WienerPath) :=
  Classical.choose ((Classical.choose_spec hA).2 L)

theorem chosenSite_spec (hA : oneSiteStrongApprox) (L : ℕ) :
    ((chosenSite hA L : ProbabilityMeasure (Plane × WienerPath)) : Measure (Plane × WienerPath)).fst =
      Measure.pi (fun _ : Fin 2 => coordinateHaar) ∧
    ((chosenSite hA L : ProbabilityMeasure (Plane × WienerPath)) : Measure (Plane × WienerPath)).snd =
      wienerLaw ∧
    (∫⁻ u, gridSquared L u ∂(chosenSite hA L : Measure (Plane × WienerPath))) ≤
      ENNReal.ofReal (strongConstant hA * (1+Real.log (2+(L:ℝ)))^4) :=
  Classical.choose_spec ((Classical.choose_spec hA).2 L)

def physicalKernel (hA : oneSiteStrongApprox) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    Kernel (Field n) (WienerField n) :=
  (iidSiteCoupling n (chosenSite hA (meshHorizon n (ε n) T)) : Measure (Field n × WienerField n)).condKernel

instance (hA : oneSiteStrongApprox) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    IsMarkovKernel (physicalKernel hA ε T n) := by unfold physicalKernel; infer_instance

abbrev physicalJoint (hA : oneSiteStrongApprox) (laws : Laws) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    ProbabilityMeasure (DrivenSample n) := fastDriverJoint (laws n) (physicalKernel hA ε T n)

theorem physical_fixed_at_zero (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (j : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
      {x | r < |observe ω (physicalReference ω ε T hT n x 0) (trigTest j) - heatMode ω ρ 0 j|})
      atTop (𝓝 0) := by
  simp_rw [physicalReference_zero]
  convert initial_mode_probability hl j r hr using 1
  funext n
  let A : Set (Sample n) := {w | r < |observe ω w.1 (trigTest j)-heatMode ω ρ 0 j|}
  have hobs : Measurable (fun w : Sample n => observe ω w.1 (trigTest j)) := by
    unfold observe energyAt
    fun_prop
  have hm : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hobs.sub_const _))
  change (physicalJoint hA laws ε T n : Measure (DrivenSample n)) (Prod.fst ⁻¹' A) = (laws n : Measure (Sample n)) A
  rw [← Measure.map_apply measurable_fst hm, fastDriverJoint_original]

theorem physicalJoint_fastDriver (hA : oneSiteStrongApprox) {ω : ℝ} {ρ : ProbabilityMeasure ℝ}
    {laws : Laws} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    (physicalJoint hA laws ε T n : Measure (DrivenSample n)).map (fun x => (x.1.2.1,x.2)) =
      iidSiteCoupling n (chosenSite hA (meshHorizon n (ε n) T)) := by
  let ν := chosenSite hA (meshHorizon n (ε n) T)
  have hh : (iidSiteCoupling n ν : Measure (Field n × WienerField n)).fst = fieldHaar n := by
    rw [iidSiteCoupling_fst, (chosenSite_spec hA _).1]
    rfl
  rw [fastDriverJoint_fastDriver, legalInitial_fast_marginal hl n, ← hh]
  unfold physicalKernel
  dsimp only [ν]
  exact Measure.disintegrate _ _

theorem physicalJoint_driver (hA : oneSiteStrongApprox) {ω : ℝ} {ρ : ProbabilityMeasure ℝ}
    {laws : Laws} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    (physicalJoint hA laws ε T n : Measure (DrivenSample n)).map Prod.snd =
      Measure.pi (fun _ : Site n => (wienerLaw : Measure WienerPath)) := by
  have h := congrArg (Measure.map (Prod.snd : Field n × WienerField n → _))
    (physicalJoint_fastDriver hA hl ε T n)
  have hp : Measurable (fun x : DrivenSample n => (x.1.2.1,x.2)) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  rw [Measure.map_map measurable_snd hp] at h
  exact h.trans ((iidSiteCoupling_snd n _).trans (by rw [(chosenSite_spec hA _).2.1]))

theorem physicalJoint_mesh_cost (hA : oneSiteStrongApprox) {ω : ℝ} {ρ : ProbabilityMeasure ℝ}
    {laws : Laws} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    let L := meshHorizon n (ε n) T
    ((∑ i : Site n, ∫⁻ x, gridSquared L (x.1.2.1 i, x.2 i)
      ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) / (n+3 : ℕ)) ≤
      ENNReal.ofReal (strongConstant hA * (1+Real.log (2+(L:ℝ)))^4) := by
  dsimp only
  rw [lifted_average_site_cost _ _ (physicalJoint_fastDriver hA hl ε T n) _ (measurable_gridSquared _)]
  exact (chosenSite_spec hA _).2.2

/-- Explicit outstanding estimates, all for one fixed, model-defined pair of paths.
The kernel, reference, slow marginal and common clock are already determined. -/
structure PhysicalEstimates (hA : oneSiteStrongApprox) (ω : ℝ) (laws : Laws)
    (ρ : ProbabilityMeasure ℝ) (T : ℝ) (hT : 0 ≤ T) (ε : ℕ → ℝ) (first : ℕ := 0) : Prop where
  pc : ∀ j : ℕ, first ≤ j → ∃ (C : ℝ) (Z : (n : ℕ) → DrivenSample n → ℝ≥0∞),
      (∀ n, AEMeasurable (Z n) (physicalJoint hA laws ε T n : Measure (DrivenSample n))) ∧
      (∀ n, ∀ᵐ x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n)), ∀ t ∈ Icc 0 T,
        ENNReal.ofReal ((catMode ω (ε n) x.1 t j -
          observe ω (physicalReference ω ε T hT n x t) (trigTest j))^2) ≤ Z n x) ∧
      (∀ n, (∫⁻ x, Z n x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤
        ENNReal.ofReal (C * H2Path.comparisonBudget (size n) (ε n) T))
  fixed : ∀ j : ℕ, first ≤ j → ∀ t : ℝ, t ∈ Ioc 0 T → ∀ r : ℝ, 0 < r →
      Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
        {x | r < |observe ω (physicalReference ω ε T hT n x t) (trigTest j) - heatMode ω ρ t j|}) atTop (𝓝 0)
  modulus : ∀ j : ℕ, first ≤ j → ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, (physicalJoint hA laws ε T n : Measure (DrivenSample n)) (modeModulusEvent T h r
        (fun x t => observe ω (physicalReference ω ε T hT n x t) (trigTest j))) ≤ η

def physical_mode_coupling (hA : oneSiteStrongApprox) {ω T α : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} {ε : ℕ → ℝ} (hα : 4 < α) (hT : 0 ≤ T)
    (hε : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α))
    (hl : legalInitial ω laws ρ) (H : PhysicalEstimates hA ω laws ρ T hT ε) :
    ModeCoupling ω laws ρ T ε DrivenSample := by
  refine modeCoupling_of_kernel_cost_grid hα hT hε WienerField (physicalKernel hA ε T)
    (physicalReference ω ε T hT) (fun j => H.pc j (Nat.zero_le j)) ?_ (fun j => H.modulus j (Nat.zero_le j))
  intro j t ht r hr
  rcases eq_or_lt_of_le ht.1 with rfl | hp
  · exact physical_fixed_at_zero hA hl ε T hT j r hr
  · exact H.fixed j (Nat.zero_le j) t ⟨hp,ht.2⟩ r hr

/-- The global target with the remaining physical estimates exposed in its type.
At T = 0 all original hypotheses suffice and the positive-time estimates are unused. -/
theorem cat_dynamic_lln_of_physical_estimates (hA : oneSiteStrongApprox)
    (estimate : ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, (hp : 0 < T) → ∀ ε : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) → PhysicalEstimates hA ω laws ρ T hp.le ε) :
    catDynamicLLNTarget := by
  apply cat_dynamic_lln_conditional
  intro ω hω laws ρ hl α hα T hT ε he
  rcases eq_or_lt_of_le hT with rfl | hp
  · exact supply_at_zero hl (fun n => (he n).1)
  · exact ⟨DrivenSample, inferInstance,
      ⟨physical_mode_coupling hA hα hp.le he hl (estimate ω hω laws ρ hl α hα T hp ε he)⟩⟩

end H2Path.Model

