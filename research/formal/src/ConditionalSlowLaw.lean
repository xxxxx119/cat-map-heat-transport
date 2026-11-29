import ConditionalCompensator
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
namespace H2Path.Model.ResearchQuestion

/-- Fubini over a measurable event, using its vertical sections. -/
private theorem setIntegral_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ p in S, f p ∂μ.prod ν) = ∫ x, ∫ y in Prod.mk x ⁻¹' S, f (x,y) ∂ν ∂μ := by
  classical
  rw [← integral_indicator hS,integral_prod _ (hf.indicator hS)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ y, S.indicator f (x,y) ∂ν) = ∫ y in Prod.mk x ⁻¹' S, f (x,y) ∂ν
  rw [← integral_indicator (hS.preimage measurable_prodMk_left)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases H : (x,y) ∈ S <;> simp [H]

/-- A conditional expectation on each deterministic initial fibre gives one for
the original product measure and the product of full initial and past information. -/
theorem prod_condExp_eq_of_sections {X Y : Type*} [mX : MeasurableSpace X] {m : MeasurableSpace Y}
    [mY : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : m ≤ mY)
    {f g : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (mg : StronglyMeasurable[mX.prod m] g)
    (hc : ∀ x, ν[fun y => f (x,y) | m] =ᵐ[ν] fun y => g (x,y)) :
    (μ.prod ν)[f | mX.prod m] =ᵐ[μ.prod ν] g := by
  have hle : mX.prod m ≤ mX.prod mY := MeasurableSpace.prod_mono le_rfl hm
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun _ _ _ => hg.integrableOn) _ mg.aestronglyMeasurable
  intro S hS _
  rw [setIntegral_sections (hle _ hS) hg,setIntegral_sections (hle _ hS) hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  have hmsection : MeasurableSet[m] (Prod.mk x ⁻¹' S) := @measurable_prodMk_left X Y mX m x _ hS
  calc
    _ = ∫ y in Prod.mk x ⁻¹' S, (ν[fun b => f (x,b) | m]) y ∂ν :=
      setIntegral_congr_ae (hm _ hmsection) <| (hc x).symm.mono (fun _ h _ => h)
    _ = _ := setIntegral_condExp hm hx hmsection

theorem slowLaw_ae_energy {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (n : ℕ) : ∀ᵐ z ∂slowLaw laws n, totalEnergy ω z = size n := by
  have H : Continuous (totalEnergy (n := n) ω) := by unfold totalEnergy energyAt; fun_prop
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun H.measurable measurable_const)).2
    (((hl.2.1 n).1).mono (fun _ hw => hw.1))

theorem slowWienerLaw_ae_energy {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (n : ℕ) :
    ∀ᵐ p ∂(slowLaw laws n).prod (siteWienerLaw n), totalEnergy ω p.1 = size n :=
  Measure.quasiMeasurePreserving_fst.ae (slowLaw_ae_energy hl n)

private theorem observable_bound_on_initial_shell {n} {ω : ℝ} (hω : 0 < ω)
    {f : State n → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, totalEnergy ω x = size n → ‖f x‖ ≤ C := by
  let r := Real.sqrt (2*size n)
  obtain ⟨C,H⟩ := (isCompact_closedBall (0 : State n) (max (r/ω) r)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 C,le_max_left ..,fun x hx => (H x ?_).trans (le_max_right ..)⟩
  simpa [Metric.mem_closedBall,r,hx] using norm_le_of_energy_eq hω x x rfl

/-- One deterministic bound on the martingale process, common to every time,
Wiener path and state on the original legal energy shell. -/
theorem referenceMartingaleProcess_shell_bound {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (ε : ℝ) (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K : ℝ, ∀ z : State n, totalEnergy ω z = size n → ∀ b : WienerField n, ∀ t ∈ Icc 0 τ,
      ‖referenceMartingaleProcess ω ε z B τ hτ t b‖ ≤ K := by
  obtain ⟨F,_,hF⟩ := observable_bound_on_initial_shell hω (continuous_quadraticValue B)
  obtain ⟨G,hG0,hG⟩ := observable_bound_on_initial_shell hω (continuous_quadraticGenerator ω B)
  refine ⟨F+F+G*τ,?_⟩
  intro z hz b t ht
  have H (u : ℝ) (hu : u ∈ Icc 0 τ) :
      totalEnergy ω (drivenPath ω ε z τ hτ u b) = size n :=
    (referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ hu).trans hz
  have hc : ‖referenceCompensator ω ε z B τ hτ t b‖ ≤ G*t := by
    calc
      _ ≤ G*volume.real (Icc 0 t) := by
        apply norm_setIntegral_le_of_norm_le_const_ae' isCompact_Icc.measure_lt_top
        exact ae_of_all _ fun u hu => hG _ (H u ⟨hu.1,hu.2.trans ht.2⟩)
      _ = _ := by rw [Real.volume_real_Icc_of_le ht.1, sub_zero]
  change ‖(_ - _) - _‖ ≤ _
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (hF _ (H t ht)) (hF _ (H 0 ⟨le_rfl,hτ⟩))))
    (hc.trans (mul_le_mul_of_nonneg_left ht.2 hG0)))

theorem integrable_slow_referenceMartingaleProcess {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℝ) (B : BilinearForm n) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Integrable (fun p : State n × WienerField n => referenceMartingaleProcess ω ε p.1 B τ hτ t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  have mF (u : ℝ) (hu : u ∈ Icc 0 τ) := (continuous_quadraticValue B).measurable.comp
    (continuous_drivenPath_joint_at_time ω ε hτ u hu).measurable
  obtain ⟨K,H⟩ := referenceMartingaleProcess_shell_bound hω ε B hτ
  apply Integrable.of_bound (((mF t ht).sub (mF 0 ⟨le_rfl,hτ⟩)).sub
    (measurable_referenceCompensator_joint ω ε B hτ ht)).aestronglyMeasurable K
  filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
  exact H p.1 hp p.2 t ht

/-- On the fixed finite time interval the actual process is also uniformly
integrable in the probabilistic L¹ sense, under the slow-state × Wiener law. -/
theorem uniformIntegrable_slow_referenceMartingaleProcess {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℝ) (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) :
    UniformIntegrable (fun (t : Icc (0 : ℝ) τ) (p : State n × WienerField n) =>
      referenceMartingaleProcess ω ε p.1 B τ hτ t p.2) 1 ((slowLaw laws n).prod (siteWienerLaw n)) := by
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let f := fun (t : Icc (0 : ℝ) τ) (p : State n × WienerField n) =>
    referenceMartingaleProcess ω ε p.1 B τ hτ t p.2
  obtain ⟨K,H⟩ := referenceMartingaleProcess_shell_bound hω ε B hτ
  let g := fun _ : State n × WienerField n => K
  have hg : MemLp g 1 μ := memLp_const _
  have HUI := uniformIntegrable_const (ι := Icc (0 : ℝ) τ) le_rfl (by norm_num) hg
  have hm (t) : AEStronglyMeasurable (f t) μ :=
    (integrable_slow_referenceMartingaleProcess hω hl ε B hτ t.property).aestronglyMeasurable
  have hb (t) : ∀ᵐ p ∂μ, ‖f t p‖ ≤ ‖g p‖ := by
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    exact (H p.1 hp p.2 t t.property).trans (le_abs_self K)
  refine ⟨HUI.unifIntegrable.ae_mono hm (fun t => (hb t).mono
    (fun _ h => eNorm_le_iff_norm_le.mpr h)),?_⟩
  exact lt_of_le_of_lt (iSup_le fun t => eLpNorm_mono_ae (hm t) (hb t)) hg.eLpNorm_lt_top

end H2Path.Model.ResearchQuestion
