import DynkinIntegrable
import DynkinRiemann

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace H2Path.Model.ResearchQuestion

def referenceCompensator {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    (τ : ℝ) (hτ : 0 ≤ τ) (t : ℝ) (b : WienerField n) : ℝ :=
  ∫ r in Icc 0 t, quadraticGenerator ω B (drivenPath ω ε z τ hτ r b)

def referenceMartingaleProcess {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    (τ : ℝ) (hτ : 0 ≤ τ) (t : ℝ) (b : WienerField n) : ℝ :=
  quadraticValue B (drivenPath ω ε z τ hτ t b) -
    quadraticValue B (drivenPath ω ε z τ hτ 0 b) - referenceCompensator ω ε z B τ hτ t b

theorem continuousOn_referenceCompensator {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ : ℝ} (hτ : 0 ≤ τ) (b : WienerField n) :
    ContinuousOn (fun t => referenceCompensator ω ε z B τ hτ t b) (Icc 0 τ) :=
  intervalIntegral.continuousOn_primitive_Icc (((continuous_quadraticGenerator ω B).comp_continuousOn
    (continuousOn_referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ)
      ).integrableOn_compact isCompact_Icc)

theorem continuousOn_referenceMartingaleProcess {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ : ℝ} (hτ : 0 ≤ τ) (b : WienerField n) :
    ContinuousOn (fun t => referenceMartingaleProcess ω ε z B τ hτ t b) (Icc 0 τ) :=
  (((continuous_quadraticValue B).comp_continuousOn (continuousOn_referenceState ω
    (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ)).sub continuousOn_const).sub
    (continuousOn_referenceCompensator ω ε z B hτ b)

theorem continuous_drivenPath_joint_at_time {n} (ω ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (r : ℝ) (hr : r ∈ Icc 0 τ) :
    Continuous (fun p : State n × WienerField n => drivenPath ω ε p.1 τ hτ r p.2) := by
  have ha (i : Site n) : Continuous (fun p : (State n × WienerField n) × ℝ =>
      wienerAngle ε p.1.2 p.2 i) := by unfold wienerAngle; fun_prop
  have H := continuous_referenceState_family ω (fun p : State n × WienerField n => wienerAngle ε p.2)
    (fun p => continuous_wienerAngle ε p.2) ha Prod.fst continuous_fst hτ
  exact H.comp (continuous_id.prodMk (continuous_const (y := (⟨r,hr⟩ : Icc 0 τ))))

/-- Riemann sums on the same deterministic interval give measurability jointly
in the initial physical state and the driving path. -/
theorem measurable_referenceCompensator_joint {n} (ω ε : ℝ) (B : BilinearForm n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Measurable (fun p : State n × WienerField n => referenceCompensator ω ε p.1 B τ hτ t p.2) := by
  apply measurable_of_tendsto_metrizable (f := fun m (p : State n × WienerField n) =>
    mesh t m * ∑ k ∈ Finset.range m,
      quadraticGenerator ω B (drivenPath ω ε p.1 τ hτ (k * mesh t m) p.2))
  · intro m
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro k hk
    have hkt := mesh_mem ht.1 (Nat.zero_lt_of_lt (Finset.mem_range.mp hk)) (Finset.mem_range.mp hk).le
    exact (continuous_quadraticGenerator ω B).measurable.comp
      (continuous_drivenPath_joint_at_time ω ε hτ _ ⟨hkt.1,hkt.2.trans ht.2⟩).measurable
  · apply tendsto_pi_nhds.mpr
    intro p
    let f := fun r => quadraticGenerator ω B (drivenPath ω ε p.1 τ hτ r p.2)
    have hc : ContinuousOn f (Icc 0 τ) := (continuous_quadraticGenerator ω B).comp_continuousOn
      (continuousOn_referenceState ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2) p.1 τ hτ)
    exact left_sum_converges ht.1 f (hc.mono (Icc_subset_Icc_right ht.2))

theorem integrable_referenceCompensator {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    (B : BilinearForm n) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Integrable (referenceCompensator ω ε z B τ hτ t) (siteWienerLaw n) := by
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z (continuous_quadraticGenerator ω B)
  have hm := (measurable_referenceCompensator_joint ω ε B hτ ht).comp
    (measurable_const (a := z) |>.prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable (C * volume.real (Icc 0 t))
  apply ae_of_all
  intro b
  apply norm_setIntegral_le_of_norm_le_const_ae' isCompact_Icc.measure_lt_top
  apply ae_of_all
  intro r hr
  exact hC _ (referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b)
    z τ hτ ⟨hr.1,hr.2.trans ht.2⟩)

theorem integrable_referenceMartingaleProcess {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    (B : BilinearForm n) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Integrable (referenceMartingaleProcess ω ε z B τ hτ t) (siteWienerLaw n) := by
  have H := (reference_observable_integral hω ε z hτ (continuous_quadraticValue B)).1
  exact ((H t ht).sub (H 0 ⟨le_rfl,hτ⟩)).sub (integrable_referenceCompensator hω ε z B hτ ht)

theorem referenceMartingaleProcess_sub {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (htτ : t ≤ τ) (b : WienerField n) :
    referenceMartingaleProcess ω ε z B τ hτ t b - referenceMartingaleProcess ω ε z B τ hτ s b =
      quadraticValue B (drivenPath ω ε z τ hτ t b) - quadraticValue B (drivenPath ω ε z τ hτ s b) -
        ∫ r in Icc s t, quadraticGenerator ω B (drivenPath ω ε z τ hτ r b) := by
  let f := fun r => quadraticGenerator ω B (drivenPath ω ε z τ hτ r b)
  have hc : ContinuousOn f (Icc 0 τ) := (continuous_quadraticGenerator ω B).comp_continuousOn
    (continuousOn_referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ)
  have h := intervalIntegral.integral_interval_sub_left (μ := volume)
    ((hc.mono (Icc_subset_Icc_right htτ)).intervalIntegrable_of_Icc (hs.trans hst))
    ((hc.mono (Icc_subset_Icc_right (hst.trans htτ))).intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_of_le (hs.trans hst),intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h
  change _ - _ - (∫ r in Icc 0 t, f r) - (_ - _ - (∫ r in Icc 0 s, f r)) =
    _ - _ - ∫ r in Icc s t, f r
  linarith only [h]

end H2Path.Model.ResearchQuestion
