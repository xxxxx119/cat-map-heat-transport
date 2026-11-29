import H2Analysis.InitialModes
import H2Analysis.MeasurableCat

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace H2Path.Model

/-- Original-law supplier on the degenerate time interval. The reference path is
the common initial state. Its (nontrivial) concentration follows from legalInitial. -/
def initial_mode_coupling {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) :
    ModeCoupling ω laws ρ 0 ε Sample where
  joint := laws
  sample := fun _ => id
  reference := fun _ w _ => w.1
  sampleMeasurable := fun _ => measurable_id
  exactMarginal := by intro n; exact Measure.map_id
  badMeasurable := fun _ δ _ => measurableSet_badEvent ω (he _) 0 δ ρ
  comparison := by
    intro j r hr
    have hzero (n : ℕ) : (laws n : Measure (Sample n))
        (modeErrorEvent 0 r (fun w t => catMode ω (ε n) w t j -
          observe ω w.1 (trigTest j))) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [(hl.2.1 n).1] with w hw
      rintro ⟨t, ht, hh⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      simp [catMode, catState_zero ω (ε n) w hw.2, hr.le.not_gt] at hh
    simpa only [id_eq, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  refLimit := by
    intro j r hr
    simpa [modeErrorEvent] using
      initial_mode_probability hl j r hr

theorem supply_at_zero {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) :
    ∃ (Ω : ℕ → Type) (m : ∀ n, MeasurableSpace (Ω n)),
      Nonempty (@ModeCoupling ω laws ρ 0 ε Ω m) :=
  ⟨Sample, inferInstance, ⟨initial_mode_coupling hl he⟩⟩

theorem cat_dynamic_lln_at_zero {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (laws n : Measure (Sample n)) (badEvent ω (ε n) 0 δ ρ)) atTop (𝓝 0) :=
  cat_limit_from_mode_coupling (initial_mode_coupling hl he) δ hδ

end H2Path.Model

