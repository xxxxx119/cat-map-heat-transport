import ConditionalCompensator
import FixedInitialQuadraticDynkin

noncomputable section
open MeasureTheory Set

namespace H2Path.Model.ResearchQuestion

attribute [local instance] Measure.Subtype.measureSpace

theorem integral_referenceCompensator {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    (B : BilinearForm n) {d : ℝ} (hd : 0 ≤ d) :
    (∫ b, referenceCompensator ω ε z B d hd d b ∂siteWienerLaw n) =
      ∫ r in Icc 0 d, ∫ b, quadraticGenerator ω B (drivenPath ω ε z d hd r b) ∂siteWienerLaw n := by
  let f (b : WienerField n) (r : Icc 0 d) := quadraticGenerator ω B (drivenPath ω ε z d hd r b)
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z (continuous_quadraticGenerator ω B)
  have hc : Continuous (Function.uncurry f) :=
    (continuous_quadraticGenerator ω B).comp (continuous_drivenPath ω ε z hd)
  have : IsFiniteMeasure (volume : Measure (Icc 0 d)) := by
    constructor
    change (Measure.comap Subtype.val (volume : Measure ℝ)) (univ : Set (Icc 0 d)) < ⊤
    rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe_subtype]
    exact isCompact_Icc.measure_lt_top
  have hi : Integrable (Function.uncurry f) ((siteWienerLaw n).prod volume) := by
    apply Integrable.of_bound hc.aestronglyMeasurable C
    exact ae_of_all _ fun ⟨b,r⟩ => hC _ (referenceState_totalEnergy _ _ _ _ _ hd r.property)
  calc
    _ = ∫ b, ∫ r : Icc 0 d, f b r ∂volume ∂siteWienerLaw n := by
      apply integral_congr_ae
      exact ae_of_all _ fun b => (integral_subtype measurableSet_Icc _).symm
    _ = ∫ r : Icc 0 d, ∫ b, f b r ∂siteWienerLaw n := integral_integral_swap hi
    _ = _ := integral_subtype measurableSet_Icc (fun r : ℝ =>
      ∫ b, quadraticGenerator ω B (drivenPath ω ε z d hd r b) ∂siteWienerLaw n)

theorem referenceMartingale_centered {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (B : BilinearForm n) (hB : ∀ x y, B x y = B y x) {d : ℝ} (hd : 0 ≤ d) (z : State n) :
    (∫ b, referenceMartingaleProcess ω ε z B d hd d b ∂siteWienerLaw n) = 0 := by
  have hf := (reference_observable_integral hω ε z hd (continuous_quadraticValue B)).1
  have ht : d ∈ Icc 0 d := ⟨hd,le_rfl⟩
  have h := (fixedInitialQuadraticDynkin_proved n ω ε hω he z B hB d hd d ht).2.2.2
  change (∫ b, quadraticValue B (drivenPath ω ε z d hd d b) ∂siteWienerLaw n) = _ at h
  let F (r : ℝ) (b : WienerField n) := quadraticValue B (drivenPath ω ε z d hd r b)
  change (∫ b, ((F d - F 0) - referenceCompensator ω ε z B d hd d) b ∂siteWienerLaw n) = 0
  have hdt : Integrable (F d) (siteWienerLaw n) := hf d ht
  have hzt : Integrable (F 0) (siteWienerLaw n) := hf 0 ⟨le_rfl,hd⟩
  rw [integral_sub' (hdt.sub hzt) (integrable_referenceCompensator hω ε z B hd ht),
    integral_sub' hdt hzt,integral_referenceCompensator hω]
  simp only [F,drivenPath,referenceState_initial,integral_const,probReal_univ,one_smul] at h ⊢
  linarith

theorem measurable_referenceMartingale_joint {n} (ω ε : ℝ) (B : BilinearForm n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Measurable (fun p : State n × WienerField n => referenceMartingaleProcess ω ε p.1 B τ hτ t p.2) :=
  (((continuous_quadraticValue B).comp (continuous_drivenPath_joint_at_time ω ε hτ t ht)).measurable.sub
    ((continuous_quadraticValue B).comp (continuous_drivenPath_joint_at_time ω ε hτ 0 ⟨le_rfl,hτ⟩)).measurable).sub
      (measurable_referenceCompensator_joint ω ε B hτ ht)

end H2Path.Model.ResearchQuestion
