import ProductConditionalTransfer
import ProductObservable

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

def referenceSquareIncrement {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    (τ : ℝ) (hτ : 0 ≤ τ) (s t : ℝ) (b : WienerField n) :=
  (referenceMartingaleProcess ω ε z B τ hτ t b - referenceMartingaleProcess ω ε z B τ hτ s b)^2

theorem measurable_referenceSquareIncrement_joint {n} (ω ε : ℝ) (B : BilinearForm n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    Measurable (fun p : State n × WienerField n => referenceSquareIncrement ω ε p.1 B τ hτ s t p.2) :=
  ((measurable_referenceMartingale_joint ω ε B hτ ht).sub
    (measurable_referenceMartingale_joint ω ε B hτ hs)).pow_const 2

theorem referenceSquareIncrement_bound {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (b : WienerField n)
    {C D : ℝ} (hC : ∀ x, totalEnergy ω x = totalEnergy ω z → ‖quadraticValue B x‖ ≤ C)
    (hD : ∀ x, totalEnergy ω x = totalEnergy ω z → ‖quadraticGenerator ω B x‖ ≤ D) :
    ‖referenceSquareIncrement ω ε z B τ hτ s t b‖ ≤ (C+C+D*volume.real (Icc s t))^2 := by
  have energy (r : ℝ) (hr : r ∈ Icc 0 τ) : totalEnergy ω (drivenPath ω ε z τ hτ r b) = totalEnergy ω z :=
    referenceState_totalEnergy _ _ _ _ _ hτ hr
  have hb : ‖referenceDynkinIncrement ω ε z B τ hτ s t b‖ ≤ C+C+D*volume.real (Icc s t) :=
    (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add
      (hC _ (energy t ⟨hs.trans hst,ht⟩)) (hC _ (energy s ⟨hs,hst.trans ht⟩))))
      (pathWindowIntegral_norm_bound ω ε z _ hτ hs ht b hD))
  rw [referenceSquareIncrement,← referenceDynkinIncrement_eq_sub ω ε z B hτ hs hst ht b,norm_pow]
  gcongr

theorem integrable_referenceSquareIncrement {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    (B : BilinearForm n) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    Integrable (referenceSquareIncrement ω ε z B τ hτ s t) (siteWienerLaw n) := by
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z (continuous_quadraticValue B)
  obtain ⟨D,hD⟩ := bound_on_energy_level hω z (continuous_quadraticGenerator ω B)
  have m := (measurable_referenceSquareIncrement_joint ω ε B hτ ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩).comp
    ((measurable_const (a:=z)).prodMk measurable_id)
  exact Integrable.of_bound m.aestronglyMeasurable _ (ae_of_all _ fun b =>
    referenceSquareIncrement_bound ω ε z B hτ hs hst ht b hC hD)

theorem integrable_slow_referenceSquareIncrement {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ) (B : BilinearForm n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    Integrable (fun p : State n × WienerField n => referenceSquareIncrement ω ε p.1 B τ hτ s t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  obtain ⟨C,hC⟩ := continuousObservable_shell_bound (n:=n) hω (continuous_quadraticValue B)
  obtain ⟨D,hD⟩ := continuousObservable_shell_bound hω (continuous_quadraticGenerator ω B)
  apply Integrable.of_bound (measurable_referenceSquareIncrement_joint ω ε B hτ ⟨hs,hst.trans ht⟩
    ⟨hs.trans hst,ht⟩).aestronglyMeasurable ((C+C+D*volume.real (Icc s t))^2)
  filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
  exact referenceSquareIncrement_bound ω ε p.1 B hτ hs hst ht p.2 (fun x hx => hC x (hx.trans hp))
    (fun x hx => hD x (hx.trans hp))

theorem square_condExp_of_centered {n} {ω : ℝ} (hω : 0 < ω) (e : ℝ≥0)
    (z : State n) (B : BilinearForm n)
    (center : ∀ x d (hd : 0 ≤ d), (∫ b, (referenceMartingaleProcess ω e x B d hd d b)^2 -
      pathWindowIntegral ω e x (quadraticBracket B B) d hd 0 d b ∂siteWienerLaw n) = 0)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    (siteWienerLaw n)[referenceSquareIncrement ω e z B τ hτ s t -
      pathWindowIntegral ω e z (quadraticBracket B B) τ hτ s t | physicalFiltration n e ⟨s,hs⟩]
      =ᵐ[siteWienerLaw n] 0 := by
  let S : ℝ≥0 := ⟨s,hs⟩
  have hd : 0 ≤ t-s := sub_nonneg.mpr hst
  apply condExp_restart_cost ω e S z hτ (hst.trans ht)
    (((measurable_referenceMartingale_joint ω e B hd ⟨hd,le_rfl⟩).pow_const 2).sub
      (measurable_pathWindowIntegral_joint ω e (continuous_quadraticBracket B B) hd le_rfl le_rfl))
    (fun x => center x (t-s) hd)
    ((integrable_referenceSquareIncrement hω e z B hτ hs hst ht).sub
      (integrable_pathWindowIntegral hω e z (continuous_quadraticBracket B B) hτ hs ht))
  intro b
  have HM := (referenceDynkinIncrement_eq_sub ω e z B hτ hs hst ht b).symm.trans
    (referenceDynkinIncrement_restart ω e S z B hτ hst ht b)
  exact congrArg₂ (fun u v : ℝ => u^2-v) HM
    (pathWindowIntegral_restart ω e S z (quadraticBracket B B) hτ hst ht b)

theorem equal_condExp_of_sub_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : μ[f-g | m] =ᵐ[μ] 0) : μ[f | m] =ᵐ[μ] μ[g | m] := by
  filter_upwards [(condExp_sub hf hg m).symm.trans h] with x hx
  exact sub_eq_zero.mp hx

end H2Path.Model.ResearchQuestion
