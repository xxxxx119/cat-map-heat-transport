import ProductConditionalWindow

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

def observableDynkinIncrement {n} (ω ε : ℝ) (z : State n) (F G : State n → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (s t : ℝ) (b : WienerField n) :=
  F (drivenPath ω ε z τ hτ t b) - F (drivenPath ω ε z τ hτ s b) -
    pathWindowIntegral ω ε z G τ hτ s t b

theorem measurable_observableDynkinIncrement_joint {n} (ω ε : ℝ) {F G : State n → ℝ}
    (hF : Continuous F) (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 τ)
    (ht : t ∈ Icc 0 τ) : Measurable (fun p : State n × WienerField n =>
      observableDynkinIncrement ω ε p.1 F G τ hτ s t p.2) :=
  (((hF.comp (continuous_drivenPath_joint_at_time ω ε hτ t ht)).measurable.sub
    (hF.comp (continuous_drivenPath_joint_at_time ω ε hτ s hs)).measurable).sub
    (measurable_pathWindowIntegral_joint ω ε hG hτ hs.1 ht.2))

theorem integrable_observableDynkinIncrement {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {F G : State n → ℝ} (hF : Continuous F) (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ)
    (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    Integrable (observableDynkinIncrement ω ε z F G τ hτ s t) (siteWienerLaw n) := by
  have H := (reference_observable_integral hω ε z hτ hF).1
  exact ((H t ht).sub (H s hs)).sub (integrable_pathWindowIntegral hω ε z hG hτ hs.1 ht.2)

theorem integrable_slow_observableDynkinIncrement {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ) {F G : State n → ℝ}
    (hF : Continuous F) (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ)
    (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    Integrable (fun p : State n × WienerField n => observableDynkinIncrement ω ε p.1 F G τ hτ s t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) :=
  ((integrable_slow_stateObservable hω hl ε hF hτ ht).sub
    (integrable_slow_stateObservable hω hl ε hF hτ hs)).sub (integrable_slow_pathWindowIntegral hω hl ε hG hτ hs.1 ht.2)

theorem observableDynkinIncrement_centered {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {F G : State n → ℝ} (hF : Continuous F) (hG : Continuous G) {d : ℝ} (hd : 0 ≤ d)
    (h : (∫ b, F (drivenPath ω ε z d hd d b) ∂siteWienerLaw n) =
      F z + ∫ r in Icc 0 d, ∫ b, G (drivenPath ω ε z d hd r b) ∂siteWienerLaw n) :
    (∫ b, observableDynkinIncrement ω ε z F G d hd 0 d b ∂siteWienerLaw n) = 0 := by
  let V (r : ℝ) (b : WienerField n) := F (drivenPath ω ε z d hd r b)
  have HH := (reference_observable_integral hω ε z hd hF).1
  have hiD : Integrable (V d) (siteWienerLaw n) := HH d ⟨hd,le_rfl⟩
  have hiZ : Integrable (V 0) (siteWienerLaw n) := HH 0 ⟨le_rfl,hd⟩
  change (∫ b, ((V d - V 0) - pathWindowIntegral ω ε z G d hd 0 d) b ∂siteWienerLaw n) = 0
  rw [integral_sub' (hiD.sub hiZ) (integrable_pathWindowIntegral hω ε z hG hd le_rfl le_rfl),
    integral_sub' hiD hiZ,integral_pathWindowIntegral hω ε z hG hd le_rfl le_rfl]
  simp only [V,drivenPath,referenceState_initial,integral_const,probReal_univ,one_smul] at h ⊢
  linarith

theorem observableDynkinIncrement_restart {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) (F G : State n → ℝ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) (b : WienerField n) :
    observableDynkinIncrement ω e z F G τ hτ s t b = observableDynkinIncrement ω e
      (drivenPath ω e z τ hτ s b) F G (t-s) (sub_nonneg.mpr hst) 0 (t-s) (futureWienerField (s/e) b) := by
  let d := t-(s:ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  have eqt : (s:ℝ)+d = t := by dsimp [d]; ring
  have hend : (s:ℝ)+d ≤ τ := eqt.trans_le ht
  have R := fun r (hr : r ∈ Icc 0 d) => drivenPath_restart_window ω e s z hτ hd hend b hr
  have E := R d ⟨hd,le_rfl⟩
  have O := R 0 ⟨le_rfl,hd⟩
  rw [eqt] at E
  rw [add_zero] at O
  exact congrArg₂ (fun p q : ℝ => p-q) (congrArg₂ (fun x y => F x - F y) E O)
    (pathWindowIntegral_restart ω e s z G hτ hst ht b)

theorem conditional_observableDynkinIncrement {n} {ω : ℝ} (hω : 0 < ω) (e : ℝ≥0)
    (z : State n) {F G : State n → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hE : ∀ x d (hd : 0 ≤ d), (∫ b, F (drivenPath ω e x d hd d b) ∂siteWienerLaw n) =
      F x + ∫ r in Icc 0 d, ∫ b, G (drivenPath ω e x d hd r b) ∂siteWienerLaw n)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ≥0) {t : ℝ} (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) :
    (siteWienerLaw n)[observableDynkinIncrement ω e z F G τ hτ s t | physicalFiltration n e s]
      =ᵐ[siteWienerLaw n] 0 := by
  have hd : 0 ≤ t-s := sub_nonneg.mpr hst
  exact condExp_restart_cost ω e s z hτ (hst.trans ht)
    (measurable_observableDynkinIncrement_joint ω e hF hG hd ⟨le_rfl,hd⟩ ⟨hd,le_rfl⟩)
    (fun x => observableDynkinIncrement_centered hω e x hF hG hd (hE x _ hd))
    (integrable_observableDynkinIncrement hω e z hF hG hτ ⟨s.2,hst.trans ht⟩ ⟨s.2.trans hst,ht⟩)
    (observableDynkinIncrement_restart ω e s z F G hτ hst ht)

end H2Path.Model.ResearchQuestion
