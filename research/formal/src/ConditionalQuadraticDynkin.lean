import ConditionalProduct
import ConditionalMean
import ConditionalPathIncrement
import ConditionalAdapted
import ConditionalNatural

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace H2Path.Model.ResearchQuestion

def referenceWindowFiltration (n : ℕ) (e : ℝ≥0) (τ : ℝ) :
    Filtration (Icc (0 : ℝ) τ) (inferInstance : MeasurableSpace (WienerField n)) where
  seq t := physicalFiltration n e ⟨t.1,t.2.1⟩
  mono' := fun _ _ h => (physicalFiltration n e).mono h
  le' _ := (physicalFiltration n e).le _

/-- Conditional Dynkin formula for the original fixed-horizon Wiener-driven solution. -/
theorem fixedInitial_conditional_quadratic_dynkin {n : ℕ} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0}
    (he : 0 < e) (z : State n) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ≥0) {t : ℝ} (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) :
    (siteWienerLaw n)[referenceDynkinIncrement ω e z B τ hτ s t | physicalFiltration n e s]
      =ᵐ[siteWienerLaw n] 0 := by
  let x := drivenPath ω (e:ℝ) z τ hτ s
  let d := t-(s:ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  let K := fun p : State n × WienerField n => referenceMartingaleProcess ω e p.1 B d hd d p.2
  let M := referenceMartingaleProcess ω (e:ℝ) z B τ hτ
  have mx : Measurable[physicalFiltration n e s] x :=
    measurable_drivenPath_from_history ω e s (measurable_const (a := z))
      (W := id) (measurable_stoppedWienerField_physical n e s) hτ ⟨s.2,hst.trans ht⟩ le_rfl
  have mK : Measurable K := measurable_referenceMartingale_joint ω e B hd ⟨hd,le_rfl⟩
  have hK : ∀ u, (∫ b, K (u,b) ∂siteWienerLaw n) = 0 :=
    referenceMartingale_centered hω (by exact_mod_cast he) B hB hd
  have inc_eq : referenceDynkinIncrement ω e z B τ hτ s t = fun b => K (x b,futureWienerField (s/e) b) :=
    funext (referenceDynkinIncrement_restart ω e s z B hτ hst ht)
  have diff_eq : referenceDynkinIncrement ω e z B τ hτ s t = M t - M s :=
    funext (referenceDynkinIncrement_eq_sub ω e z B hτ s.2 hst ht)
  have integr : Integrable (fun b => K (x b,futureWienerField (s/e) b)) (siteWienerLaw n) := by
    rw [← inc_eq,diff_eq]
    exact (integrable_referenceMartingaleProcess hω e z B hτ ⟨s.2.trans hst,ht⟩).sub
      (integrable_referenceMartingaleProcess hω e z B hτ ⟨s.2,hst.trans ht⟩)
  rw [inc_eq]
  exact centered_future_condExp (measurable_stoppedWienerField (s/e))
    (indepFun_stopped_futureWienerField n (s/e)) (futureWienerField_hasLaw n (s/e)) mx K mK hK integr

/-- The fixed-initial compensated physical quadratic observable is a martingale at every
pair of times in its fixed microscopic horizon, for the natural Wiener angle filtration. -/
theorem fixedInitial_reference_martingale {n : ℕ} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0}
    (he : 0 < e) (z : State n) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Martingale (fun t : Icc (0:ℝ) τ => referenceMartingaleProcess ω e z B τ hτ t)
      (referenceWindowFiltration n e τ) (siteWienerLaw n) := by
  let M := referenceMartingaleProcess ω (e:ℝ) z B τ hτ
  have sm (u : Icc (0:ℝ) τ) : StronglyMeasurable[referenceWindowFiltration n e τ u] (M u) :=
    stronglyMeasurable_referenceMartingaleProcess_physical ω e z B hτ ⟨u.1,u.2.1⟩ u.2.2
  have mi (u : Icc (0:ℝ) τ) : Integrable (M u) (siteWienerLaw n) :=
    integrable_referenceMartingaleProcess hω e z B hτ u.2
  refine ⟨sm,?_⟩
  intro s t hst
  let F := referenceWindowFiltration n e τ s
  have inc_eq : referenceDynkinIncrement ω e z B τ hτ s t = M t - M s :=
    funext (referenceDynkinIncrement_eq_sub ω e z B hτ s.2.1 hst t.2.2)
  have h := fixedInitial_conditional_quadratic_dynkin hω he z B hB hτ ⟨s.1,s.2.1⟩ hst t.2.2
  change (siteWienerLaw n)[referenceDynkinIncrement ω e z B τ hτ s t | F] =ᵐ[siteWienerLaw n] 0 at h
  rw [inc_eq] at h
  have hdiff := (condExp_sub (mi t) (mi s) F).symm.trans h
  rw [condExp_of_stronglyMeasurable ((referenceWindowFiltration n e τ).le s) (sm s) (mi s)] at hdiff
  filter_upwards [hdiff] with b hb
  exact sub_eq_zero.mp hb

end H2Path.Model.ResearchQuestion
