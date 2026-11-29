import ProductConditionalTransfer
import ProductFixed

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

theorem fixedInitial_conditional_product_dynkin {n} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0}
    (he : 0 < e) (z : State n) (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    (hD : ∀ x y, D x y = D y x) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ≥0) {t : ℝ}
    (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) :
    (siteWienerLaw n)[fun b => productValue B D (drivenPath ω e z τ hτ t b) -
      productValue B D (drivenPath ω e z τ hτ s b) -
      ∫ r in Icc (s:ℝ) t, productGenerator ω B D (drivenPath ω e z τ hτ r b)
      | physicalFiltration n e s] =ᵐ[siteWienerLaw n] 0 :=
  conditional_observableDynkinIncrement hω e z (continuous_productValue B D)
    (continuous_productGenerator ω B D) (fun x d hd => fixedInitial_product_expectation hω
      (by exact_mod_cast he) x B D hB hD hd ⟨hd,le_rfl⟩) hτ s hst ht

theorem slowLaw_conditional_product_dynkin {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) {e : ℝ≥0}
    (he : 0 < e) (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    (hD : ∀ x y, D x y = D y x) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ) :
    ((slowLaw laws n).prod (siteWienerLaw n))[fun p : State n × WienerField n =>
      productValue B D (drivenPath ω e p.1 τ hτ t p.2) -
      productValue B D (drivenPath ω e p.1 τ hτ s p.2) -
      ∫ r in Icc s t, productGenerator ω B D (drivenPath ω e p.1 τ hτ r p.2)
      | jointPhysicalFiltration n e ⟨s,hs⟩] =ᵐ[(slowLaw laws n).prod (siteWienerLaw n)] 0 := by
  apply prod_condExp_eq_of_sections ((physicalFiltration n e).le ⟨s,hs⟩)
    (integrable_slow_observableDynkinIncrement hω hl e (continuous_productValue B D)
      (continuous_productGenerator ω B D) hτ ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩)
    (integrable_zero _ _ _) stronglyMeasurable_zero
  exact fun z => fixedInitial_conditional_product_dynkin hω he z B D hB hD hτ ⟨s,hs⟩ hst ht

end H2Path.Model.ResearchQuestion
