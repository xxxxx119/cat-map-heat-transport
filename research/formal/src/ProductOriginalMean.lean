import ProductConditionalFormula

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- Expected change of the product on any deterministic window under the original
slow initial law and its independent physical reference Wiener field. -/
theorem slowLaw_product_expectation {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    {e : ℝ≥0} (he : 0 < e) (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    (hD : ∀ x y, D x y = D y x) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ) :
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    (∫ p : State n × WienerField n, productValue B D (drivenPath ω e p.1 τ hτ t p.2) ∂μ) =
      (∫ p : State n × WienerField n, productValue B D (drivenPath ω e p.1 τ hτ s p.2) ∂μ) +
        ∫ p : State n × WienerField n, (∫ r in Icc s t,
          productGenerator ω B D (drivenPath ω e p.1 τ hτ r p.2)) ∂μ := by
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let F (r : ℝ) (p : State n × WienerField n) := productValue B D (drivenPath ω e p.1 τ hτ r p.2)
  let A (p : State n × WienerField n) := pathWindowIntegral ω e p.1 (productGenerator ω B D) τ hτ s t p.2
  let m := jointPhysicalFiltration n e ⟨s,hs⟩
  have hce := slowLaw_conditional_product_dynkin hω hl he B D hB hD hτ hs hst ht
  change μ[(F t - F s) - A | m] =ᵐ[μ] 0 at hce
  have hF (r : ℝ) (hr : r ∈ Icc 0 τ) : Integrable (F r) μ :=
    integrable_slow_stateObservable hω hl e (continuous_productValue B D) hτ hr
  have hA : Integrable A μ := integrable_slow_pathWindowIntegral hω hl e
    (continuous_productGenerator ω B D) hτ hs ht
  have ht' := hF t ⟨hs.trans hst,ht⟩
  have hs' := hF s ⟨hs,hst.trans ht⟩
  have H : (∫ p, ((F t - F s) - A) p ∂μ) = 0 := by
    rw [← integral_condExp ((jointPhysicalFiltration n e).le ⟨s,hs⟩),integral_congr_ae hce]
    simp
  rw [integral_sub' (ht'.sub hs') hA,integral_sub' ht' hs'] at H
  change (∫ p, F t p ∂μ) = (∫ p, F s p ∂μ) + ∫ p, A p ∂μ
  linarith

end H2Path.Model.ResearchQuestion
