import ProductConditionalSquareKernel
import ProductSquareMean

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- Squared martingale increments and the bracket accumulated over the same physical
window have equal conditional expectations, for every deterministic initial state. -/
theorem fixedInitial_conditional_square_increment {n} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0}
    (he : 0 < e) (z : State n) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    Integrable (referenceSquareIncrement ω e z B τ hτ s t) (siteWienerLaw n) ∧
    Integrable (pathWindowIntegral ω e z (quadraticBracket B B) τ hτ s t) (siteWienerLaw n) ∧
    (siteWienerLaw n)[referenceSquareIncrement ω e z B τ hτ s t | physicalFiltration n e ⟨s,hs⟩]
      =ᵐ[siteWienerLaw n] (siteWienerLaw n)[pathWindowIntegral ω e z (quadraticBracket B B) τ hτ s t
        | physicalFiltration n e ⟨s,hs⟩] := by
  have hf := integrable_referenceSquareIncrement hω e z B hτ hs hst ht
  have hg := integrable_pathWindowIntegral hω e z (continuous_quadraticBracket B B) hτ hs ht
  exact ⟨hf,hg,equal_condExp_of_sub_zero hf hg (square_condExp_of_centered hω e z B
    (fun x _ hd => referenceSquare_centered hω he B hB hd x) hτ hs hst ht)⟩

/-- Original slow initial law, independent reference Wiener field and the filtration
that contains the initial physical state together with the angles up to the conditioning time. -/
theorem slowLaw_conditional_square_increment {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) {e : ℝ≥0}
    (he : 0 < e) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    Integrable (fun p : State n × WienerField n => referenceSquareIncrement ω e p.1 B τ hτ s t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) ∧
    Integrable (fun p : State n × WienerField n => pathWindowIntegral ω e p.1 (quadraticBracket B B) τ hτ s t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) ∧
    ((slowLaw laws n).prod (siteWienerLaw n))[fun p : State n × WienerField n =>
      referenceSquareIncrement ω e p.1 B τ hτ s t p.2 | jointPhysicalFiltration n e ⟨s,hs⟩]
      =ᵐ[(slowLaw laws n).prod (siteWienerLaw n)]
      ((slowLaw laws n).prod (siteWienerLaw n))[fun p : State n × WienerField n =>
        pathWindowIntegral ω e p.1 (quadraticBracket B B) τ hτ s t p.2 | jointPhysicalFiltration n e ⟨s,hs⟩] := by
  have hf := integrable_slow_referenceSquareIncrement hω hl e B hτ hs hst ht
  have hg := integrable_slow_pathWindowIntegral hω hl e (continuous_quadraticBracket B B) hτ hs ht
  refine ⟨hf,hg,equal_condExp_of_sub_zero hf hg ?_⟩
  apply prod_condExp_eq_of_sections ((physicalFiltration n e).le ⟨s,hs⟩) (hf.sub hg)
    (integrable_zero _ _ _) stronglyMeasurable_zero
  exact fun z => square_condExp_of_centered hω e z B (fun x _ hd => referenceSquare_centered hω he B hB hd x)
    hτ hs hst ht

end H2Path.Model.ResearchQuestion
