import ConditionalSlowLaw
import ConditionalQuadraticDynkin

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- The full initial physical state and the Brownian angles revealed by physical
time s generate the product filtration. -/
def jointPhysicalFiltration (n : ℕ) (e : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (State n × WienerField n)) where
  seq s := MeasurableSpace.prod inferInstance (physicalFiltration n e s)
  mono' := fun _ _ h => MeasurableSpace.prod_mono le_rfl ((physicalFiltration n e).mono h)
  le' _ := MeasurableSpace.prod_mono le_rfl ((physicalFiltration n e).le _)

def jointReferenceWindowFiltration (n : ℕ) (e : ℝ≥0) (τ : ℝ) :
    Filtration (Icc (0 : ℝ) τ) (inferInstance : MeasurableSpace (State n × WienerField n)) where
  seq s := jointPhysicalFiltration n e ⟨s.1,s.2.1⟩
  mono' := fun _ _ h => (jointPhysicalFiltration n e).mono h
  le' _ := (jointPhysicalFiltration n e).le _

/-- The martingale under the original independent initial-state and reference
Wiener laws, for its actual physical-time filtration including the initial state. -/
theorem slowLaw_reference_martingale {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    {e : ℝ≥0} (he : 0 < e) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Martingale (fun (t : Icc (0 : ℝ) τ) (p : State n × WienerField n) =>
        referenceMartingaleProcess ω e p.1 B τ hτ t p.2)
      (jointReferenceWindowFiltration n e τ) ((slowLaw laws n).prod (siteWienerLaw n)) := by
  let M := fun (t : Icc (0 : ℝ) τ) (p : State n × WienerField n) =>
    referenceMartingaleProcess ω e p.1 B τ hτ t p.2
  have ha (t : Icc (0 : ℝ) τ) :
      StronglyMeasurable[(jointReferenceWindowFiltration n e τ) t] (M t) :=
    stronglyMeasurable_referenceMartingaleProcess_joint ω e B hτ ⟨t,t.2.1⟩ t.2.2
  have hi (t : Icc (0 : ℝ) τ) : Integrable (M t) ((slowLaw laws n).prod (siteWienerLaw n)) :=
    integrable_slow_referenceMartingaleProcess hω hl e B hτ t.2
  refine ⟨ha,?_⟩
  intro s t hst
  apply prod_condExp_eq_of_sections ((referenceWindowFiltration n e τ).le s) (hi t) (hi s) (ha s)
  intro z
  exact (fixedInitial_reference_martingale hω he z B hB hτ).2 s t hst

/-- Conditional Dynkin formula with the original slow initial law. All fixed
times, including the degenerate interval, refer to the same horizon τ. -/
theorem slowLaw_conditional_quadratic_dynkin {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    {e : ℝ≥0} (he : 0 < e) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (htτ : t ≤ τ) :
    ((slowLaw laws n).prod (siteWienerLaw n))[fun p : State n × WienerField n =>
      quadraticValue B (drivenPath ω e p.1 τ hτ t p.2) - quadraticValue B (drivenPath ω e p.1 τ hτ s p.2) -
        ∫ r in Icc s t, quadraticGenerator ω B (drivenPath ω e p.1 τ hτ r p.2)
      | jointPhysicalFiltration n e ⟨s,hs⟩] =ᵐ[(slowLaw laws n).prod (siteWienerLaw n)] 0 := by
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let I (p : State n × WienerField n) := referenceDynkinIncrement ω e p.1 B τ hτ s t p.2
  change μ[I | jointPhysicalFiltration n e ⟨s,hs⟩] =ᵐ[μ] 0
  let M := fun r (p : State n × WienerField n) => referenceMartingaleProcess ω e p.1 B τ hτ r p.2
  have eqI : I = M t - M s := funext fun p => referenceDynkinIncrement_eq_sub ω e p.1 B hτ hs hst htτ p.2
  have hi : Integrable I μ := eqI ▸
    (integrable_slow_referenceMartingaleProcess hω hl e B hτ ⟨hs.trans hst,htτ⟩).sub
      (integrable_slow_referenceMartingaleProcess hω hl e B hτ ⟨hs,hst.trans htτ⟩)
  apply prod_condExp_eq_of_sections ((physicalFiltration n e).le ⟨s,hs⟩) hi
    (integrable_zero _ _ _) stronglyMeasurable_zero
  intro z
  exact fixedInitial_conditional_quadratic_dynkin hω he z B hB hτ ⟨s,hs⟩ hst htτ

end H2Path.Model.ResearchQuestion
