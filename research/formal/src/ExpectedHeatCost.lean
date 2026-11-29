import HeatVariance

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace H2Path.Model.ResearchQuestion

-- The process here is written directly on physicalReference and its physical-time filtration.
example {n} {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hω : 0 < ω)
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    Martingale (fun (s : Icc (0:ℝ) T) (p : State n × WienerField n) =>
      quadraticValue (heatEnergyForm ω (heatBackward (heatHamiltonian n ω) heatSiteMatrix
        (terminalHeatMatrix n j) ((size n)^2*T-(size n)^2*s.val)))
        (physicalReference ω ε T hT n ((p.1,0,0),p.2) s.val))
      (diffusiveHeatFiltration n (ε n).toNNReal T) ((slowLaw laws n).prod (siteWienerLaw n)) :=
  heatMode_martingale hω hl ε he hT j

-- The witness is precisely the fourth linear-probe moment of the original law.
example {ω K : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hω : 0 < ω)
    (hl : legalInitial ω laws ρ) (hK0 : 0 ≤ K)
    (hK : ∀ n (a : State n), (∀ z, (linearEval a z)^2 ≤ 2*totalEnergy ω z) →
      (∫ w : Sample n, |linearEval a w.1|^4 ∂(laws n : Measure (Sample n))) ≤ K)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j n : ℕ) :
    (∫ p : State n × WienerField n, (referenceTestValue ω ε T hT j t n p -
      (∫ b, referenceTestValue ω ε T hT j t n (p.1,b) ∂siteWienerLaw n))^2
      ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ 6*K/size n :=
  heatMode_diffusive_cost hω hl hK hK0 ε he hT ht j n

-- Obtain one uniform bound from the unmodified assumptions, with no analytic supply.
example {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ dualFourthBound ω laws K ∧ ∀ (ε : ℕ → ℝ), (∀ n, 0 < ε n) →
      ∀ (T t : ℝ) (hT : 0 ≤ T) (_ht : t ∈ Icc 0 T) (j n : ℕ),
        (∫ p : State n × WienerField n, (referenceTestValue ω ε T hT j t n p -
          conditionalReferenceMean (referenceTestValue ω ε T hT j t n) p.1)^2
          ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ 6*K/size n :=
  heatMode_cost_of_legalInitial hω hl

-- Original variance field, for the full original range of tests and times.
example {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, Tendsto (fun n =>
      ∫⁻ z, conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z ∂slowLaw laws n)
        atTop (𝓝 0) := referenceHydro_variance_proved hω hl ε he hT

end H2Path.Model.ResearchQuestion
