import HeatModeProcess
import HeatWeightedSlowCost
import HeatIntegratedBracket

noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace H2Path.Model.ResearchQuestion

/-- Equality before the fourth-moment bound: the entire stochastic cost of the
backward mode is the product-Dynkin cross term on the same reference path. -/
theorem heatMode_cost_eq {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    {τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) :
    (∫ p : State n × WienerField n,
      (heatModeValue ω j τ τ (drivenPath ω ε p.1 τ hτ τ p.2) - heatModeValue ω j τ 0 p.1)^2
        ∂(slowLaw laws n).prod (siteWienerLaw n)) =
    ∫ r in Icc 0 τ, ∫ p : State n × WienerField n,
      quadraticBracket (heatEnergyForm ω (heatRemaining ω (terminalHeatMatrix n j) τ r))
        (heatEnergyForm ω (heatRemaining ω (terminalHeatMatrix n j) τ r)) (drivenPath ω ε p.1 τ hτ r p.2)
          ∂(slowLaw laws n).prod (siteWienerLaw n) := by
  let S := terminalHeatMatrix n j
  have h := heat_slow_cost hω hl he (heatPairForm ω) (heatPairForm_symmetric ω)
    (heatCoeff ω S τ) (heatCoeffPrime ω S τ) (heatCoeff_derivative ω S τ) hτ
    (fun r _ => heatCoeff_cancel ω S (terminalHeatMatrix_symmetric n j) τ r)
    (show τ ∈ Icc 0 τ from ⟨hτ,le_rfl⟩)
  simp only [heatCoeff_value,heatCoeff_bracket ω S (terminalHeatMatrix_symmetric n j)] at h
  exact h

/-- A bound for every time on the originally selected diffusive horizon, every
Fourier test and every positive noise scale, for the original slow law. -/
theorem heatMode_diffusive_cost {ω K : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K) (hK0 : 0 ≤ K)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j n : ℕ) :
    (∫ p : State n × WienerField n,
      (referenceTestValue ω ε T hT j t n p -
        conditionalReferenceMean (referenceTestValue ω ε T hT j t n) p.1)^2
          ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ 6*K/size n := by
  let S := terminalHeatMatrix n j
  let τ := (size n)^2*t
  have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) ht.1
  have obs (p : State n × WienerField n) : referenceTestValue ω ε T hT j t n p =
      heatModeValue ω j τ τ (drivenPath ω (ε n) p.1 τ hτ τ p.2) := by
    rw [heat_reference_horizon ω ε hT ht j p,heatModeValue_terminal]
    rfl
  simp only [heatMode_conditionalMean hω ε (he n) hT ht j,obs]
  rw [heatMode_cost_eq hω (he n) hl hτ j]
  calc
    _ ≤ K * hs S S := heat_integrated_bracket_le hω hl hK hK0 (ε n) hτ S (terminalHeatMatrix_symmetric n j)
    _ ≤ K * (6/size n) := mul_le_mul_of_nonneg_left (terminalHeatMatrix_hs_bound n j) hK0
    _ = _ := by ring

theorem heatMode_increment_cost {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K) (hK0 : 0 ≤ K)
    (ε : ℕ → ℝ) (he : ∀ k, 0 < ε k) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    (∫ p : State n × WienerField n, (heatModeProcess ω ε T hT j ⟨T,hT,le_rfl⟩ p -
      heatModeProcess ω ε T hT j ⟨0,le_rfl,hT⟩ p)^2 ∂(slowLaw laws n).prod (siteWienerLaw n))
      ≤ 6*K/size n := by
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  simpa only [heatModeProcess_zero,heatModeProcess_terminal,heatMode_conditionalMean hω ε (he n) hT ht j]
    using heatMode_diffusive_cost hω hl hK hK0 ε he hT ht j n

/-- A single fourth-moment witness supplied by the original legalInitial
assumptions works simultaneously at every scale, time, mode and chain size. -/
theorem heatMode_cost_of_legalInitial {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ dualFourthBound ω laws K ∧ ∀ (ε : ℕ → ℝ), (∀ n, 0 < ε n) →
      ∀ (T t : ℝ) (hT : 0 ≤ T) (_ht : t ∈ Icc 0 T) (j n : ℕ),
        (∫ p : State n × WienerField n, (referenceTestValue ω ε T hT j t n p -
          conditionalReferenceMean (referenceTestValue ω ε T hT j t n) p.1)^2
          ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ 6*K/size n := by
  obtain ⟨K,hK0,hK⟩ := legalInitial_dualFourthBound hl
  exact ⟨K,hK0,hK,fun ε he _ _ hT ht j n => heatMode_diffusive_cost hω hl hK hK0 ε he hT ht j n⟩

end H2Path.Model.ResearchQuestion
