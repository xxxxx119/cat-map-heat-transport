import HeatModeCenter
import HeatDiffusiveClock
import HeatWeightedMartingale

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- The backward heat mode of the actual physical reference, on the diffusive clock. -/
def heatModeProcess {n} (ω : ℝ) (ε : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T) (j : ℕ)
    (t : Icc (0 : ℝ) T) (p : State n × WienerField n) : ℝ :=
  heatModeValue ω j ((size n)^2*T) ((size n)^2*t.val)
    (physicalReference ω ε T hT n ((p.1,0,0),p.2) t.val)

theorem heatMode_martingale {n} {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) (he : 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    Martingale (heatModeProcess (n:=n) ω ε T hT j) (diffusiveHeatFiltration n (ε n).toNNReal T)
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  let e : ℝ≥0 := (ε n).toNNReal
  have heq : (e : ℝ) = ε n := Real.coe_toNNReal _ he.le
  have he' : 0 < e := Real.toNNReal_pos.mpr he
  let S := terminalHeatMatrix n j
  let τ := (size n)^2*T
  have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) hT
  have h := heat_slow_martingale hω hl he' (heatPairForm ω) (heatPairForm_symmetric ω)
    (heatCoeff ω S τ) (heatCoeffPrime ω S τ) (heatCoeff_derivative ω S τ) hτ
    (fun r _ => heatCoeff_cancel ω S (terminalHeatMatrix_symmetric n j) τ r)
  have H := martingale_heatClock (laws:=laws) (T:=T) h
  simp only [heatCoeff_value,heq] at H
  exact H

theorem heatModeProcess_zero {n} (ω : ℝ) (ε : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (p : State n × WienerField n) :
    heatModeProcess ω ε T hT j ⟨0,le_rfl,hT⟩ p = heatModeValue ω j ((size n)^2*T) 0 p.1 := by
  simp [heatModeProcess,physicalReference_zero]

theorem heatModeProcess_terminal {n} (ω : ℝ) (ε : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (p : State n × WienerField n) :
    heatModeProcess ω ε T hT j ⟨T,hT,le_rfl⟩ p = referenceTestValue ω ε T hT j T n p :=
  heatModeValue_terminal _ _ _ _

end H2Path.Model.ResearchQuestion
