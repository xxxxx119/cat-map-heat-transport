import HeatBackwardExpansion
import HeatTest
import HeatReferenceClock
import HeatWeightedCost

noncomputable section
open Set MeasureTheory ProbabilityTheory Matrix
namespace H2Path.Model.ResearchQuestion

/-- The backward value for a terminal physical heat mode at microscopic time τ. -/
def heatModeValue {n} (ω : ℝ) (j : ℕ) (τ r : ℝ) (x : State n) : ℝ :=
  quadraticValue (heatEnergyForm ω (heatRemaining ω (terminalHeatMatrix n j) τ r)) x

theorem heatModeValue_terminal {n} (ω : ℝ) (j : ℕ) (τ : ℝ) (x : State n) :
    heatModeValue ω j τ τ x = observe ω x (trigTest j) := by
  simp only [heatModeValue,heatRemaining,sub_self,heatBackward_zero,terminalHeatMatrix_value]

theorem heatMode_conditionalMean {n} {ω : ℝ} (hω : 0 < ω) (ε : ℕ → ℝ) (he : 0 < ε n)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j : ℕ) (z : State n) :
    conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z =
      heatModeValue ω j ((size n)^2*t) 0 z := by
  let S := terminalHeatMatrix n j
  let τ := (size n)^2*t
  have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) ht.1
  have m := heat_first_mean hω he z (heatPairForm ω) (heatPairForm_symmetric ω)
    (heatCoeff ω S τ) (heatCoeffPrime ω S τ) (heatCoeff_derivative ω S τ) hτ
    (fun r _ => heatCoeff_cancel ω S (terminalHeatMatrix_symmetric n j) τ r) (show τ ∈ Icc 0 τ from ⟨hτ,le_rfl⟩)
  simp only [heatCoeff_value] at m
  change (∫ b, heatModeValue ω j τ τ (drivenPath ω (ε n) z τ hτ τ b) ∂siteWienerLaw n) =
    heatModeValue ω j τ 0 z at m
  rw [← m]
  unfold conditionalReferenceMean
  apply integral_congr_ae
  filter_upwards with b
  rw [heat_reference_horizon ω ε hT ht j (z,b),heatModeValue_terminal]
  rfl

end H2Path.Model.ResearchQuestion
