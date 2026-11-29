import H2Analysis.ModeProbability
import H2Analysis.WienerBudget

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology
namespace H2Path.Model

/-- Convert the dimensional response cost τ² times the mean per-site angle
envelope to a vanishing squared-observation envelope at fixed macroscopic T. -/
theorem response_mean_tendsto_of_angle_budget (hA : oneSiteStrongApprox)
    {ω α T : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ) (he : ∀ n,0 < ε n ∧ ε n ≤ (size n)^(-α))
    (Y : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hY : ∀ n, Y n ≤ C * ENNReal.ofReal (((size n)^2*T)^2) * physicalAngleMean hA laws ε T n) :
    Tendsto Y atTop (𝓝 0) := by
  have hz := physicalJoint_weighted_angle_mean_tendsto hA hl hα hT ε he
  let D := C * ENNReal.ofReal (T^2)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hu : Tendsto (fun n => D * (ENNReal.ofReal ((size n)^4)*physicalAngleMean hA laws ε T n))
      atTop (𝓝 0) := by simpa using ENNReal.Tendsto.const_mul hz (Or.inr hD)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro n
  refine (hY n).trans_eq ?_
  rw [show ((size n)^2*T)^2 = T^2 * (size n)^4 by ring, ENNReal.ofReal_mul (sq_nonneg T)]
  simp only [D, mul_assoc]

end H2Path.Model

