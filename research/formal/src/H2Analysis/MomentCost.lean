import H2Analysis.Cost
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped ENNReal Topology

namespace H2Path

noncomputable def comparisonBudget (N ε T : ℝ) : ℝ :=
  N^4 * ε * (1 + Real.log (2 + N^2*T/ε))^4

/-- The scalar uniform theorem at the chain sizes N = n+3, for any admissible sequence. -/
theorem admissible_budget_tendsto (α T : ℝ) (hα : 4 < α) (hT : 0 ≤ T)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ ((n+3 : ℕ):ℝ)^(-α)) :
    Tendsto (fun n => comparisonBudget ((n+3 : ℕ):ℝ) (ε n) T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨k,hk⟩ := pc_cost_uniform α hα T hT η hη
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := hk (n+3) (by omega) (ε n) (hε n).1 (hε n).2
  have he := (hε n).1
  change dist (comparisonBudget _ _ _) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact h
  · dsimp [comparisonBudget]
    positivity

/-- A measured pathwise majorant of the squared comparison errors and the PC mean-square
budget imply per-test time-uniform convergence in probability, on varying spaces. -/
theorem pc_second_moment_to_path_probability {I : Type*}
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (err : (n : ℕ) → Ω n → I → ℝ) (Z : (n : ℕ) → Ω n → ℝ≥0∞)
    (hZ : ∀ n, AEMeasurable (Z n) (μ n))
    (hmajor : ∀ n w t, ENNReal.ofReal ((err n w t)^2) ≤ Z n w)
    (α T C : ℝ) (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n ∧ ε n ≤ ((n+3 : ℕ):ℝ)^(-α))
    (hPC : ∀ n, (∫⁻ w, Z n w ∂μ n) ≤
       ENNReal.ofReal (C * comparisonBudget ((n+3 : ℕ):ℝ) (ε n) T)) :
    ∀ r : ℝ, 0 < r → Tendsto (fun n => μ n {w | ∃ t, r < |err n w t|}) atTop (𝓝 0) := by
  intro r hr
  have hr2 : 0 < r^2 := by positivity
  have hzero := admissible_budget_tendsto α T hα hT ε hε
  have hlim : Tendsto (fun n => ENNReal.ofReal
      ((C * comparisonBudget ((n+3 : ℕ):ℝ) (ε n) T) / r^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hzero.const_mul C).div_const (r^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro n
  calc
    _ ≤ μ n {w | ENNReal.ofReal (r^2) ≤ Z n w} := by
      apply measure_mono
      rintro w ⟨t, ht⟩
      have hsq : r^2 ≤ (err n w t)^2 := by
        nlinarith [sq_abs (err n w t), mul_nonneg (sub_nonneg.mpr ht.le)
          (add_nonneg (abs_nonneg (err n w t)) hr.le)]
      exact (ENNReal.ofReal_le_ofReal hsq).trans (hmajor n w t)
    _ ≤ (∫⁻ w, Z n w ∂μ n) / ENNReal.ofReal (r^2) :=
      meas_ge_le_lintegral_div (hZ n) ((ENNReal.ofReal_pos.mpr hr2).ne') ENNReal.ofReal_ne_top
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal ((C * comparisonBudget _ _ _) / r^2)
      rw [ENNReal.ofReal_div_of_pos hr2]
      exact ENNReal.div_le_div_right (hPC n) _
end H2Path

