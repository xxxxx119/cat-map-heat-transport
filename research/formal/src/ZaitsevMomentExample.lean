import H2Analysis.Model

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace H2Path.ResearchQuestion

private theorem shifted_square_le {y : ℝ} (hy : 0 ≤ y) (H : ℝ) :
    y^2 ≤ 2 * H^2 + 4 * Real.exp (y-H) := by
  by_cases h : y ≤ H
  · have hsq := pow_le_pow_left₀ hy h 2
    linarith [sq_nonneg H, Real.exp_pos (y-H)]
  · have hh := Real.pow_div_factorial_le_exp (y-H) (sub_nonneg.mpr (le_of_not_ge h)) 2
    norm_num at hh
    nlinarith [sq_nonneg (y-2*H)]

/-- The finite-horizon exponential bound supplies integrability and an explicit
second moment for the maximum on the same coupling. Set R = 1 + B/τ. -/
theorem zaitsev_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Δ : Ω → ℝ) (hm : Measurable Δ) (hΔ : ∀ x, 0 ≤ Δ x)
    {c τ R : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hR : 1 ≤ R)
    (hexp : (∫⁻ x, ENNReal.ofReal (Real.exp (c * Δ x / τ)) ∂μ) ≤ ENNReal.ofReal R) :
    Integrable (fun x => (Δ x)^2) μ ∧
    (∫⁻ x, ENNReal.ofReal ((Δ x)^2) ∂μ) ≤
      ENNReal.ofReal ((τ/c)^2 * (2 * (Real.log R)^2 + 4)) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let a := (τ/c)^2 * (2 * (Real.log R)^2)
  let b := (τ/c)^2 * 4 / R
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have point (x : Ω) : (Δ x)^2 ≤ a + b * Real.exp (c * Δ x / τ) := by
    have h := shifted_square_le (div_nonneg (mul_nonneg hc.le (hΔ x)) hτ.le)
      (Real.log R)
    rw [Real.exp_sub,Real.exp_log hRp] at h
    calc
      _ = (τ/c)^2 * (c * Δ x / τ)^2 := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg (τ/c))).trans_eq (by dsimp [a,b]; ring)
  have hmoment : (∫⁻ x, ENNReal.ofReal ((Δ x)^2) ∂μ) ≤
      ENNReal.ofReal ((τ/c)^2 * (2 * (Real.log R)^2 + 4)) := calc
    _ ≤ ∫⁻ x, ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (Real.exp (c * Δ x / τ)) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha (mul_nonneg hb (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (point x)
    _ = ENNReal.ofReal a + ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (Real.exp (c * Δ x / τ)) ∂μ := by
      rw [lintegral_add_left measurable_const,lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal R :=
      by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha (mul_nonneg hb hRp.le)]
      congr 1
      dsimp [a,b]
      field_simp
  exact ⟨⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg (Δ x))).2
      (hmoment.trans_lt ENNReal.ofReal_lt_top)⟩,hmoment⟩

end H2Path.ResearchQuestion

#print axioms H2Path.ResearchQuestion.zaitsev_second_moment
