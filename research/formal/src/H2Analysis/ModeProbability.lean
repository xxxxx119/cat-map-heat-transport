import H2Analysis.MomentCost
import H2Analysis.CatBridge

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace H2Path.Model

/-- Markov's inequality for a whole interval and changing probability spaces.
Only the integrated envelope need be measurably defined. -/
theorem path_error_probability_of_mean {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (T : ℝ) (X : (n : ℕ) → Ω n → ℝ → ℝ)
    (Z : (n : ℕ) → Ω n → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (Z n) (μ n))
    (hb : ∀ n, ∀ᵐ w ∂μ n, ∀ t ∈ Icc 0 T, ENNReal.ofReal ((X n w t)^2) ≤ Z n w)
    (hz : Tendsto (fun n => ∫⁻ w, Z n w ∂μ n) atTop (𝓝 0)) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => μ n (modeErrorEvent T r (X n))) atTop (𝓝 0) := by
  let b := ENNReal.ofReal (r^2)
  have hbp : b ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu : Tendsto (fun n => (∫⁻ w, Z n w ∂μ n) / b) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa only [zero_mul] using (ENNReal.Tendsto.mul_const hz (Or.inr (ENNReal.inv_ne_top.mpr hbp)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro n
  refine (measure_mono_ae ?_).trans (meas_ge_le_lintegral_div (hm n) hbp hbt)
  filter_upwards [hb n] with w hw
  rintro ⟨t,ht,h⟩
  have hr2 : r^2 ≤ (X n w t)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le h.le 2
  exact (ENNReal.ofReal_le_ofReal hr2).trans (hw t ht)

end H2Path.Model

