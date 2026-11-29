import H2Analysis.WienerDriver
import H2Analysis.OrbitCovariance

/-! A product coupling has the correct marginals and a linear squared error. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace H2Path.Model

/-- Exact mean-square error against a centered independent coordinate. -/
theorem product_squared_error {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : A → ℝ} {G : D → ℝ} (hX : MemLp X 2 μ) (hG : MemLp G 2 ν)
    (hzero : (∫ d, G d ∂ν) = 0) :
    (∫ p : A × D, (X p.1 - G p.2)^2 ∂μ.prod ν) =
      (∫ a, (X a)^2 ∂μ) + variance G ν := by
  have hi : Integrable (fun p : A × D => (X p.1 - G p.2)^2) (μ.prod ν) :=
    ((hX.comp_fst ν).sub (hG.comp_snd μ)).integrable_sq
  have hGc (a : ℝ) : MemLp (fun d => a - G d) 2 ν := (memLp_const a).sub hG
  have hcond (a : ℝ) : (∫ d, (a - G d)^2 ∂ν) = a^2 + variance G ν := by
    have hvar := variance_eq_sub (hGc a)
    rw [variance_const_sub hG.aestronglyMeasurable] at hvar
    have he : (∫ d, a - G d ∂ν) = a := by
      rw [integral_sub (integrable_const _) (hG.integrable (by norm_num)), hzero]
      simp
    change variance G ν = (∫ d, (a-G d)^2 ∂ν) - (∫ d, a-G d ∂ν)^2 at hvar
    rw [he] at hvar
    linarith
  rw [integral_prod _ hi]
  simp only [hcond]
  rw [integral_add hX.integrable_sq (integrable_const _)]
  simp

/-- At any fixed time, independent Haar/Wiener sampling costs at least t/2 in
squared error for every square-integrable candidate depending only on the first sample. -/
theorem independent_wiener_squared_error {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {X : A → ℝ} (hX : MemLp X 2 μ) (t : ℝ≥0) :
    (∫ p : A × WienerPath, (X p.1 - p.2 t / Real.sqrt 2)^2
      ∂μ.prod (wienerLaw : Measure WienerPath)) = (∫ a, (X a)^2 ∂μ) + (t:ℝ)/2 := by
  let ν : Measure WienerPath := wienerLaw
  let B : WienerPath → ℝ := fun w => w t
  have hl : HasLaw B (gaussianReal 0 t) ν := wienerLaw_isBrownian.hasLaw_eval t
  have hB : MemLp B 2 ν := hl.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hv : variance B ν = (t:ℝ) := by
    rw [← variance_id_map hl.aemeasurable, hl.map_eq, variance_id_gaussianReal]
  have hz : (∫ w, B w ∂ν) = 0 := hl.integral_eq.trans integral_id_gaussianReal
  let G := fun w => (Real.sqrt 2)⁻¹ * B w
  have hG : MemLp G 2 ν := hB.const_mul _
  have h0 : (∫ w, G w ∂ν) = 0 := by simp [G, integral_const_mul, hz]
  have hvar : variance G ν = (t:ℝ)/2 := by
    rw [show variance G ν = _ from variance_const_mul _ _ _, hv, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  convert product_squared_error μ ν hX hG h0 using 1
  · simp only [ν, G, B, div_eq_mul_inv, mul_comm]
  · rw [hvar]

theorem independent_wiener_squared_error_lower {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {X : A → ℝ} (hX : MemLp X 2 μ) (t : ℝ≥0) :
    (t:ℝ)/2 ≤ ∫ p : A × WienerPath, (X p.1 - p.2 t / Real.sqrt 2)^2
      ∂μ.prod (wienerLaw : Measure WienerPath) := by
  rw [independent_wiener_squared_error μ hX t]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

/-- For the actual sum of K cat observables, independent sampling incurs
exactly K units of mean-square error. -/
theorem independent_cat_wiener_cost (K : ℕ) :
    (∫ p : Plane × WienerPath,
      ((∑ k ∈ Finset.range K, observable ((catMap^[k]) p.1)) - p.2 (K:ℝ≥0) / Real.sqrt 2)^2
      ∂(Measure.pi (fun _ : Fin 2 => coordinateHaar)).prod (wienerLaw : Measure WienerPath))
      = (K:ℝ) := by
  let μ := Measure.pi (fun _ : Fin 2 => coordinateHaar)
  let X := fun y : Plane => ∑ k ∈ Finset.range K, observable ((catMap^[k]) y)
  have hX : MemLp X 2 μ := by
    apply memLp_finsetSum
    intro k _
    have hm : Measurable (fun y : Plane => observable ((catMap^[k]) y)) := by
      have ho : Measurable observable := by unfold observable; fun_prop
      exact ho.comp (measurable_catMap.iterate k)
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => Real.abs_sin_le_one _)
  have hS : (∫ y, (X y)^2 ∂μ) = (K:ℝ)/2 := by
    simpa [X, μ, div_eq_mul_inv] using haar_weighted_orbit_second_moment (Finset.range K) (fun _ => 1)
  change (∫ p : Plane × WienerPath, (X p.1 - p.2 (K:ℝ≥0) / Real.sqrt 2)^2 ∂μ.prod _) = (K:ℝ)
  rw [independent_wiener_squared_error μ hX, hS]
  push_cast
  ring

/-- The independent product violates every fixed logarithmic fourth-power
budget for all sufficiently large block sizes, already at the terminal time. -/
theorem independent_cat_wiener_exceeds_log_fourth (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ K : ℕ in atTop, C * (1 + Real.log (2+(K:ℝ)))^4 <
      ∫ p : Plane × WienerPath,
        ((∑ k ∈ Finset.range K, observable ((catMap^[k]) p.1)) - p.2 (K:ℝ≥0) / Real.sqrt 2)^2
        ∂(Measure.pi (fun _ : Fin 2 => coordinateHaar)).prod (wienerLaw : Measure WienerPath) := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x)^4 / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hm : Tendsto (fun x : ℝ => (16*C) * ((Real.log x)^4 / x)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (16*C)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hm.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨N, hN⟩ := exists_nat_ge (max b (max (Real.exp 1) 4))
  filter_upwards [eventually_ge_atTop N] with K hK
  rw [independent_cat_wiener_cost]
  let x : ℝ := 2+K
  have hmax : max b (max (Real.exp 1) 4) ≤ (K:ℝ) := hN.trans (by exact_mod_cast hK)
  have hbK := (le_max_left _ _).trans hmax
  have heK := (le_max_left (Real.exp 1) 4).trans ((le_max_right _ _).trans hmax)
  have h4K := (le_max_right (Real.exp 1) 4).trans ((le_max_right _ _).trans hmax)
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx).mpr (by dsimp [x]; linarith)
  have hsm := hb x (by dsimp [x]; linarith)
  rw [← mul_div_assoc, div_lt_iff₀ hx] at hsm
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log x)
    (by linarith : 1+Real.log x ≤ 2*Real.log x) 4
  change C * (1+Real.log x)^4 < (K:ℝ)
  calc
    _ ≤ C * (2*Real.log x)^4 := mul_le_mul_of_nonneg_left hp hC
    _ = (16*C)*(Real.log x)^4 := by ring
    _ < (1/2)*x := hsm
    _ ≤ (K:ℝ) := by dsimp [x]; linarith

end H2Path.Model
