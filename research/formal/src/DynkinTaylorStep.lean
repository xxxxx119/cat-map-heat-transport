import DynkinSpinMoments

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace H2Path.Model.ResearchQuestion

open private continuous_rotateState_apply from H2Analysis.ReferenceMeasurable

def taylorRotationBudget {n : ℕ} (B : BilinearForm n) (x : State n) : ℝ :=
  size n * ‖boundedForm B‖ * ‖x‖^2

theorem continuous_taylorRotationBudget {n : ℕ} (B : BilinearForm n) :
    Continuous (taylorRotationBudget B) := by unfold taylorRotationBudget; fun_prop

/-- Integrate the third-degree Taylor expansion of the full physical quadratic
along the rotation in its random direction. The first and third terms are odd.
The independent site increments contract the second term to the generator. -/
theorem quadratic_gaussian_rotation_taylor_step {n : ℕ} (B : BilinearForm n)
    (hs : ∀ x y, B x y = B y x) (h : ℝ≥0) (x : State n) :
    |(∫ u, quadraticValue B (rotateState (fun i => -u i) x)
        ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        quadraticValue B x - (h:ℝ)*rotationPart B x| ≤ taylorRotationBudget B x * (h:ℝ)^2 := by
  let v := h/2
  let μ := Measure.pi (fun _ : Site n => gaussianReal 0 v)
  let f := fun u : Site n → ℝ => quadraticValue B (rotateState (fun i => -u i) x)
  let P := fun u => quadraticValue B x + spinTaylorOne B u x +
    spinTaylorTwo B u x/2 + spinTaylorThree B u x/6
  let K := 32 * ‖boundedForm B‖ * ‖x‖^2 / 24
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have fcont : Continuous f :=
    (continuous_quadraticValue B).comp
      (continuous_rotateState_apply (fun i => (continuous_apply i).neg) continuous_const)
  obtain ⟨D,hD⟩ := bound_on_energy_level (ω := 1) (by norm_num) x (continuous_quadraticValue B)
  have fint : Integrable f μ := by
    apply Integrable.of_bound (C := D) fcont.aestronglyMeasurable
    exact ae_of_all _ fun u => hD _ (totalEnergy_rotateState 1 _ _)
  have h1 := spinTaylorOne_integrable B v x
  have h2 := (spinTaylorTwo_integrable B v x).div_const 2
  have h3 := (spinTaylorThree_integrable B v x).div_const 6
  have h01 : Integrable (fun u => quadraticValue B x + spinTaylorOne B u x) μ :=
    (integrable_const _).add h1
  have h012 : Integrable (fun u => quadraticValue B x + spinTaylorOne B u x +
      spinTaylorTwo B u x/2) μ := h01.add h2
  have pInt : Integrable P μ := h012.add h3
  have hP : (∫ u, P u ∂μ) = quadraticValue B x + (h:ℝ)*rotationPart B x := by
    dsimp only [P]
    rw [integral_add h012 h3,integral_add h01 h2,integral_add (integrable_const _) h1,
      integral_div,integral_div]
    simp only [μ,integral_const,integral_spinTaylorOne,integral_spinTaylorThree,integral_spinTaylorTwo]
    simp [v,rotationPart]
    ring
  have hr (u : Site n → ℝ) : |f u - P u| ≤ K * ‖u‖^4 := by
    exact (physical_quadratic_taylor_three B hs u x).trans_eq (by dsimp [K]; ring)
  change |(∫ u, f u ∂μ)-quadraticValue B x-(h:ℝ)*rotationPart B x| ≤ _
  rw [sub_sub,←hP, ←integral_sub fint pInt]
  calc
    _ ≤ ∫ u, |f u - P u| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ u, K*‖u‖^4 ∂μ := integral_mono (fint.sub pInt).abs
      ((gaussian_field_norm4_integrable n v).const_mul K) hr
    _ = K*(∫ u : Site n → ℝ, ‖u‖^4 ∂μ) := integral_const_mul ..
    _ ≤ K * (size n * (3*(h:ℝ)^2/4)) :=
      mul_le_mul_of_nonneg_left (gaussian_field_norm_pow_four_le n h) hK
    _ = _ := by dsimp [K,taylorRotationBudget]; ring

end H2Path.Model.ResearchQuestion
