import DynkinFourthMoment
import DynkinDirectionalTaylor

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace H2Path.Model.ResearchQuestion

private theorem integrable_of_angle_growth {n} (v : ℝ≥0) (f : (Site n → ℝ) → ℝ)
    (hf : Continuous f) (hb : ∃ K : ℝ, ∀ ξ, ‖f ξ‖ ≤ K*(1+‖ξ‖^4)) :
    Integrable f (Measure.pi (fun _ : Site n => gaussianReal 0 v)) := by
  obtain ⟨K,hK⟩ := hb
  have hfour := gaussian_field_norm4_integrable n v
  exact (((integrable_const 1).add hfour).const_mul K).mono' hf.aestronglyMeasurable
    (ae_of_all _ hK)

theorem spinTaylorOne_integrable {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    Integrable (fun u => spinTaylorOne B u x) (Measure.pi (fun _ : Site n => gaussianReal 0 v)) :=
  integrable_of_angle_growth _ _ (continuous_spinTaylorOne B x) (spinTaylorOne_growth B x)

theorem spinTaylorThree_integrable {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    Integrable (fun u => spinTaylorThree B u x) (Measure.pi (fun _ : Site n => gaussianReal 0 v)) :=
  integrable_of_angle_growth _ _ (continuous_spinTaylorThree B x) (spinTaylorThree_growth B x)

theorem spinTaylorTwo_integrable {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    Integrable (fun u => spinTaylorTwo B u x) (Measure.pi (fun _ : Site n => gaussianReal 0 v)) := by
  simp_rw [spinTaylorTwo_eq_sum]
  apply integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (gaussian_field_mixed_integrable v i j).mul_const _

theorem integral_spinTaylorOne {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    (∫ u, spinTaylorOne B u x ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) = 0 :=
  gaussianField_integral_odd n v _ (spinTaylorOne_integrable B v x) (fun u => spinTaylorOne_neg B u x)

theorem integral_spinTaylorThree {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    (∫ u, spinTaylorThree B u x ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) = 0 :=
  gaussianField_integral_odd n v _ (spinTaylorThree_integrable B v x) (fun u => spinTaylorThree_neg B u x)

theorem integral_spinTaylorTwo {n} (B : BilinearForm n) (v : ℝ≥0) (x : State n) :
    (∫ u, spinTaylorTwo B u x ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) =
      (v : ℝ) * ∑ i, (B (siteRotation i x) (siteRotation i x) + B x (siteRotation i (siteRotation i x))) := by
  simp_rw [spinTaylorTwo_eq_sum]
  exact gaussian_field_integral_quadratic v _

end H2Path.Model.ResearchQuestion
