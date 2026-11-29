import DynkinTaylorStep
import DynkinElasticBudget
import DynkinMeshState

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- A single constant works on the whole fixed energy level and for every
nonnegative mesh width. There is no dependence on the random path or ε. -/
theorem quadratic_elastic_rotation_step {n} {ω : ℝ} (hω : 0 < ω) (z : State n)
    (B : BilinearForm n) (hs : ∀ x y, B x y = B y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (x : State n), totalEnergy ω x = totalEnergy ω z →
      |(∫ u, quadraticValue B (physicalMeshStep ω h x u)
          ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        quadraticValue B x - (h : ℝ) * quadraticGenerator ω B x| ≤ C*(h : ℝ)^2 := by
  obtain ⟨K,hK,hel⟩ := quadratic_elastic_budget hω z B hs
  obtain ⟨A,hA⟩ := bound_on_energy_level hω z (continuous_taylorRotationBudget B)
  have hA0 := (norm_nonneg (taylorRotationBudget B z)).trans (hA z rfl)
  refine ⟨A+2*K,by linarith,?_⟩
  intro h x hx
  have hh0 : 0 ≤ (h : ℝ) := h.coe_nonneg
  let y := elasticStep ω (h:ℝ) x
  let p := ∫ u, quadraticValue B (physicalMeshStep ω h x u)
      ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
  change |p - quadraticValue B x - ↑h * quadraticGenerator ω B x| ≤ _
  have hR := quadratic_gaussian_rotation_taylor_step B hs h y
  change |p - quadraticValue B y - ↑h * rotationPart B y| ≤ _ at hR
  have hy := (elasticStep_totalEnergy ω x (h:ℝ)).trans hx
  have hb := (le_abs_self (taylorRotationBudget B y)).trans (hA y hy)
  have h1 := hR.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg (h:ℝ)))
  obtain ⟨h2,h3⟩ := hel x hx h h.2
  have h4 := mul_le_mul_of_nonneg_left h3 hh0
  change |quadraticValue B y - quadraticValue B x - ↑h * (B x) (elasticDrift ω x)| ≤ _ at h2
  change ↑h * |rotationPart B y - rotationPart B x| ≤ _ at h4
  have h4' : |(h:ℝ) * (rotationPart B y - rotationPart B x)| ≤ K*(h:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg hh0]
    exact h4.trans_eq (by ring)
  change |p - quadraticValue B x - ↑h * (B x (elasticDrift ω x) + rotationPart B x)| ≤ _
  rw [abs_le] at h1 h2 h4' ⊢
  constructor <;> nlinarith only [h1.1,h1.2,h2.1,h2.2,h4'.1,h4'.2]
end H2Path.Model.ResearchQuestion
