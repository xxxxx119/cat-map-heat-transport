import QuarticRotation
import ProductElastic
import ProductLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

theorem product_elastic_rotation_step {n} {ω : ℝ} (hω : 0 < ω) (z : State n)
    (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (x : State n), totalEnergy ω x = totalEnergy ω z →
      |(∫ u, productValue B D (physicalMeshStep ω h x u)
        ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        productValue B D x - (h:ℝ)*productGenerator ω B D x| ≤ C*(h:ℝ)^2 := by
  obtain ⟨R,hR,rot⟩ := product_gaussian_rotation_step hω z B D hB hD
  obtain ⟨K,hK,el⟩ := product_elastic_budget hω z B D hB hD
  refine ⟨R+2*K,by linarith,?_⟩
  intro h x hx
  have hh : 0 ≤ (h:ℝ) := h.coe_nonneg
  let y := elasticStep ω h x
  let p := ∫ u, productValue B D (physicalMeshStep ω h x u)
        ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
  have h1 := rot h y ((elasticStep_totalEnergy ω x h).trans hx)
  change |p - productValue B D y - (h:ℝ)*productRotation B D y| ≤ _ at h1
  obtain ⟨h2,h3⟩ := el x hx h h.2
  change |productValue B D y - productValue B D x - (h:ℝ)*productElastic ω B D x| ≤ _ at h2
  have h4 : |(h:ℝ)*(productRotation B D y-productRotation B D x)| ≤ K*(h:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left h3 hh).trans_eq (by ring)
  change |p - productValue B D x - (h:ℝ)*productGenerator ω B D x| ≤ _
  rw [productGenerator_decompose]
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> nlinarith only [h1.1,h1.2,h2.1,h2.2,h4.1,h4.2]

theorem fixedInitial_product_expectation {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (B D : BilinearForm n)
    (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    (∫ b, productValue B D (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n) =
      productValue B D z + ∫ r in Icc 0 t,
        ∫ b, productGenerator ω B D (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  obtain ⟨C,_,H⟩ := product_elastic_rotation_step hω z B D hB hD
  exact reference_expectation_of_mesh_step hω he z _ _ (continuous_productValue B D)
    (continuous_productGenerator ω B D) C (fun h _ => H h) hτ ht
end H2Path.Model.ResearchQuestion
