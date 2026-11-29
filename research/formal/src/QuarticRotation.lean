import QuarticRotationTaylor
import ProductObservable

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

open private continuous_rotateState_apply from H2Analysis.ReferenceMeasurable

private theorem spinOne_sum {n} (B : BilinearForm n) (u : Site n → ℝ) (x : State n) :
    spinTaylorOne B u x = ∑ i, u i * B x (siteRotation i x) := by
  change B x (directionalSpin u x) = _
  simp [directionalSpin_sum,map_sum,smul_eq_mul]

private theorem spinOne_prod_sum {n} (B D : BilinearForm n) (u : Site n → ℝ) (x : State n) :
    spinTaylorOne B u x * spinTaylorOne D u x = ∑ i, ∑ j,
      (u i*u j)*(B x (siteRotation i x) * D x (siteRotation j x)) := by
  simp only [spinOne_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem gaussian_spin_product {n} (B D : BilinearForm n) (x : State n) (v : ℝ≥0) :
    Integrable (fun u => spinTaylorOne B u x * spinTaylorOne D u x)
        (Measure.pi (fun _ : Site n => gaussianReal 0 v)) ∧
    (∫ u, spinTaylorOne B u x * spinTaylorOne D u x ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) =
      (v:ℝ)* ∑ i, B x (siteRotation i x)*D x (siteRotation i x) := by
  simp_rw [spinOne_prod_sum]
  refine ⟨?_,gaussian_field_integral_quadratic v _⟩
  apply integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (gaussian_field_mixed_integrable v i j).mul_const _

private theorem productRotation_even_error {n} (B D : BilinearForm n)
    (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x) (x : State n) (u : Site n → ℝ) :
    let f := fun v : Site n → ℝ => productValue B D (rotateState (fun i => -v i) x)
    let p := productSpinJet (quadraticSpinJet B u x) (quadraticSpinJet D u x)
    |(f u + f (-u))/2 - (productValue B D x + p 2/2)| ≤ productTaylorBudget B D x * ‖u‖^4/24 := by
  let p := fun v => productSpinJet (quadraticSpinJet B v x) (quadraticSpinJet D v x)
  let f := fun v : Site n → ℝ => productValue B D (rotateState (fun i => -v i) x)
  let K := productTaylorBudget B D x * ‖u‖^4/24
  have Hp (v : Site n → ℝ) : |f v - (p v 0 + p v 1 + p v 2/2 + p v 3/6)| ≤
      productTaylorBudget B D x * ‖v‖^4/24 := quartic_rotation_taylor_three B D hB hD v x
  have h2 (L : BilinearForm n) : spinTaylorTwo L (-u) x = spinTaylorTwo L u x := by
    simp only [spinTaylorTwo_eq_sum,Pi.neg_apply,neg_mul_neg]
  have p₁ : p (-u) 1 = -p u 1 := by
    simp only [p,productSpinJet,quadraticSpinJet,spinTaylorOne_neg]; ring
  have p₂ : p (-u) 2 = p u 2 := by
    simp only [p,productSpinJet,quadraticSpinJet,spinTaylorOne_neg,h2,neg_mul_neg]
  have p₃ : p (-u) 3 = -p u 3 := by
    simp only [p,productSpinJet,quadraticSpinJet,spinTaylorOne_neg,spinTaylorThree_neg,h2]; ring
  have Hp' := Hp (-u)
  rw [p₁,p₂,p₃,norm_neg] at Hp'
  change |f (-u) - (productValue B D x + -p u 1 + p u 2/2 + -p u 3/6)| ≤ K at Hp'
  have Hp₀ : |f u - (productValue B D x + p u 1 + p u 2/2 + p u 3/6)| ≤ K := Hp u
  change |(f u+f (-u))/2-(productValue B D x + p u 2/2)| ≤ K
  rw [abs_le] at Hp₀ Hp' ⊢
  constructor <;> linarith only [Hp₀.1,Hp₀.2,Hp'.1,Hp'.2]

private theorem productRotation_half_second {n} (B D : BilinearForm n) (x : State n) (h : ℝ≥0) :
    let p := fun u => productSpinJet (quadraticSpinJet B u x) (quadraticSpinJet D u x) 2/2
    let μ := Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
    Integrable p μ ∧ (∫ u, p u ∂μ) = (h:ℝ)*productRotation B D x := by
  let v := h/2
  let μ := Measure.pi (fun _ : Site n => gaussianReal 0 v)
  let c := fun u => spinTaylorOne B u x * spinTaylorOne D u x
  let b := fun u => spinTaylorTwo B u x * quadraticValue D x
  let d := fun u => quadraticValue B x * spinTaylorTwo D u x
  have hiB : Integrable b μ := (spinTaylorTwo_integrable B v x).mul_const _
  have hiD : Integrable d μ := (spinTaylorTwo_integrable D v x).const_mul _
  obtain ⟨hiC,hc⟩ := gaussian_spin_product B D x v
  have hiC' : Integrable (fun u => 2*c u) μ := hiC.const_mul 2
  change Integrable (fun u => (b u+2*c u+d u)/2) μ ∧ _ 
  refine ⟨((hiB.add hiC').add hiD).div_const 2,?_⟩
  change (∫ u,(b u+2*c u+d u)/2 ∂μ) = _
  have hiBC : Integrable (fun u => b u+2*c u) μ := hiB.add hiC'
  rw [integral_div,integral_add hiBC hiD,integral_add hiB hiC']
  simp only [μ,c,b,d,integral_mul_const,integral_const_mul,integral_spinTaylorTwo,hc]
  simp only [productRotation,rotationPart,quadraticBracket,v,NNReal.coe_div,NNReal.coe_ofNat]
  ring

set_option maxHeartbeats 1000000 in
/-- Uniform one-step estimate for the product of the two physical quadratic
observables under the same Gaussian rotation, at every nonnegative width. -/
theorem product_gaussian_rotation_step {n} {ω : ℝ} (hω : 0 < ω) (z : State n)
    (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (x : State n), totalEnergy ω x = totalEnergy ω z →
      |(∫ u, productValue B D (rotateState (fun i => -u i) x)
            ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) - productValue B D x -
        (h:ℝ)*productRotation B D x| ≤ C*(h:ℝ)^2 := by
  have hcont : Continuous (productTaylorBudget B D) := by unfold productTaylorBudget; fun_prop
  obtain ⟨K,hK⟩ := bound_on_energy_level hω z hcont
  have K0 := (norm_nonneg (productTaylorBudget B D z)).trans (hK _ rfl)
  refine ⟨K/24 * size n * 3/4,by unfold size; positivity,?_⟩
  intro h x hx
  let μ := Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
  let f := fun u : Site n → ℝ => productValue B D (rotateState (fun i => -u i) x)
  let f₂ := fun u => (f u+f (-u))/2
  let p := fun u => productSpinJet (quadraticSpinJet B u x) (quadraticSpinJet D u x) 2/2
  let Q := fun u => productValue B D x + p u
  obtain ⟨R,hR⟩ := bound_on_energy_level hω z (continuous_productValue B D)
  have fc : Continuous f := (continuous_productValue B D).comp
    (continuous_rotateState_apply (fun i => (continuous_apply i).neg) continuous_const)
  have fi : Integrable f μ := Integrable.of_bound fc.aestronglyMeasurable R
    (ae_of_all _ (fun u => hR _ ((totalEnergy_rotateState ω _ _).trans hx)))
  have m := gaussianField_neg_preserving n (h/2)
  have fineg : Integrable (fun u => f (-u)) μ := m.integrable_comp_of_integrable fi
  have fi₂ : Integrable f₂ μ := (fi.add fineg).div_const 2
  have ref : (∫ u, f₂ u ∂μ) = ∫ u, f u ∂μ := by
    have H := m.hasLaw.integral_comp fi.aestronglyMeasurable
    change (∫ u, f (-u) ∂μ) = ∫ u, f u ∂μ at H
    simp only [f₂,integral_div,integral_add fi fineg,H]
    ring
  obtain ⟨pi,ep⟩ := productRotation_half_second B D x h
  change Integrable p μ at pi
  change (∫ u,p u ∂μ) = _ at ep
  have qi : Integrable Q μ := (integrable_const _).add pi
  have eqQ : (∫ u, Q u ∂μ) = productValue B D x + (h:ℝ)*productRotation B D x := by
    change (∫ u,productValue B D x + p u ∂μ) = _
    rw [integral_add (integrable_const (productValue B D x)) pi,integral_const,probReal_univ,one_smul,ep]
  have hb (u : Site n → ℝ) : |f₂ u - Q u| ≤ K/24*‖u‖^4 := by
    refine (productRotation_even_error B D hB hD x u).trans ?_
    have H := (le_abs_self _).trans (hK x hx)
    linarith only [mul_le_mul_of_nonneg_right H (pow_nonneg (norm_nonneg u) 4)]
  change |(∫ u, f u ∂μ) - productValue B D x - _| ≤ _
  rw [sub_sub,←ref,←eqQ,←integral_sub fi₂ qi]
  calc
    _ ≤ ∫ u, |f₂ u-Q u| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ u : Site n → ℝ, K/24*‖u‖^4 ∂μ := integral_mono (fi₂.sub qi).abs
      ((gaussian_field_norm4_integrable n (h/2)).const_mul _) hb
    _ = K/24*(∫ u : Site n → ℝ, ‖u‖^4 ∂μ) := integral_const_mul ..
    _ ≤ K/24*(size n*(3*(h:ℝ)^2/4)) := mul_le_mul_of_nonneg_left (gaussian_field_norm_pow_four_le n h) (by positivity)
    _ = _ := by ring

end H2Path.Model.ResearchQuestion
