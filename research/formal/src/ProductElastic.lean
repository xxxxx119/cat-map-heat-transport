import ProductObservable

noncomputable section
open Set
namespace H2Path.Model.ResearchQuestion

open private siteTurnOperator elastic_lipschitz_on_level smooth_rotationPart from DynkinElasticBudget

def productElastic {n} (ω : ℝ) (B D : BilinearForm n) (x : State n) : ℝ :=
  B x (elasticDrift ω x) * quadraticValue D x + quadraticValue B x * D x (elasticDrift ω x)

theorem productGenerator_decompose {n} (ω : ℝ) (B D : BilinearForm n) (x : State n) :
    productGenerator ω B D x = productElastic ω B D x + productRotation B D x := by
  unfold productGenerator productElastic productRotation quadraticGenerator rotationPart
  ring

private theorem smooth_value {n} (B : BilinearForm n) : ContDiff ℝ 1 (quadraticValue B) :=
  ((boundedForm B).contDiff.clm_apply contDiff_id).div_const 2

private theorem smooth_bracket {n} (B D : BilinearForm n) : ContDiff ℝ 1 (quadraticBracket B D) := by
  let q (A : BilinearForm n) (i : Site n) (x : State n) := A x (siteRotation i x)
  have hq (A : BilinearForm n) (i : Site n) : ContDiff ℝ 1 (q A i) :=
    (boundedForm A).contDiff.clm_apply (siteTurnOperator i).contDiff
  change ContDiff ℝ 1 (fun x => (1/2:ℝ)* ∑ i, q B i x * q D i x)
  apply contDiff_const.mul
  exact ContDiff.sum (fun i _ => (hq B i).mul (hq D i))

private theorem smooth_productElastic {n} (ω : ℝ) (B D : BilinearForm n) :
    ContDiff ℝ 1 (productElastic ω B D) := by
  have h (A : BilinearForm n) : ContDiff ℝ 1 (fun x => A x (elasticDrift ω x)) :=
    (boundedForm A).contDiff.clm_apply (elasticOperator n ω).contDiff
  exact ((h B).mul (smooth_value D)).add ((smooth_value B).mul (h D))

private theorem smooth_productRotation {n} (B D : BilinearForm n) :
    ContDiff ℝ 1 (productRotation B D) :=
  (((smooth_value B).mul (smooth_rotationPart D)).add ((smooth_value D).mul (smooth_rotationPart B))).add
    (smooth_bracket B D)

theorem product_elastic_budget {n} {ω : ℝ} (hω : 0 < ω) (z : State n) (B D : BilinearForm n)
    (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, totalEnergy ω x = totalEnergy ω z → ∀ h : ℝ, 0 ≤ h →
      |productValue B D (elasticStep ω h x) - productValue B D x - h * productElastic ω B D x| ≤ C*h^2 ∧
      |productRotation B D (elasticStep ω h x) - productRotation B D x| ≤ C*h := by
  obtain ⟨C,hC,HC⟩ := elastic_lipschitz_on_level hω z _ (smooth_productElastic ω B D)
  obtain ⟨K,_,HK⟩ := elastic_lipschitz_on_level hω z _ (smooth_productRotation B D)
  refine ⟨max C K,hC.trans (le_max_left ..),?_⟩
  intro x hx h hh
  refine ⟨?_,(HK x hx h hh).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh)⟩
  let A := productElastic ω B D
  let g (s : ℝ) := productValue B D (elasticStep ω s x) - s*A x
  have hd (s : ℝ) : HasDerivAt g (A (elasticStep ω s x)-A x) s := by
    have H := (quadratic_elastic_derivative ω B hB x s).mul (quadratic_elastic_derivative ω D hD x s)
    simpa only [g,A,productValue,productElastic,id,one_mul,Pi.sub_apply] using!
      H.sub ((hasDerivAt_id s).mul_const (A x))
  have hb (s : ℝ) (hs : s ∈ Ico 0 h) : ‖A (elasticStep ω s x)-A x‖ ≤ C*h :=
    (HC x hx s hs.1).trans (mul_le_mul_of_nonneg_left hs.2.le hC)
  have est := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
    hb h ⟨hh,le_rfl⟩
  have gz : g 0 = productValue B D x := by simp [g,elasticStep]
  rw [gz,Real.norm_eq_abs,sub_zero] at est
  change |productValue B D (elasticStep ω h x) - h*A x - productValue B D x| ≤ _ at est
  rw [sub_right_comm,mul_assoc,← sq] at est
  exact est.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg h))

end H2Path.Model.ResearchQuestion
