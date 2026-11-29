import DynkinSplit
import DynkinIntegrable

noncomputable section
open Set

namespace H2Path.Model.ResearchQuestion

def rotationPart {n} (B : BilinearForm n) (x : State n) : ℝ :=
  (1/4 : ℝ) * ∑ i : Site n, (B (siteRotation i x) (siteRotation i x) +
    B x (siteRotation i (siteRotation i x)))

private def siteTurnOperator {n} (i : Site n) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap {
    toFun := siteRotation i
    map_add' := by
      intro x y
      ext j d <;> fin_cases d <;> by_cases h : j=i <;>
        simp [siteRotation,quarterTurn,h,eq_comm] <;> ring
    map_smul' := by
      intro c x
      ext j d <;> fin_cases d <;> by_cases h : j=i <;>
        simp [siteRotation,quarterTurn,h,eq_comm] }

private theorem smooth_rotationPart {n} (B : BilinearForm n) :
    ContDiff ℝ 1 (rotationPart B) := by
  unfold rotationPart
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  let J := siteTurnOperator i
  let L := boundedForm B
  change ContDiff ℝ 1 (fun x => L (J x) (J x) + L x (J (J x)))
  exact ((L.contDiff.comp J.contDiff).clm_apply J.contDiff).add
    (L.contDiff.clm_apply (J.contDiff.comp J.contDiff))

private theorem elastic_lipschitz_on_level {n} {ω : ℝ} (hω : 0 < ω) (z : State n)
    (f : State n → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, totalEnergy ω x = totalEnergy ω z → ∀ h : ℝ, 0 ≤ h →
      |f (elasticStep ω h x) - f x| ≤ C*h := by
  let D := fun x : State n => fderiv ℝ f x (elasticDrift ω x)
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_elasticDrift ω)
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hD
  refine ⟨C,(norm_nonneg _).trans (hC z rfl),?_⟩
  intro x hx h hh
  have hd (s : ℝ) : HasDerivAt (fun u => f (elasticStep ω u x)) (D (elasticStep ω s x)) s :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (elasticStep_hasDerivAt ω x s)
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := h) (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => hC _ ((elasticStep_totalEnergy ω x s).trans hx)) h ⟨hh,le_rfl⟩
  simpa only [elasticStep,zero_smul,NormedSpace.exp_zero,one_apply_eq_self,sub_zero,
    Real.norm_eq_abs] using H

theorem quadratic_elastic_derivative {n} (ω : ℝ) (B : BilinearForm n)
    (hsym : ∀ x y, B x y = B y x) (x : State n) (s : ℝ) :
    HasDerivAt (fun u => quadraticValue B (elasticStep ω u x))
      (B (elasticStep ω s x) (elasticDrift ω (elasticStep ω s x))) s := by
  have h := elasticStep_hasDerivAt ω x s
  have b := (((boundedForm B).hasFDerivAt.comp_hasDerivAt s h).clm_apply h).div_const 2
  change HasDerivAt _ ((B (elasticDrift ω _) (elasticStep ω s x) +
    B (elasticStep ω s x) (elasticDrift ω _)) / 2) _ at b
  rw [hsym (elasticDrift ω _) (elasticStep ω s x),add_self_div_two] at b
  exact b

theorem quadratic_elastic_budget {n} {ω : ℝ} (hω : 0 < ω) (z : State n) (B : BilinearForm n)
    (hsym : ∀ x y, B x y = B y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, totalEnergy ω x = totalEnergy ω z → ∀ h : ℝ, 0 ≤ h →
      |quadraticValue B (elasticStep ω h x) - quadraticValue B x - h * B x (elasticDrift ω x)|
          ≤ C*h^2 ∧
      |rotationPart B (elasticStep ω h x) - rotationPart B x| ≤ C*h := by
  let D := fun x : State n => B x (elasticDrift ω x)
  have hs : ContDiff ℝ 1 D := (boundedForm B).contDiff.clm_apply (elasticOperator n ω).contDiff
  obtain ⟨C,hC,H⟩ := elastic_lipschitz_on_level hω z D hs
  obtain ⟨K,hK,HK⟩ := elastic_lipschitz_on_level hω z _ (smooth_rotationPart B)
  refine ⟨max C K,hC.trans (le_max_left ..),?_⟩
  intro x hx h hh
  refine ⟨?_,(HK x hx h hh).trans (mul_le_mul_of_nonneg_right (le_max_right C K) hh)⟩
  let g := fun s => quadraticValue B (elasticStep ω s x) - s * D x
  have hd (s : ℝ) : HasDerivAt g (D (elasticStep ω s x) - D x) s := by
    simpa only [g,D,id,Pi.sub_apply,one_mul] using!
      (quadratic_elastic_derivative ω B hsym x s).sub ((hasDerivAt_id s).mul_const (D x))
  have hb (s : ℝ) (hs : s ∈ Ico 0 h) : ‖D (elasticStep ω s x) - D x‖ ≤ C*h :=
    (H x hx s hs.1).trans (mul_le_mul_of_nonneg_left hs.2.le hC)
  have hest := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
    hb h ⟨hh,le_rfl⟩
  have hzero : g 0 = quadraticValue B x := by simp [g,elasticStep]
  rw [hzero,Real.norm_eq_abs,sub_zero] at hest
  change |quadraticValue B (elasticStep ω h x) - h * B x (elasticDrift ω x) - quadraticValue B x| ≤ _ at hest
  rw [sub_right_comm, mul_assoc, ← sq] at hest
  exact hest.trans (mul_le_mul_of_nonneg_right (le_max_left C K) (sq_nonneg h))

end H2Path.Model.ResearchQuestion
