import DynkinIncrements

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

theorem gaussianReal_integral_pow_two (v : ℝ≥0) :
    (∫ x : ℝ,x^2 ∂gaussianReal 0 v) = (v : ℝ) := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    (variance_fun_id_gaussianReal (μ := 0) (v := v))

private theorem gaussianReal_third_fourth (v : ℝ≥0) :
    (∫ x : ℝ,x^3 ∂gaussianReal 0 v) = 0 ∧
    (∫ x : ℝ,x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let a : ℝ := v
  let f := fun t : ℝ => Real.exp (a*t^2/2)
  have hD (x : ℝ) : HasDerivAt f (a*x*f x) x := by
    convert! ((((hasDerivAt_pow 2 x).const_mul a).div_const (2 : ℝ)).exp) using 1
    dsimp [f]
    ring
  let d1 := fun t : ℝ => a*t*f t
  let d2 := fun t : ℝ => (a + a^2*t^2)*f t
  let d3 := fun t : ℝ => (3*a^2*t + a^3*t^3)*f t
  have h1 : deriv f = d1 := funext fun x => (hD x).deriv
  have h2 (x : ℝ) : HasDerivAt d1 (d2 x) x := by
    convert! (((hasDerivAt_id x).const_mul a).mul (hD x)) using 1
    dsimp [d2]
    ring
  have h3 (x : ℝ) : HasDerivAt d2 (d3 x) x := by
    convert! ((((hasDerivAt_pow 2 x).const_mul (a^2)).const_add a).mul (hD x)) using 1
    dsimp [d3]
    ring
  have h4 : HasDerivAt d3 (3*a^2) 0 := by
    convert! ((((hasDerivAt_id (0:ℝ)).const_mul (3*a^2)).add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul (a^3))).mul (hD 0)) using 1
    simp [f]
  have mom (k : ℕ) : (∫ x : ℝ,x^k ∂gaussianReal 0 v) = iteratedDeriv k f 0 := by
    have he : mgf (fun x : ℝ => x) (gaussianReal 0 v) = f := by
      rw [mgf_fun_id_gaussianReal]; simp [f,a]
    rw [← he, iteratedDeriv_mgf_zero (by simp)]
    rfl
  have hi2 : iteratedDeriv 2 f = d2 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,h1]
    exact funext fun x => (h2 x).deriv
  have hi3 : iteratedDeriv 3 f = d3 := by
    rw [iteratedDeriv_succ,hi2]
    exact funext fun x => (h3 x).deriv
  constructor
  · rw [mom,hi3]; simp [d3]
  · rw [mom,iteratedDeriv_succ,hi3,h4.deriv]

theorem gaussianReal_integral_pow_three (v : ℝ≥0) :
    (∫ x : ℝ,x^3 ∂gaussianReal 0 v) = 0 := (gaussianReal_third_fourth v).1

theorem gaussianReal_integral_pow_four (v : ℝ≥0) :
    (∫ x : ℝ,x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := (gaussianReal_third_fourth v).2

theorem gaussianReal_pow_integrable (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 v) := by
  have hl : MemLp id (k:ℝ≥0∞) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ (by simp)
  apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^k) _)).mp
  simpa only [id_eq,norm_pow] using hl.integrable_norm_pow'

theorem gaussian_field_sum_pow_four (n : ℕ) (h : ℝ≥0) :
    (∫ u : Site n → ℝ, ∑ i, (u i)^4 ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) =
      (size n : ℝ) * (3*(h:ℝ)^2/4) := by
  let μ := fun _ : Site n => gaussianReal 0 (h/2)
  have hi (i : Site n) : Integrable (fun u : Site n → ℝ => (u i)^4) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (gaussianReal_pow_integrable (h/2) 4)
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  have hm (i : Site n) : (∫ u : Site n → ℝ, (u i)^4 ∂Measure.pi μ) = 3*((h/2:ℝ≥0):ℝ)^2 :=
    ((measurePreserving_eval μ i).hasLaw.integral_comp (f := fun x : ℝ => x^4)
      (by fun_prop)).trans (gaussianReal_integral_pow_four _)
  change (∑ i : Site n, ∫ u : Site n → ℝ, (u i)^4 ∂Measure.pi μ) = _
  simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_div,
    NNReal.coe_ofNat]
  simp only [size, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem gaussianField_neg_preserving (n : ℕ) (v : ℝ≥0) :
    MeasurePreserving (fun u : Site n → ℝ => -u)
      (Measure.pi (fun _ : Site n => gaussianReal 0 v))
      (Measure.pi (fun _ : Site n => gaussianReal 0 v)) := by
  have hl : HasLaw (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) := by
    simpa [Pi.neg_def] using gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 v))
  exact measurePreserving_pi (fun _ : Site n => gaussianReal 0 v)
    (fun _ : Site n => gaussianReal 0 v) fun _ => hl.measurePreserving measurable_neg

theorem gaussianField_integral_odd (n : ℕ) (v : ℝ≥0) (f : (Site n → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Site n => gaussianReal 0 v)))
    (hodd : ∀ u, f (-u) = -f u) :
    (∫ u, f u ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) = 0 := by
  have H := (gaussianField_neg_preserving n v).hasLaw.integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_def, hodd, integral_neg] at H
  linarith

theorem site_norm_pow_four_le_sum {n} (u : Site n → ℝ) : ‖u‖^4 ≤ ∑ i,(u i)^4 := by
  obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image Finset.univ (fun i : Site n => ‖u i‖) Finset.univ_nonempty
  have hu : ‖u‖ ≤ ‖u i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => maxi j (Finset.mem_univ _)
  calc
    ‖u‖^4 ≤ ‖u i‖^4 := pow_le_pow_left₀ (norm_nonneg _) hu _
    _ = (u i)^4 := by rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
    _ ≤ _ := Finset.single_le_sum (fun (j : Site n) _ => (by positivity : 0 ≤ (u j)^4)) hi

theorem gaussian_field_norm4_integrable (n : ℕ) (v : ℝ≥0) :
    Integrable (fun u : Site n → ℝ => ‖u‖^4) (Measure.pi (fun _ : Site n => gaussianReal 0 v)) := by
  let μ := fun _ : Site n => gaussianReal 0 v
  have hi (i : Site n) : Integrable (fun u : Site n → ℝ => (u i)^4) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (gaussianReal_pow_integrable v 4)
  exact (integrable_finsetSum Finset.univ fun i _ => hi i).mono' (by fun_prop)
    (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using site_norm_pow_four_le_sum u)

theorem gaussian_field_norm_pow_four_le (n : ℕ) (h : ℝ≥0) :
    (∫ u : Site n → ℝ, ‖u‖^4 ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) ≤
    size n * (3*(h:ℝ)^2/4) := by
  let μ := fun _ : Site n => gaussianReal 0 (h/2)
  have hi (i : Site n) : Integrable (fun u : Site n → ℝ => (u i)^4) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (gaussianReal_pow_integrable (h/2) 4)
  rw [← gaussian_field_sum_pow_four]
  exact integral_mono_ae (gaussian_field_norm4_integrable ..) (integrable_finsetSum _ fun i _ => hi i)
    (ae_of_all _ site_norm_pow_four_le_sum)

theorem gaussian_field_mixed_integrable {n : ℕ} (v : ℝ≥0) (i j : Site n) :
    Integrable (fun u : Site n → ℝ => u i * u j) (Measure.pi (fun _ : Site n => gaussianReal 0 v)) := by
  let μ := fun _ : Site n => gaussianReal 0 v
  have hs (a : Site n) : MemLp (fun u : Site n → ℝ => u a) 2 (Measure.pi μ) :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval μ a)
  exact (hs i).integrable_mul (hs j)

theorem gaussian_field_mixed_second {n : ℕ} (v : ℝ≥0) (i j : Site n) :
    (∫ u : Site n → ℝ, u i * u j ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) =
      if i = j then (v : ℝ) else 0 := by
  let μ := fun _ : Site n => gaussianReal 0 v
  by_cases he : i=j
  · subst j
    simp only [if_true,← sq]
    exact ((measurePreserving_eval μ i).hasLaw.integral_comp (f := fun a : ℝ => a^2) (by fun_prop)).trans
      (gaussianReal_integral_pow_two _)
  · have hind := (iIndepFun_pi (μ := μ) (X := fun _ : Site n => id)
        (fun _ => measurable_id.aemeasurable)).indepFun he
    have hz (a : Site n) : (∫ u : Site n → ℝ, u a ∂Measure.pi μ) = 0 :=
      ((measurePreserving_eval μ a).hasLaw.integral_comp (f := fun a : ℝ => a) (by fun_prop)).trans
        integral_id_gaussianReal
    simp only [he, if_false]
    calc _ = (∫ u : Site n → ℝ, u i ∂Measure.pi μ) * ∫ u : Site n → ℝ, u j ∂Measure.pi μ :=
               hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
                 (measurable_pi_apply j).aestronglyMeasurable
         _ = 0 := by simp [hz]

theorem gaussian_field_integral_quadratic {n : ℕ} (v : ℝ≥0) (C : Site n → Site n → ℝ) :
    (∫ u : Site n → ℝ, ∑ i, ∑ j, (u i * u j)*C i j
      ∂Measure.pi (fun _ : Site n => gaussianReal 0 v)) = (v : ℝ) * ∑ i,C i i := by
  let γ := Measure.pi (fun _ : Site n => gaussianReal 0 v)
  have hi (i j : Site n) : Integrable (fun u : Site n → ℝ => (u i*u j)*C i j) γ :=
    (gaussian_field_mixed_integrable v i j).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  have one (j : Site n) :
      (∫ u : Site n → ℝ,(u i*u j)*C i j ∂γ) = (if i=j then (v:ℝ) else 0)*C i j :=
    (integral_mul_const (C i j) (fun u : Site n → ℝ => u i*u j)).trans
      (congrArg (fun x : ℝ => x*C i j) (gaussian_field_mixed_second v i j))
  rw [Finset.sum_congr rfl (fun j _ => one j)]
  simp [ite_mul]

end H2Path.Model.ResearchQuestion
