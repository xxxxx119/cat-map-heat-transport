import MeanCorrelations

noncomputable section
namespace H2Path.Model.ResearchQuestion
open private fieldSq bondField energy_eq_fields from H2Analysis.ReferenceStability

def meanSq {n} (f : Field n) : ℝ := ∑ i, ∑ d, (f i d)^2

theorem meanSq_nonneg {n} (f : Field n) : 0 ≤ meanSq f := by unfold meanSq; positivity

theorem mean_energy_decomp {n} (ω : ℝ) (x : State n) :
    2*totalEnergy ω x = meanSq x.2 + meanSq (meanBond x.1) + ω^2*meanSq x.1 :=
  energy_eq_fields ω x

theorem meanPair_bound {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (f g : Field n)
    {W : ℝ} (hW : 0≤W) (ha : ∀ i, |a i| ≤ W) :
    |meanPair a σ f g| ≤ W*((meanSq f + meanSq g)/2) / size n := by
  have hp : 0 < size n := by unfold size; positivity
  have hg := Equiv.sum_comp σ (fun k => ∑ d : Fin 2, (g k d)^2)
  have term (i : Site n) : |∑ d, f i d*g (σ i) d| ≤
      ((∑ d, (f i d)^2) + ∑ d, (g (σ i) d)^2)/2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_le_sum; intro d _
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f i d + g (σ i) d),sq_nonneg (f i d - g (σ i) d)]
  unfold meanPair meanSiteSum
  rw [abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, W*(((∑ d, (f i d)^2) + ∑ d, (g (σ i) d)^2)/2) := by
      apply Finset.sum_le_sum; intro i _; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (term i) hW)
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hg]; rfl

theorem meanPair_shell_bound {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (f g : Field n)
    {W C : ℝ} (hW : 0≤W) (ha : ∀ i, |a i| ≤ W)
    (hf : meanSq f ≤ C*size n) (hg : meanSq g ≤ C*size n) : |meanPair a σ f g| ≤ C*W := by
  have hp : 0 < size n := by unfold size; positivity
  apply (meanPair_bound a σ f g hW ha).trans
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ W * (C*size n) := by apply mul_le_mul_of_nonneg_left _ hW; linarith
    _ = _ := by ring

theorem meanSq_shell_bounds {n} {ω : ℝ} (hω : 0<ω) (x : State n) (hx : totalEnergy ω x = size n) :
    meanSq x.1 ≤ (2 / ω^2)*size n ∧ meanSq x.2 ≤ 2*size n ∧ meanSq (meanBond x.1) ≤ 2*size n := by
  have e := mean_energy_decomp ω x
  rw [hx] at e
  have q := meanSq_nonneg x.1
  have p := meanSq_nonneg x.2
  have d := meanSq_nonneg (meanBond x.1)
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hω)]
    linarith
  · constructor <;> nlinarith [mul_nonneg (sq_nonneg ω) q]

theorem meanQQ_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (x : State n) (hx : totalEnergy ω x = size n) {W : ℝ} (hW : 0≤W) (ha : ∀ i, |a i| ≤ W) :
    |meanQQ a σ x| ≤ (2/ω^2)*W := by
  have H := (meanSq_shell_bounds hω x hx).1
  exact meanPair_shell_bound a σ x.1 x.1 hW ha H H

theorem meanPP_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (x : State n) (hx : totalEnergy ω x = size n) {W : ℝ} (hW : 0≤W) (ha : ∀ i, |a i| ≤ W) :
    |meanPP a σ x| ≤ 2*W := by
  have H := (meanSq_shell_bounds hω x hx).2.1
  exact meanPair_shell_bound a σ x.2 x.2 hW ha H H

end H2Path.Model.ResearchQuestion
