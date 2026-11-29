import MeanPoisson

noncomputable section
namespace H2Path.Model.ResearchQuestion

theorem meanVirial_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (x : State n) (hx : totalEnergy ω x = size n) {W : ℝ} (hW : 0≤W) (ha : ∀ i, |a i|≤W) :
    |quadraticValue (meanVirial a σ) x| ≤ 2*(2+2/ω^2)*W := by
  have H := meanSq_shell_bounds hω x hx
  have hp : 0 < size n := by unfold size; positivity
  have hq : 0 ≤ 2/ω^2 := by positivity
  have q : meanSq x.1 ≤ (2+2/ω^2)*size n := H.1.trans (by nlinarith)
  have p : meanSq x.2 ≤ (2+2/ω^2)*size n := H.2.1.trans (by nlinarith [mul_nonneg hq hp.le])
  have h1 := meanPair_shell_bound a σ x.1 x.2 hW ha q p
  have h2 := meanPair_shell_bound a σ x.2 x.1 hW ha p q
  have h3 := meanQQ_bound hω a σ x hx hW ha
  rw [meanVirial_value]
  apply (abs_add_le ..).trans
  norm_num only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<8)]
  nlinarith [abs_add_le (meanPair a σ x.1 x.2) (meanPair a σ x.2 x.1),mul_nonneg hq hW]

theorem meanCrossEnergy_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (x : State n) (hx : totalEnergy ω x = size n) {W : ℝ} (hW : 0≤W) (ha : ∀ i, |a i|≤W) :
    |quadraticValue (meanCrossEnergy ω a σ) x| ≤ 3*W := by
  have b := (meanSq_shell_bounds hω x hx).2.2
  have hp := meanPP_bound hω a σ x hx hW ha
  have hq := meanQQ_bound hω a σ x hx hW ha
  have hb := meanPair_shell_bound a σ (meanBond x.1) (meanBond x.1) hW ha b b
  have hw := mul_le_mul_of_nonneg_left hq (sq_nonneg ω)
  have ha' : ω^2*((2/ω^2)*W) = 2*W := by field_simp
  rw [ha'] at hw
  rw [meanCrossEnergy_value,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := abs_add_le (meanPP a σ x) (ω^2 * meanQQ a σ x)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ω)] at h1
  linarith [abs_add_le (meanPP a σ x + ω^2*meanQQ a σ x) (meanPair a σ (meanBond x.1) (meanBond x.1))]

theorem meanVirial_generator_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (hσ : ∀ i, σ (next i) = next (σ i)) (x : State n) (hx : totalEnergy ω x = size n)
    {δ : ℝ} (hδ : 0≤δ) (hΔ : ∀ i, |a (next i)-a i|≤δ) :
    |quadraticGenerator ω (meanVirial a σ) x - (meanPP a σ x + meanQQ a (σ.trans meanNext) x +
    meanQQ a (σ.trans meanNext.symm) x - (2+ω^2)*meanQQ a σ x)| ≤ (2/ω^2)*δ := by
  have B (i : Site n) : |a (prev i)-a i|≤δ := by simpa only [next_prev,abs_sub_comm (a i)] using hΔ (prev i)
  have h1 := meanQQ_bound hω _ (σ.trans meanNext) x hx hδ hΔ
  have h2 := meanQQ_bound hω _ (σ.trans meanNext.symm) x hx hδ B
  rw [meanVirial_generator ω a σ hσ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (meanQQ (fun i => a (next i)-a i) (σ.trans meanNext) x)
    (meanQQ (fun i => a (prev i)-a i) (σ.trans meanNext.symm) x)]

theorem meanCrossEnergy_generator_bound {n} {ω : ℝ} (hω : 0<ω) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (hσ : ∀ i, σ (next i) = next (σ i)) (hne : ∀ i, σ i ≠ i) (x : State n)
    (hx : totalEnergy ω x = size n) {δ : ℝ} (hδ : 0≤δ) (hΔ : ∀ i, |a (next i)-a i|≤δ) :
    |quadraticGenerator ω (meanCrossEnergy ω a σ) x + (1/4:ℝ)*meanPP a σ x| ≤ 2*δ := by
  have H := meanSq_shell_bounds hω x hx
  have hsq : meanSq (meanOutgoing x.1) = meanSq (meanBond x.1) :=
    Equiv.sum_comp meanNext (fun i => ∑ d : Fin 2, (meanBond x.1 i d)^2)
  have b := hsq.le.trans H.2.2
  have h1 := meanPair_shell_bound _ σ x.2 (meanOutgoing x.1) hδ hΔ H.2.1 b
  have h2 := meanPair_shell_bound _ σ (meanOutgoing x.1) x.2 hδ hΔ b H.2.1
  rw [meanCrossEnergy_generator ω a σ hσ hne,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (meanPair (fun i => a (next i)-a i) σ x.2 (meanOutgoing x.1))
    (meanPair (fun i => a (next i)-a i) σ (meanOutgoing x.1) x.2)]

end H2Path.Model.ResearchQuestion
