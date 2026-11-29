import BridgeQuestionB

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace H2Path.Model.ResearchQuestion

def mesh (t : ℝ) (m : ℕ) := t / (m : ℝ)

theorem mesh_tendsto_zero (t : ℝ) : Tendsto (mesh t) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat t

theorem mesh_end {m : ℕ} (hm : 0 < m) (t : ℝ) : (m : ℝ) * mesh t m = t := by
  unfold mesh
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem mesh_mem {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    (k : ℝ) * mesh t m ∈ Icc 0 t :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (div_nonneg ht (Nat.cast_nonneg m))).trans
      (mesh_end hm t).le⟩

theorem left_sum_converges {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun m => mesh t m * ∑ k ∈ Finset.range m, f (k * mesh t m))
      atTop (𝓝 (∫ s in Icc 0 t, f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let d := r / (t + 1)
  have hd : 0 < d := div_pos hr (by linarith)
  have hdt : t*d < r := by
    have h : (t+1)*d = r := by dsimp [d]; field_simp [show t+1 ≠ 0 by linarith]
    linarith
  obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) d hd
  filter_upwards [eventually_gt_atTop 0,(mesh_tendsto_zero t).eventually_lt_const hη] with m hm hsmall
  let h := mesh t m
  have hh : 0 ≤ h := div_nonneg ht (Nat.cast_nonneg _)
  let a := fun k : ℕ => (k : ℝ)*h
  have ha (k : ℕ) : a (k+1) - a k = h := by dsimp [a]; push_cast; ring
  have hle (k : ℕ) : a k ≤ a (k+1) := by linarith [ha k]
  have hsub (k : ℕ) (hk : k < m) : Icc (a k) (a (k+1)) ⊆ Icc 0 t :=
    Icc_subset_Icc (mesh_mem ht hm hk.le).1 (mesh_mem ht hm hk).2
  have hint (k : ℕ) (hk : k < m) : IntervalIntegrable f volume (a k) (a (k+1)) :=
    (hf.mono (hsub k hk)).intervalIntegrable_of_Icc (hle k)
  have hloc (k : ℕ) (hk : k < m) : |h*f (a k) - ∫ s in a k..a (k+1), f s| ≤ d*h := by
    have hp (s : ℝ) (hs : s ∈ Ι (a k) (a (k+1))) : ‖f (a k)-f s‖ ≤ d := by
      rw [uIoc_of_le (hle k)] at hs
      have hdist : dist (a k) s < η := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        linarith [hs.2,ha k]
      exact (hmod (a k) (mesh_mem ht hm hk.le) s (hsub k hk ⟨hs.1.le,hs.2⟩) hdist).le
    have H := intervalIntegral.norm_integral_le_of_norm_le_const hp
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint k hk),
      intervalIntegral.integral_const, ha, abs_of_nonneg hh] at H
    exact H
  have hs := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a m = t := mesh_end hm t
  rw [ha0,ham,intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc] at hs
  rw [Real.dist_eq]
  change |h * ∑ k ∈ Finset.range m, f (a k) - _| < r
  rw [← hs,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k hk => hloc k (Finset.mem_range.mp hk))))).trans_lt ?_
  simpa [mul_comm, mul_left_comm, mul_assoc, h, mesh_end hm t] using
    (show (m : ℝ) * (d*h) < r by rw [mul_left_comm,mesh_end hm t]; linarith)

end H2Path.Model.ResearchQuestion
