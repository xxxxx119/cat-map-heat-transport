import DynkinIntegrable
import DynkinSplitConvergence
import DynkinRiemann

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace H2Path.Model.ResearchQuestion

def splitAt {n} (ω ε : ℝ) (z : State n) (h : ℝ) (k : ℕ) (b : WienerField n) :=
  referenceSplit ω (wienerAngle ε b) h z k

theorem continuous_splitAt {n} (ω ε : ℝ) (z : State n) (h : ℝ) (k : ℕ) :
    Continuous (splitAt ω ε z h k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have he : Continuous (fun b => elasticStep ω h (splitAt ω ε z h k b)) :=
      (NormedSpace.exp (h • elasticOperator n ω)).continuous.comp ih
    change Continuous (fun b : WienerField n =>
      rotateState (fun i => -(wienerAngle ε b ((k+1 : ℕ)*h) i - wienerAngle ε b (k*h) i))
        (elasticStep ω h (splitAt ω ε z h k b)))
    apply he.fst.prodMk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro d
    have hp (j : Fin 2) := (continuous_apply j).comp ((continuous_apply i).comp he.snd)
    by_cases hd : d = 0 <;> simp only [undoClockRotation,hd,ite_true,ite_false] <;>
      unfold wienerAngle <;> fun_prop

theorem uniform_mesh_observable {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) {f : State n → ℝ} (hf : Continuous f)
    (b : WienerField n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ m,
      |f (splitAt ω ε z (mesh t m) k b) - f (drivenPath ω ε z τ hτ (k * mesh t m) b)| < r := by
  let R := Real.sqrt (2 * totalEnergy ω z)
  let S := Metric.closedBall (0 : State n) (max (R/ω) R)
  have mem {x} (h : totalEnergy ω x = totalEnergy ω z) : x ∈ S := by
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using norm_le_of_energy_eq hω z x h
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : State n) (max (R/ω) R)).uniformContinuousOn_of_continuous
      hf.continuousOn) r hr
  obtain ⟨η,hη,hs⟩ := reference_split_converges ω (wienerAngle ε b) (continuous_wienerAngle ε b)
    z τ hτ δ hδ
  filter_upwards [eventually_gt_atTop 0,(mesh_tendsto_zero t).eventually_lt_const hη] with m hm hmesh
  intro k hk
  have hkt := mesh_mem ht.1 hm hk
  have hkτ : k * mesh t m ∈ Icc 0 τ := ⟨hkt.1,hkt.2.trans ht.2⟩
  exact H _ (mem (referenceSplit_totalEnergy ω (wienerAngle ε b) _ z k)) _
    (mem (referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ hkτ))
    (hs _ (div_nonneg ht.1 (Nat.cast_nonneg m)) hmesh.le k hkτ.2)

theorem split_endpoint_integral_limit {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) {f : State n → ℝ} (hf : Continuous f) :
    Tendsto (fun m => ∫ b, f (splitAt ω ε z (mesh t m) m b) ∂siteWienerLaw n) atTop
      (𝓝 (∫ b, f (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n)) := by
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hf
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun m => (hf.comp (continuous_splitAt ω ε z (mesh t m) m)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun m => ae_of_all _ (fun b => hC _ (referenceSplit_totalEnergy ω (wienerAngle ε b) _ z m))
  · apply ae_of_all
    intro b
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [eventually_gt_atTop 0,uniform_mesh_observable hω ε z hτ ht hf b hr] with m hm H
    simpa only [mesh_end hm t,Real.dist_eq] using H m le_rfl

private def meshDifference {n} (ω ε : ℝ) (z : State n) {τ : ℝ} (hτ : 0 ≤ τ)
    (t : ℝ) (f : State n → ℝ) (m : ℕ) (b : WienerField n) :=
  mesh t m * ∑ k ∈ Finset.range m, (f (splitAt ω ε z (mesh t m) k b) -
    f (drivenPath ω ε z τ hτ (k * mesh t m) b))

private theorem meshDifference_bound {n} (ω ε : ℝ) (z : State n) {τ : ℝ} (hτ : 0 ≤ τ)
    {t : ℝ} (ht : 0 ≤ t) (f : State n → ℝ) {m : ℕ} (hm : 0 < m) (b : WienerField n)
    (C : ℝ) (H : ∀ k < m, |f (splitAt ω ε z (mesh t m) k b) -
        f (drivenPath ω ε z τ hτ (k * mesh t m) b)| ≤ C) :
    |meshDifference ω ε z hτ t f m b| ≤ t * C := by
  have hh : 0 ≤ mesh t m := div_nonneg ht (Nat.cast_nonneg _)
  rw [meshDifference,abs_mul,abs_of_nonneg hh]
  calc
    _ ≤ mesh t m * ∑ _k ∈ Finset.range m, C := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => H k (Finset.mem_range.mp hk)))) hh
    _ = t * C := by simp [← mul_assoc, mul_comm (mesh t m) (m : ℝ), mesh_end hm t]

theorem split_drift_integral_limit {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) {f : State n → ℝ} (hf : Continuous f) :
    Tendsto (fun m => mesh t m * ∑ k ∈ Finset.range m,
      ∫ b, f (splitAt ω ε z (mesh t m) k b) ∂siteWienerLaw n) atTop
      (𝓝 (∫ s in Icc 0 t, ∫ b, f (drivenPath ω ε z τ hτ s b) ∂siteWienerLaw n)) := by
  have hmean := reference_observable_integral hω ε z hτ hf
  have hR := left_sum_converges ht.1 _ (hmean.2.mono (Icc_subset_Icc_right ht.2))
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hf
  have hC0 := (norm_nonneg (f z)).trans (hC z rfl)
  let E := meshDifference ω ε z hτ t f
  have I (m k : ℕ) : Integrable (fun b => f (splitAt ω ε z (mesh t m) k b)) (siteWienerLaw n) :=
    Integrable.of_bound (hf.comp (continuous_splitAt _ _ _ _ _)).aestronglyMeasurable C
      (ae_of_all _ (fun b => hC _ (referenceSplit_totalEnergy ω (wienerAngle ε b) _ z k)))
  have gridOK (m k : ℕ) (hk : k < m) : k * mesh t m ∈ Icc 0 τ := by
    have h := mesh_mem ht.1 (Nat.zero_lt_of_lt hk) hk.le
    exact ⟨h.1,h.2.trans ht.2⟩
  have hE : Tendsto (fun m => ∫ b, E m b ∂siteWienerLaw n) atTop (𝓝 0) := by
    rw [← integral_zero (α := WienerField n) (μ := siteWienerLaw n) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => t*(C+C))
    · intro m
      apply AEStronglyMeasurable.const_mul
      apply Finset.aestronglyMeasurable_fun_sum
      intro k hk
      exact (I m k).aestronglyMeasurable.sub (hmean.1 _ (gridOK m k (Finset.mem_range.mp hk))).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      apply ae_of_all
      intro b
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [E,meshDifference] using mul_nonneg ht.1 (add_nonneg hC0 hC0)
      · apply meshDifference_bound ω ε z hτ ht.1 f hm b
        intro k hk
        exact (abs_sub _ _).trans (add_le_add
          (hC _ (referenceSplit_totalEnergy ω (wienerAngle ε b) _ z k))
          (hC _ (referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ (gridOK m k hk))))
    · apply ae_of_all
      intro b
      apply Metric.tendsto_nhds.mpr
      intro r hr
      let d := r/(t+1)
      have hd : 0 < d := div_pos hr (by linarith [ht.1])
      filter_upwards [eventually_gt_atTop 0,uniform_mesh_observable hω ε z hτ ht hf b hd] with m hm H
      rw [Real.dist_eq,sub_zero]
      apply (meshDifference_bound ω ε z hτ ht.1 f hm b d (fun k hk => (H k hk.le).le)).trans_lt
      have : (t+1)*d = r := by dsimp [d]; field_simp [show t+1 ≠ 0 by linarith [ht.1]]
      linarith
  have hlim := hE.add hR
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards with m
  dsimp only [E,meshDifference]
  rw [integral_const_mul, integral_finsetSum]
  · rw [← mul_add,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_sub (I m k) (hmean.1 _ (gridOK m k (Finset.mem_range.mp hk))),sub_add_cancel]
  · exact fun k hk => (I m k).sub (hmean.1 _ (gridOK m k (Finset.mem_range.mp hk)))

end H2Path.Model.ResearchQuestion
