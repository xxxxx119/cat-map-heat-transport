import DynkinTelescope
import DynkinLimit

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace H2Path.Model.ResearchQuestion

private theorem mesh_telescope {n} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0} (he : e ≠ 0)
    (h : ℝ≥0) (z : State n) (F G : State n → ℝ) (hF : Continuous F) (hG : Continuous G)
    (δ : ℝ) (m : ℕ) (step : ∀ x, totalEnergy ω x = totalEnergy ω z →
      |(∫ u, F (physicalMeshStep ω h x u) ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        F x - (h:ℝ) * G x| ≤ δ) :
    |(∫ b, F (randomSplit ω e h z m b) ∂siteWienerLaw n) - F z -
      (h:ℝ) * ∑ k ∈ Finset.range m, ∫ b, G (randomSplit ω e h z k b) ∂siteWienerLaw n| ≤ (m:ℝ)*δ := by
  let f := fun k => ∫ b, F (randomSplit ω e h z k b) ∂siteWienerLaw n
  let g := fun k => ∫ b, G (randomSplit ω e h z k b) ∂siteWienerLaw n
  change |f m - F z - (h:ℝ)*∑ k ∈ Finset.range m,g k| ≤ _
  have hf (k : ℕ) := expected_split_step_bound hω he h z k hF hG δ step
  induction m with
  | zero => simp [f,randomSplit,referenceSplit]
  | succ k ih =>
    rw [Finset.sum_range_succ,show f (k+1)-F z-(h:ℝ)*((∑ j ∈ Finset.range k,g j)+g k) =
      (f (k+1)-f k-(h:ℝ)*g k) + (f k-F z-(h:ℝ)*∑ j ∈ Finset.range k,g j) by ring]
    exact (abs_add_le ..).trans ((add_le_add (hf k) ih).trans_eq (by push_cast; ring))

theorem reference_expectation_of_mesh_step {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (F G : State n → ℝ) (hF : Continuous F) (hG : Continuous G)
    (C : ℝ) (step : ∀ (h : ℝ≥0), (h:ℝ) ≤ 1 → ∀ x, totalEnergy ω x = totalEnergy ω z →
      |(∫ u, F (physicalMeshStep ω h x u) ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        F x - (h:ℝ)*G x| ≤ C*(h:ℝ)^2)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    (∫ b, F (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n) = F z +
      ∫ s in Icc 0 t, ∫ b, G (drivenPath ω ε z τ hτ s b) ∂siteWienerLaw n := by
  let e : ℝ≥0 := ⟨ε,he.le⟩
  have he' : e ≠ 0 := fun h => he.ne' (congrArg NNReal.toReal h)
  let D (m : ℕ) := (∫ b, F (splitAt ω ε z (mesh t m) m b) ∂siteWienerLaw n)
       - F z - (mesh t m * ∑ k ∈ Finset.range m, ∫ b, G (splitAt ω ε z (mesh t m) k b) ∂siteWienerLaw n)
  have hbound : ∀ᶠ m in atTop, |D m| ≤ C*t*mesh t m := by
    filter_upwards [eventually_gt_atTop 0,(mesh_tendsto_zero t).eventually_lt_const zero_lt_one] with m hm h1
    let h : ℝ≥0 := ⟨mesh t m,div_nonneg ht.1 (Nat.cast_nonneg m)⟩
    have H := mesh_telescope hω he' h z F G hF hG _ m (step h h1.le)
    change |D m| ≤ (m:ℝ)*(C*(mesh t m)^2) at H
    refine H.trans_eq ?_
    calc
      _ = C*((m:ℝ)*mesh t m)*mesh t m := by ring
      _ = _ := by rw [mesh_end hm t]
  have htarget := ((split_endpoint_integral_limit hω ε z hτ ht hF).sub_const (F z)).sub
    (split_drift_integral_limit hω ε z hτ ht hG)
  have hzero : Tendsto (fun m => |D m|) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) hbound
    simpa using (mesh_tendsto_zero t).const_mul (C*t)
  have hlim := tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp htarget) hzero
  exact by linarith [(abs_eq_zero.mp hlim)]
end H2Path.Model.ResearchQuestion
