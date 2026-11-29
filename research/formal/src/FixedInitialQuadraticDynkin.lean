import DynkinHomogeneousBudget
import DynkinTelescope
import DynkinLimit

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology

namespace H2Path.Model.ResearchQuestion

/-- The finite-mesh error disappears at fixed system size, on the original Wiener
field, with the horizon of the reference curve held fixed. -/
theorem reference_dynkin_expectation {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (B : BilinearForm n) (hs : ∀ x y, B x y = B y x)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    (∫ b, quadraticValue B (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n) =
      quadraticValue B z + ∫ s in Icc 0 t,
        ∫ b, quadraticGenerator ω B (drivenPath ω ε z τ hτ s b) ∂siteWienerLaw n := by
  obtain ⟨K,_,hK⟩ := quadratic_elastic_rotation_homogeneous hω B hs
  let C := K * (2 * totalEnergy ω z)
  let e : ℝ≥0 := ⟨ε,he.le⟩
  have he' : e ≠ 0 := fun h => he.ne' (congrArg NNReal.toReal h)
  let D (m : ℕ) := (∫ b, quadraticValue B (splitAt ω ε z (mesh t m) m b) ∂siteWienerLaw n)
       - quadraticValue B z - (mesh t m * ∑ k ∈ Finset.range m,
         ∫ b, quadraticGenerator ω B (splitAt ω ε z (mesh t m) k b) ∂siteWienerLaw n)
  have hbound : ∀ᶠ m in atTop, |D m| ≤ C*t*mesh t m := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    let h : ℝ≥0 := ⟨mesh t m, div_nonneg ht.1 (Nat.cast_nonneg m)⟩
    have H := quadratic_split_telescope hω he' h z B C
      (fun x hx => by simpa only [C,hx] using hK h x) m
    change |D m| ≤ (m:ℝ)*(C*(mesh t m)^2) at H
    refine H.trans_eq ?_
    calc
      _ = C*((m:ℝ)*mesh t m)*mesh t m := by ring
      _ = _ := by rw [mesh_end hm t]
  have htarget := ((split_endpoint_integral_limit hω ε z hτ ht (continuous_quadraticValue B)).sub_const
    (quadraticValue B z)).sub (split_drift_integral_limit hω ε z hτ ht (continuous_quadraticGenerator ω B))
  have hzero : Tendsto (fun m => |D m|) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) hbound
    simpa using (mesh_tendsto_zero t).const_mul (C*t)
  have hlim := tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp htarget) hzero
  exact by linarith [(abs_eq_zero.mp hlim)]

/-- No analytic input, SDE identification or initial-law moment is an argument. -/
theorem fixedInitialQuadraticDynkin_proved : H2Path.Model.ResearchQuestion.FixedInitialQuadraticDynkin := by
  intro n ω ε hω he z B hs τ hτ
  dsimp only
  intro t ht
  obtain ⟨hF,hG,hI⟩ := reference_quadratic_integrable hω ε z B hτ ht
  exact ⟨hF,hG,hI,reference_dynkin_expectation hω he z B hs hτ ht⟩

end H2Path.Model.ResearchQuestion
