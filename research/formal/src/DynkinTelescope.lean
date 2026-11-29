import DynkinMeshState
import DynkinIntegrable

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

/-- A weak one-step estimate on an energy level transfers to the actual coupled
finite scheme with the same step size and the same deterministic initial state. -/
theorem expected_split_step_bound {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {e : ℝ≥0} (he : e ≠ 0) (h : ℝ≥0) (z : State n) (k : ℕ)
    {F G : State n → ℝ} (hF : Continuous F) (hG : Continuous G) (D : ℝ)
    (hstep : ∀ x, totalEnergy ω x = totalEnergy ω z →
      |(∫ u, F (physicalMeshStep ω h x u) ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        F x - (h : ℝ) * G x| ≤ D) :
    |(∫ b, F (randomSplit ω e h z (k+1) b) ∂siteWienerLaw n) -
      (∫ b, F (randomSplit ω e h z k b) ∂siteWienerLaw n) -
        (h : ℝ) * (∫ b, G (randomSplit ω e h z k b) ∂siteWienerLaw n)| ≤ D := by
  let ts := fun j : Fin (k+1) => (j.val : ℝ≥0)*h
  have ht (j : Fin (k+1)) : ts j ≤ (k : ℝ≥0)*h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) (by positivity)
  let old := sampledSplit ω (h : ℝ) z k
  let hist := @angleHistory n (k+1) e ts
  let μ := (siteWienerLaw n).map hist
  let γ := Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
  have mhist : Measurable hist := measurable_angleHistory _ _
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff mhist.aemeasurable).mpr inferInstance
  have law : HasLaw hist μ (siteWienerLaw n) := ⟨mhist.aemeasurable,rfl⟩
  let Φ := fun p : (Site n → Fin (k+1) → ℝ) × (Site n → ℝ) =>
    F (physicalMeshStep ω h (old p.1) p.2)
  have mOld : Continuous old := continuous_sampledSplit _ _ _ _
  have mΦ : Continuous Φ := hF.comp ((continuous_physicalMeshStep ω h).comp
    ((mOld.comp continuous_fst).prodMk continuous_snd))
  have eold (a) : totalEnergy ω (old a) = totalEnergy ω z := sampledSplit_energy _ _ _ _ _
  obtain ⟨CF,hCF⟩ := bound_on_energy_level hω z hF
  obtain ⟨CG,hCG⟩ := bound_on_energy_level hω z hG
  have iΦ : Integrable Φ (μ.prod γ) := Integrable.of_bound mΦ.aestronglyMeasurable CF
    (ae_of_all _ fun p => hCF _ ((physicalMeshStep_energy ..).trans (eold p.1)))
  have iF : Integrable (fun a => F (old a)) μ := Integrable.of_bound
    (hF.comp mOld).aestronglyMeasurable CF (ae_of_all _ fun a => hCF _ (eold a))
  have iG : Integrable (fun a => G (old a)) μ := Integrable.of_bound
    (hG.comp mOld).aestronglyMeasurable CG (ae_of_all _ fun a => hCG _ (eold a))
  have hxs (b) : old (hist b) = randomSplit ω e h z k b := history_to_randomSplit _ _ _ _ _ _
  have hj : (∫ b, F (randomSplit ω e h z (k+1) b) ∂siteWienerLaw n) =
      ∫ a, ∫ u, Φ (a,u) ∂γ ∂μ := by
    rw [← integral_wienerAngle_increment_history he ((k : ℝ≥0)*h) h n (k+1) ts ht Φ iΦ]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro b
    change F (randomSplit ω e h z (k+1) b) =
      F (physicalMeshStep ω h (old (hist b)) (newAngleField e ((k : ℝ≥0)*h) h b))
    rw [hxs,randomSplit_succ]
  have hjold (U : State n → ℝ) (hU : Continuous U) :
      (∫ b, U (randomSplit ω e h z k b) ∂siteWienerLaw n) = ∫ a, U (old a) ∂μ := by
    calc
      _ = ∫ b, U (old (hist b)) ∂siteWienerLaw n :=
        integral_congr_ae (ae_of_all _ fun b => congrArg U (hxs b).symm)
      _ = _ := law.integral_comp (f := fun a => U (old a)) ((hU.comp mOld).aestronglyMeasurable)
  have ie : Integrable (fun a => (∫ u, Φ (a,u) ∂γ) - F (old a)) μ := iΦ.integral_prod_left.sub iF
  have ic : Integrable (fun a => (h : ℝ) * G (old a)) μ := iG.const_mul _
  rw [hj,hjold F hF,hjold G hG,← integral_const_mul,← integral_sub iΦ.integral_prod_left iF,
    ← integral_sub ie ic]
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := D)
    (f := fun a => (∫ u, Φ (a,u) ∂γ) - F (old a) - (h : ℝ) * G (old a))
    (ae_of_all _ fun a => (hstep _ (eold a) : _)))

/-- Finite-horizon telescoping. The Brownian and energy-level inputs are
supplied internally; the local truncation bound is explicitly passed in. -/
theorem quadratic_split_telescope {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {e : ℝ≥0} (he : e ≠ 0) (h : ℝ≥0) (z : State n) (B : BilinearForm n) (C : ℝ)
    (step : ∀ x, totalEnergy ω x = totalEnergy ω z →
      |(∫ u, quadraticValue B (physicalMeshStep ω h x u)
            ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        quadraticValue B x - (h : ℝ) * quadraticGenerator ω B x| ≤ C*(h : ℝ)^2)
    (m : ℕ) :
    |(∫ b, quadraticValue B (randomSplit ω e h z m b) ∂siteWienerLaw n) - quadraticValue B z -
      (h : ℝ) * ∑ k ∈ Finset.range m, ∫ b, quadraticGenerator ω B (randomSplit ω e h z k b)
        ∂siteWienerLaw n| ≤ (m : ℝ)*(C*(h:ℝ)^2) := by
  let f := fun k => ∫ b, quadraticValue B (randomSplit ω e h z k b) ∂siteWienerLaw n
  let g := fun k => ∫ b, quadraticGenerator ω B (randomSplit ω e h z k b) ∂siteWienerLaw n
  change |f m - quadraticValue B z - (h : ℝ)*∑ k ∈ Finset.range m, g k| ≤ _
  have hf (k : ℕ) : |f (k+1) - f k - (h : ℝ)*g k| ≤ C*(h:ℝ)^2 :=
    expected_split_step_bound hω he h z k (continuous_quadraticValue B)
      (continuous_quadraticGenerator ω B) _ step
  induction m with
  | zero => simp [f,randomSplit,referenceSplit]
  | succ k ih =>
    rw [Finset.sum_range_succ,show f (k+1)-quadraticValue B z - (h:ℝ)*((∑ j ∈ Finset.range k,g j)+g k) =
        (f (k+1)-f k-(h:ℝ)*g k) + (f k-quadraticValue B z-(h:ℝ)*∑ j ∈ Finset.range k,g j) by ring]
    exact (abs_add_le ..).trans ((add_le_add (hf k) ih).trans_eq (by push_cast; ring))

end H2Path.Model.ResearchQuestion
