import DynkinIncrements

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

def angleHistory {n m : ℕ} (e : ℝ≥0) (ts : Fin m → ℝ≥0) (b : WienerField n) :
    Site n → Fin m → ℝ := fun i j => wienerAngle e b (ts j) i

def newAngleField {n : ℕ} (e s h : ℝ≥0) (b : WienerField n) : Site n → ℝ :=
  fun i => wienerAngle e b ((s + h : ℝ≥0) : ℝ) i - wienerAngle e b s i

theorem measurable_angleHistory {n m : ℕ} (e : ℝ≥0) (ts : Fin m → ℝ≥0) :
    Measurable (@angleHistory n m e ts) := by
  unfold angleHistory
  simp_rw [wienerAngle_coe_time]
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_angleAt e (ts j)).comp (measurable_pi_apply i)

theorem measurable_newAngleField {n : ℕ} (e s h : ℝ≥0) :
    Measurable (@newAngleField n e s h) := by
  unfold newAngleField
  simp_rw [wienerAngle_coe_time]
  exact Measurable.of_eval fun i =>
    ((measurable_angleAt e (s+h)).sub (measurable_angleAt e s)).comp (measurable_pi_apply i)

/-- Joint law of a finite history of physical angles and the next field of increments.
The reference history is retained on all sites, and each new site variance is h/2. -/
theorem wienerAngle_increment_history_law {e : ℝ≥0} (he : e ≠ 0) (s h : ℝ≥0)
    (n m : ℕ) (ts : Fin m → ℝ≥0) (hts : ∀ j, ts j ≤ s) :
    HasLaw (fun b : WienerField n => (angleHistory e ts b,newAngleField e s h b))
      (((siteWienerLaw n).map (angleHistory e ts)).prod
        (Measure.pi (fun _ : Site n => gaussianReal 0 (h/2)))) (siteWienerLaw n) := by
  let old := fun (b : WienerPath) (j : Fin m) => angleAt e (ts j) b
  let inc := fun b : WienerPath => angleAt e (s+h) b - angleAt e s b
  let mu := (wienerLaw : Measure WienerPath).map old
  have mo : Measurable old := Measurable.of_eval fun j => measurable_angleAt _ _
  have mi : Measurable inc := (measurable_angleAt _ _).sub (measurable_angleAt _ _)
  have : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map_iff mo.aemeasurable |>.mpr inferInstance
  have hind : IndepFun old inc (wienerLaw : Measure WienerPath) := by
    have H := ((scaled_wiener_isBrownian he).indepFun_shift s).symm
    let past := fun (v : Iic s → ℝ) (j : Fin m) => v ⟨ts j,hts j⟩ / Real.sqrt 2
    let future := fun (v : ℝ≥0 → ℝ) => v h / Real.sqrt 2
    have hp : Measurable past := Measurable.of_eval fun j =>
      (measurable_pi_apply (⟨ts j,hts j⟩ : Iic s)).div_const _
    have hf : Measurable future := (measurable_pi_apply h).div_const _
    simpa only [past,future,Function.comp_def,old,inc,angleAt,sub_div] using H.comp hp hf
  have lawOld : HasLaw old mu (wienerLaw : Measure WienerPath) := ⟨mo.aemeasurable,rfl⟩
  have lawInc : HasLaw inc (gaussianReal 0 (h/2)) (wienerLaw : Measure WienerPath) :=
    angleAt_increment_hasLaw he s h
  have hsite := (hind.hasLaw_prod lawOld lawInc).measurePreserving (mo.prodMk mi)
  have hprod := measurePreserving_pi (fun _ : Site n => (wienerLaw : Measure WienerPath))
    (fun _ : Site n => mu.prod (gaussianReal 0 (h/2))) (fun _ => hsite)
  have hsplit := measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Site n)
    (fun _ => mu) (fun _ => gaussianReal 0 (h/2))
  have hOld := measurePreserving_pi (fun _ : Site n => (wienerLaw : Measure WienerPath))
    (fun _ : Site n => mu) (fun _ => lawOld.measurePreserving mo)
  have eqOld : (siteWienerLaw n).map (angleHistory e ts) = Measure.pi (fun _ : Site n => mu) := by
    convert hOld.map_eq using 2
    funext b i j
    exact wienerAngle_coe_time e (ts j) b i
  rw [eqOld]
  apply (hsplit.comp hprod).hasLaw.congr
  apply Filter.Eventually.of_forall
  intro b
  apply Prod.ext
  · funext i j
    exact wienerAngle_coe_time e (ts j) b i
  · funext i
    exact congrArg₂ (fun x y : ℝ => x-y) (wienerAngle_coe_time e (s+h) b i)
      (wienerAngle_coe_time e s b i)

/-- Disintegration for a mesh-step cost that depends on the old physical angles
and the newly sampled increments. -/
theorem integral_wienerAngle_increment_history {e : ℝ≥0} (he : e ≠ 0) (s h : ℝ≥0)
    (n m : ℕ) (ts : Fin m → ℝ≥0) (hts : ∀ j, ts j ≤ s)
    (f : (Site n → Fin m → ℝ) × (Site n → ℝ) → ℝ)
    (hf : Integrable f (((siteWienerLaw n).map (angleHistory e ts)).prod
      (Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))))) :
    (∫ b, f (angleHistory e ts b,newAngleField e s h b) ∂siteWienerLaw n) =
      ∫ a, ∫ x, f (a,x) ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))
        ∂(siteWienerLaw n).map (angleHistory e ts) := by
  exact ((wienerAngle_increment_history_law he s h n m ts hts).integral_comp
    hf.aestronglyMeasurable).trans (integral_prod f hf)

end H2Path.Model.ResearchQuestion
