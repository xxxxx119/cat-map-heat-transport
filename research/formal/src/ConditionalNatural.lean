import ConditionalFiltration

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

private theorem toField_measurable {Ω : Type*} {m : MeasurableSpace Ω} (X : Ω → WienerField n)
    (h : ∀ i u, Measurable[m] fun x => X x i u) : Measurable[m] X :=
  Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr (h i)

private theorem realField_measurable {Ω : Type*} {m : MeasurableSpace Ω} (X : Ω → Site n → ℝ)
    (h : ∀ i, Measurable[m] fun x => X x i) : Measurable[m] X :=
  Measurable.of_eval h

private theorem measurable_rawEval (n : ℕ) (u : ℝ≥0) :
    Measurable (fun (b : WienerField n) (i : Site n) => b i u) :=
  Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i)

private theorem measurable_physicalAngle (n : ℕ) (e u : ℝ≥0) :
    Measurable (fun b : WienerField n => wienerAngle (e : ℝ) b u) := by
  apply Measurable.of_eval
  intro i
  simp_rw [wienerAngle_coe_time]
  exact (measurable_angleAt e u).comp (measurable_pi_apply i)

theorem physicalFiltration_eq_raw_natural (n : ℕ) (e s : ℝ≥0) :
    physicalFiltration n e s = Filtration.natural
      (fun (u : ℝ≥0) (b : WienerField n) i => b i u)
      (fun u => (measurable_rawEval n u).stronglyMeasurable) (s/e) := by
  rw [Filtration.natural_eq_comap]
  let H := fun (b : WienerField n) (u : Iic (s/e)) (i : Site n) => b i u
  apply le_antisymm
  · apply Measurable.comap_le
    apply toField_measurable
    intro i u
    exact (measurable_pi_apply i).comp ((measurable_pi_apply (⟨min u (s/e), min_le_right u (s/e)⟩ :
      Iic (s/e))).comp (comap_measurable H))
  · apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (b : WienerField n) (u : Iic (s/e)) (i : Site n) => b i u)
      (Measurable.of_eval fun u => measurable_rawEval n u)
    funext b u i
    change b i u = b i (min u.val (s/e))
    rw [min_eq_left u.property]

/-- At every positive scale the filtration is precisely the natural filtration of the
physical input angle used in the reference ODE. -/
theorem physicalFiltration_eq_natural_wienerAngle (n : ℕ) {e : ℝ≥0} (he : e ≠ 0) :
    physicalFiltration n e = Filtration.natural
      (fun (u : ℝ≥0) (b : WienerField n) => wienerAngle (e : ℝ) b u)
      (fun u => (measurable_physicalAngle n e u).stronglyMeasurable) := by
  apply Filtration.ext
  funext s
  rw [Filtration.natural_eq_comap]
  let H := fun (b : WienerField n) (u : Iic s) (i : Site n) => wienerAngle (e : ℝ) b u i
  apply le_antisymm
  · apply Measurable.comap_le
    apply toField_measurable
    intro i u
    let v := min u (s/e)
    have hv : v*e ≤ s := (mul_le_mul_of_nonneg_right (min_le_right u (s/e)) (by positivity)).trans
      (le_of_eq (div_mul_cancel₀ s he))
    let w : Iic s := ⟨v*e,hv⟩
    have hm : Measurable[MeasurableSpace.comap H inferInstance]
        (fun b => H b w i * Real.sqrt 2 / Real.sqrt (e : ℝ)) :=
      (((measurable_pi_apply i).comp ((measurable_pi_apply w).comp (comap_measurable H))).mul_const _).div_const _
    convert hm using 1
    funext b
    have he' : Real.sqrt (e : ℝ) ≠ 0 := by positivity
    change b i v = wienerAngle (e : ℝ) b ((v*e : ℝ≥0) : ℝ) i * _ / _
    rw [wienerAngle_coe_time]
    simp only [angleAt, mul_div_cancel_right₀ v he]
    field_simp
  · apply MeasurableSpace.comap_le_comap_of_eq_comp H
      (Measurable.of_eval fun u => measurable_physicalAngle n e u)
    funext b u i
    change wienerAngle (e : ℝ) b (u.val : ℝ) i =
      wienerAngle (e : ℝ) (stoppedWienerField (s/e) b) (u.val : ℝ) i
    rw [wienerAngle_coe_time, wienerAngle_coe_time]
    simp only [angleAt, stoppedWienerField, stoppedWienerPath, ContinuousMap.coe_mk,
      min_eq_left (div_le_div_of_nonneg_right u.property (by positivity : 0 ≤ e))]

end H2Path.Model.ResearchQuestion
