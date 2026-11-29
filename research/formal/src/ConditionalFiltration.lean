import DynkinIncrements
import Mathlib.Probability.Process.Filtration

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

def stoppedWienerPath (a : ℝ≥0) (b : WienerPath) : WienerPath :=
  ⟨fun u => b (min u a), b.continuous.comp (continuous_id.min continuous_const)⟩

def futureWienerPath (a : ℝ≥0) (b : WienerPath) : WienerPath :=
  ⟨fun u => b (a+u) - b a, (b.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const⟩

def stoppedWienerField {n : ℕ} (a : ℝ≥0) (b : WienerField n) : WienerField n :=
  fun i => stoppedWienerPath a (b i)

def futureWienerField {n : ℕ} (a : ℝ≥0) (b : WienerField n) : WienerField n :=
  fun i => futureWienerPath a (b i)

theorem measurable_stoppedWienerPath (a : ℝ≥0) : Measurable (stoppedWienerPath a) :=
  ContinuousMap.measurable_iff_eval.mpr fun u => (continuous_eval_const (min u a)).measurable

theorem measurable_futureWienerPath (a : ℝ≥0) : Measurable (futureWienerPath a) :=
  ContinuousMap.measurable_iff_eval.mpr fun u =>
    (continuous_eval_const (a+u)).measurable.sub (continuous_eval_const a).measurable

theorem measurable_stoppedWienerField {n : ℕ} (a : ℝ≥0) :
    Measurable (stoppedWienerField (n:=n) a) :=
  Measurable.of_eval fun i => (measurable_stoppedWienerPath a).comp (measurable_pi_apply i)

theorem measurable_futureWienerField {n : ℕ} (a : ℝ≥0) :
    Measurable (futureWienerField (n:=n) a) :=
  Measurable.of_eval fun i => (measurable_futureWienerPath a).comp (measurable_pi_apply i)

def physicalFiltration (n : ℕ) (e : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (WienerField n)) where
  seq s := MeasurableSpace.comap (stoppedWienerField (n:=n) (s/e)) inferInstance
  mono' := by
    intro s t hst
    apply MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_stoppedWienerField (s/e))
    funext b i
    ext u
    change b i (min u (s/e)) = b i (min (min u (s/e)) (t/e))
    rw [min_eq_left ((min_le_right u (s/e)).trans (div_le_div_of_nonneg_right hst (by positivity)))]
  le' s := (measurable_stoppedWienerField (s/e)).comap_le

theorem measurable_stoppedWienerField_physical (n : ℕ) (e s : ℝ≥0) :
    Measurable[physicalFiltration n e s] (stoppedWienerField (n:=n) (s/e)) :=
  comap_measurable _

/-- The product-coordinate and compact-open Borel σ-fields agree on continuous paths. -/
private theorem wienerPath_comap_eval :
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap
      (fun b : WienerPath => (b : ℝ≥0 → ℝ)) = (inferInstance : MeasurableSpace WienerPath) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem futureWienerPath_hasLaw (a : ℝ≥0) :
    HasLaw (futureWienerPath a) (wienerLaw : Measure WienerPath) wienerLaw := by
  let val := fun b : WienerPath => (b : ℝ≥0 → ℝ)
  have mv : Measurable val := Measurable.of_eval fun u => (continuous_eval_const u).measurable
  have mf := measurable_futureWienerPath a
  have raw {X : WienerPath → (ℝ≥0 → ℝ)} (mX : Measurable X)
      (hX : IsPreBrownianReal (fun t b => X b t) (wienerLaw : Measure WienerPath)) :
      IsProjectiveLimit ((wienerLaw : Measure WienerPath).map X) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict mX]
    exact (hX.hasLaw I).map_eq
  have hval := raw mv wienerLaw_isBrownian.toIsPreBrownianReal
  have hfval := raw (mv.comp mf) (wienerLaw_isBrownian.shift a).toIsPreBrownianReal
  have eq := hfval.unique hval
  rw [← Measure.map_map mv mf] at eq
  refine ⟨mf.aemeasurable, ?_⟩
  ext S hS
  have hB : MeasurableSet[(inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap val] S :=
    wienerPath_comap_eval.ge S hS
  obtain ⟨T, hT, rfl⟩ := hB
  exact (Measure.map_apply mv hT).symm.trans
    ((congrArg (fun Q : Measure (ℝ≥0 → ℝ) => Q T) eq).trans (Measure.map_apply mv hT))

private theorem measurable_toWienerPath {Ω : Type*} {m : MeasurableSpace Ω} (f : Ω → WienerPath)
    (h : ∀ t, Measurable[m] fun b => f b t) : Measurable[m] f :=
  ContinuousMap.measurable_iff_eval.mpr h

theorem indepFun_stopped_futureWienerPath (a : ℝ≥0) :
    IndepFun (stoppedWienerPath a) (futureWienerPath a) (wienerLaw : Measure WienerPath) := by
  let past := fun (b : WienerPath) (u : Iic a) => b u
  let future := fun (b : WienerPath) (u : ℝ≥0) => b (a+u) - b a
  have H : IndepFun past future (wienerLaw : Measure WienerPath) :=
    (wienerLaw_isBrownian.indepFun_shift a).symm
  apply indep_of_indep_of_le H
  · apply Measurable.comap_le
    apply measurable_toWienerPath
    intro u
    exact (measurable_pi_apply (⟨min u a,min_le_right u a⟩ : Iic a)).comp (comap_measurable past)
  · apply Measurable.comap_le
    apply measurable_toWienerPath
    intro u
    exact (measurable_pi_apply u).comp (comap_measurable future)

theorem futureWienerField_hasLaw (n : ℕ) (a : ℝ≥0) :
    HasLaw (futureWienerField (n:=n) a) (siteWienerLaw n) (siteWienerLaw n) :=
  (measurePreserving_pi (fun _ : Site n => (wienerLaw : Measure WienerPath))
    (fun _ : Site n => (wienerLaw : Measure WienerPath))
    (fun _ => (futureWienerPath_hasLaw a).measurePreserving (measurable_futureWienerPath a))).hasLaw

theorem indepFun_stopped_futureWienerField (n : ℕ) (a : ℝ≥0) :
    IndepFun (stoppedWienerField (n:=n) a) (futureWienerField a) (siteWienerLaw n) := by
  let W := (wienerLaw : Measure WienerPath)
  let μ := W.map (stoppedWienerPath a)
  have mS := measurable_stoppedWienerPath a
  have mF := measurable_futureWienerPath a
  have lawS : HasLaw (stoppedWienerPath a) μ W := ⟨mS.aemeasurable,rfl⟩
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map_iff mS.aemeasurable |>.mpr inferInstance
  have pS := lawS.measurePreserving mS
  have pSF := ((indepFun_stopped_futureWienerPath a).hasLaw_prod lawS (futureWienerPath_hasLaw a)).measurePreserving (mS.prodMk mF)
  have hOld := (measurePreserving_pi (fun _ : Site n => W) (fun _ : Site n => μ) (fun _ => pS)).hasLaw
  apply (indepFun_iff_hasLaw_prodMk_prod hOld (futureWienerField_hasLaw n a)).mpr
  exact ((measurePreserving_arrowProdEquivProdArrow WienerPath WienerPath (Site n)
    (fun _ => μ) (fun _ => W)).comp
    (measurePreserving_pi (fun _ : Site n => W) (fun _ : Site n => μ.prod W) (fun _ => pSF))).hasLaw

theorem indep_physical_futureWienerField (n : ℕ) (e s : ℝ≥0) :
    Indep (physicalFiltration n e s)
      (MeasurableSpace.comap (futureWienerField (n:=n) (s/e)) inferInstance) (siteWienerLaw n) :=
  indepFun_stopped_futureWienerField n (s/e)

theorem wienerAngle_add_eq_future {n : ℕ} (e s u : ℝ≥0) (b : WienerField n) (i : Site n) :
    wienerAngle (e : ℝ) b ((s+u : ℝ≥0) : ℝ) i - wienerAngle (e : ℝ) b s i =
      wienerAngle (e : ℝ) (futureWienerField (s/e) b) u i := by
  simp only [wienerAngle_coe_time, angleAt, futureWienerField, futureWienerPath,
    ContinuousMap.coe_mk, add_div, mul_sub, sub_div]

end H2Path.Model.ResearchQuestion
