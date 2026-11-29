import ConditionalCompensator
import ConditionalFiltration
import ConditionalRestart

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace H2Path.Model.ResearchQuestion

theorem drivenPath_stopped {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) {τ r : ℝ}
    (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (hrs : r ≤ s) (b : WienerField n) :
    drivenPath ω e z τ hτ r b =
      drivenPath ω e z τ hτ r (stoppedWienerField (s/e) b) := by
  apply referenceState_causal ω _ _ _ _ z hτ hτ hr.1 hr.2 hr.2
  intro x hx
  let u : ℝ≥0 := ⟨x,hx.1⟩
  have hus : u ≤ s := hx.2.trans hrs
  have hle : u/e ≤ s/e := div_le_div_of_nonneg_right hus (by positivity)
  funext i
  change wienerAngle (e:ℝ) b (u:ℝ) i = wienerAngle (e:ℝ) _ (u:ℝ) i
  rw [wienerAngle_coe_time,wienerAngle_coe_time]
  change _ = Real.sqrt (e:ℝ) * b i (min (u/e) (s/e)) / Real.sqrt 2
  rw [min_eq_left hle]
  rfl

theorem referenceCompensator_stopped {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) (B : BilinearForm n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) (hts : t ≤ s) (b : WienerField n) :
    referenceCompensator ω e z B τ hτ t b =
      referenceCompensator ω e z B τ hτ t (stoppedWienerField (s/e) b) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  exact congrArg (quadraticGenerator ω B)
    (drivenPath_stopped ω e s z hτ ⟨hr.1,hr.2.trans ht.2⟩ (hr.2.trans hts) b)

section history
variable {n : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    (ω : ℝ) (e s : ℝ≥0) {Z : Ω → State n} {W : Ω → WienerField n}
    (hZ : Measurable Z) (hW : Measurable (fun u => stoppedWienerField (s/e) (W u)))
include hZ hW

theorem measurable_drivenPath_from_history {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ)
    (hrs : r ≤ s) :
    Measurable (fun u => drivenPath ω e (Z u) τ hτ r (W u)) := by
  have H := (continuous_drivenPath_joint_at_time ω e hτ r hr).measurable.comp (hZ.prodMk hW)
  simpa only [Function.comp_def,← drivenPath_stopped ω e s _ hτ hr hrs] using H

theorem measurable_referenceCompensator_from_history (B : BilinearForm n)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (hrs : r ≤ s) :
    Measurable (fun u => referenceCompensator ω e (Z u) B τ hτ r (W u)) := by
  have H := (measurable_referenceCompensator_joint ω e B hτ hr).comp (hZ.prodMk hW)
  simpa only [Function.comp_def,← referenceCompensator_stopped ω e s _ B hτ hr hrs] using H

theorem measurable_referenceMartingaleProcess_from_history (B : BilinearForm n)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (hrs : r ≤ s) :
    Measurable (fun u => referenceMartingaleProcess ω e (Z u) B τ hτ r (W u)) := by
  have F := (continuous_quadraticValue B).measurable
  exact ((F.comp (measurable_drivenPath_from_history ω e s hZ hW hτ hr hrs)).sub
    (F.comp (measurable_drivenPath_from_history ω e s hZ hW hτ ⟨le_rfl,hτ⟩ s.2))).sub
      (measurable_referenceCompensator_from_history ω e s hZ hW B hτ hr hrs)
end history

theorem stronglyMeasurable_referenceMartingaleProcess_physical {n} (ω : ℝ) (e : ℝ≥0)
    (z : State n) (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ≥0) (htτ : (t:ℝ) ≤ τ) :
    StronglyMeasurable[physicalFiltration n e t] (referenceMartingaleProcess ω e z B τ hτ t) :=
  (measurable_referenceMartingaleProcess_from_history ω e t (measurable_const (a := z))
    (W := id) (measurable_stoppedWienerField_physical n e t) B hτ ⟨t.2,htτ⟩ le_rfl).stronglyMeasurable

theorem stronglyMeasurable_referenceMartingaleProcess_joint {n} (ω : ℝ) (e : ℝ≥0)
    (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ≥0) (htτ : (t:ℝ) ≤ τ) :
    StronglyMeasurable[MeasurableSpace.prod inferInstance (physicalFiltration n e t)]
      (fun p : State n × WienerField n => referenceMartingaleProcess ω e p.1 B τ hτ t p.2) := by
  apply Measurable.stronglyMeasurable
  apply measurable_referenceMartingaleProcess_from_history ω e t (Z := Prod.fst) (W := Prod.snd)
    measurable_fst _ B hτ ⟨t.2,htτ⟩ le_rfl
  exact (measurable_stoppedWienerField_physical n e t).comp measurable_snd

end H2Path.Model.ResearchQuestion
