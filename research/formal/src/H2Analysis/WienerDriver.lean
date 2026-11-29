import H2Analysis.SiteCoupling
import BrownianMotion.Gaussian.BrownianMotion

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace H2Path.Model

abbrev WienerPath := C(ℝ≥0, ℝ)

def brownianTrajectory (u : ℝ≥0 → ℝ) : WienerPath :=
  ⟨fun t => brownian t u, continuous_brownian u⟩

theorem measurable_brownianTrajectory : Measurable brownianTrajectory :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_brownian t

/-- A concrete probability law on continuous paths. -/
def wienerLaw : ProbabilityMeasure WienerPath :=
  ProbabilityMeasure.map (⟨gaussianLimit, inferInstance⟩ : ProbabilityMeasure (ℝ≥0 → ℝ))
    brownianTrajectory

theorem wienerLaw_isBrownian :
    IsBrownianReal (fun t (u : WienerPath) => u t) (wienerLaw : Measure WienerPath) where
  cont := Filter.Eventually.of_forall fun u => u.continuous
  hasLaw I := by
    let f : WienerPath → (I → ℝ) := fun u i => u i.1
    have hf : Measurable f := Measurable.of_eval fun i => (continuous_eval_const i.1).measurable
    refine ⟨hf.aemeasurable, ?_⟩
    change ((gaussianLimit.map brownianTrajectory).map f) = _
    rw [Measure.map_map hf measurable_brownianTrajectory]
    exact (isBrownianReal_brownian.hasLaw I).map_eq

/-- An arbitrary one-site coupling with the correct two marginals lifts to the
original clocked law and independent standard Wiener drivers across sites. -/
theorem lift_coupled_wiener {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (n : ℕ) (ν : ProbabilityMeasure (Plane × WienerPath))
    (hy : (ν : Measure (Plane × WienerPath)).fst = Measure.pi (fun _ : Fin 2 => coordinateHaar))
    (hB : (ν : Measure (Plane × WienerPath)).snd = wienerLaw) :
    ∃ κ : ProbabilityMeasure (Sample n × (Site n → WienerPath)),
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.fst = laws n ∧
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.snd = Measure.pi (fun _ : Site n => (wienerLaw : Measure WienerPath)) ∧
      (κ : Measure (Sample n × (Site n → WienerPath))).map (fun x => (x.1.2.1, x.2)) = iidSiteCoupling n ν ∧
      (κ : Measure (Sample n × (Site n → WienerPath))).map (fun x => (x.1.1, (x.1.2.1, x.2))) =
        ((laws n : Measure (Sample n)).map Prod.fst).prod (iidSiteCoupling n ν) := by
  obtain ⟨κ,hf,hfd,hprod⟩ := legalInitial_lift_siteCoupling hl n ν hy
  refine ⟨κ,hf,?_,hfd,hprod⟩
  have mp : Measurable fun x : Sample n × (Site n → WienerPath) => (x.1.2.1,x.2) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  have hh := congrArg (Measure.map (Prod.snd : Field n × (Site n → WienerPath) → _)) hfd
  rw [Measure.map_map measurable_snd mp] at hh
  exact hh.trans ((iidSiteCoupling_snd n ν).trans (by rw [hB]))

/-- Without a strong approximation one can already realize the original sample
and independent standard Wiener drivers. This theorem claims only their marginals. -/
theorem original_law_with_wiener_drivers {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (n : ℕ) :
    ∃ κ : ProbabilityMeasure (Sample n × (Site n → WienerPath)),
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.fst = laws n ∧
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.snd = Measure.pi (fun _ : Site n => (wienerLaw : Measure WienerPath)) := by
  let H := Measure.pi (fun _ : Fin 2 => coordinateHaar)
  let ν : ProbabilityMeasure (Plane × WienerPath) := ⟨H.prod (wienerLaw : Measure WienerPath), inferInstance⟩
  have hy : (ν : Measure (Plane × WienerPath)).fst = H := by
    change (H.prod (wienerLaw : Measure WienerPath)).map Prod.fst = H
    simp
  have hB : (ν : Measure (Plane × WienerPath)).snd = wienerLaw := by
    change (H.prod (wienerLaw : Measure WienerPath)).map Prod.snd = _
    simp
  obtain ⟨κ,h1,h2,_,_⟩ := lift_coupled_wiener hl n ν hy hB
  exact ⟨κ,h1,h2⟩

end H2Path.Model

