import H2Analysis.Marginal
import H2Analysis.MeasurableCat

/-! Law of the whole original sequence of microcell observables at every site. -/
noncomputable section
open MeasureTheory
namespace H2Path.Model

def siteHistory (y : Plane) (k : ℕ) : ℝ := observable ((catMap^[k]) y)

theorem measurable_siteHistory : Measurable siteHistory := by
  apply Measurable.of_eval
  intro k
  have ho : Measurable observable := by unfold observable; fun_prop
  exact ho.comp (measurable_catMap.iterate k)

def siteHistoryLaw : Measure (ℕ → ℝ) :=
  (Measure.pi (fun _ : Fin 2 => coordinateHaar)).map siteHistory

instance : IsProbabilityMeasure siteHistoryLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_siteHistory.aemeasurable).mpr inferInstance

/-- Pushing Haar fields to all the actual orbit observations produces a product across sites. -/
theorem fieldHaar_siteHistories (n : ℕ) :
    (fieldHaar n).map (fun y i => siteHistory (y i)) =
      Measure.pi (fun _ : Site n => siteHistoryLaw) := by
  exact Measure.pi_map_pi (fun _ => measurable_siteHistory.aemeasurable)

/-- The site's entire history can have temporal dependence. The different histories are
independent of one another and of the entire initial slow state under the original law. -/
theorem legalInitial_slow_siteHistories {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) :
    (laws n : Measure (Sample n)).map
        (fun w => (w.1, fun i : Site n => siteHistory (w.2.1 i))) =
      ((laws n : Measure (Sample n)).map Prod.fst).prod
        (Measure.pi (fun _ : Site n => siteHistoryLaw)) := by
  let F (y : Field n) (i : Site n) := siteHistory (y i)
  have hF : Measurable F := .of_eval (fun i => measurable_siteHistory.comp (measurable_pi_apply i))
  have hm : Measurable (fun w : Sample n => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let g : State n × Field n → State n × (Site n → ℕ → ℝ) := Prod.map id F
  have hg : Measurable g := measurable_id.prodMap hF
  have he := congrArg (Measure.map g) (legalInitial_slow_fast_marginal h n)
  rw [Measure.map_map hg hm,
    show Measure.map g (((laws n : Measure (Sample n)).map Prod.fst).prod (fieldHaar n)) =
      ((laws n : Measure (Sample n)).map Prod.fst).prod ((fieldHaar n).map F) by
        simpa only [g, Measure.map_id] using
          (Measure.map_prod_map ((laws n : Measure (Sample n)).map Prod.fst)
            (fieldHaar n) (measurable_id (α := State n)) hF).symm,
    fieldHaar_siteHistories] at he
  exact he

end H2Path.Model
