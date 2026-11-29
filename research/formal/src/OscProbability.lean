import OscMax
import OscBracketCost
import H2Analysis.ReferenceGrid

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

theorem osc_corrector_max_cost {n} {ω K ε : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (he : 0 < ε) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ((slowLaw laws n).prod (siteWienerLaw n))
      (modeErrorEvent T a (fun p t => oscForward ω ε (oscCorrector (oscModeWeight n j)) T hT t p))
        ≤ ENNReal.ofReal (oscCostCoefficient j*T*K/(size n*a^2)) := by
  let B := oscCorrector (oscModeWeight n j)
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let M := fun (t : Icc (0:ℝ) T) => oscForward ω ε B T hT t.val
  have hM := oscForward_martingale hω he hl B (oscCorrector_symmetric _) hT
  have hsq (t : Icc (0:ℝ) T) : Integrable (fun p => (M t p)^2) μ :=
    (osc_corrector_diffusive_cost hω hl hK he hT t.property j).1
  have event : modeErrorEvent T a (fun p t => oscForward ω ε B T hT t p) = {p | ∃ t : Icc (0:ℝ) T, a < |M t p|} := by
    ext p
    constructor
    · rintro ⟨t,ht,h⟩; exact ⟨⟨t,ht⟩,h⟩
    · rintro ⟨⟨t,ht⟩,h⟩; exact ⟨t,ht,h⟩
  rw [event]
  apply (continuous_martingale_weak_max hT hM hsq (oscForward_continuous ω ε B hT) ha).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (osc_corrector_diffusive_cost hω hl hK he hT (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩) j).2

theorem osc_corrector_max_vanishes {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => ((slowLaw laws n).prod (siteWienerLaw n))
      (modeErrorEvent T a (fun p t => oscForward ω (ε n) (oscCorrector (oscModeWeight n j)) T hT t p)))
      atTop (𝓝 0) := by
  have hs : Tendsto size atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n => (oscCostCoefficient j*T*K/a^2)/size n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ => (0:ℝ≥0∞)) tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal H) (fun _ => zero_le) ?_
  intro n
  change _ ≤ ENNReal.ofReal (oscCostCoefficient j*T*K/a^2/size n)
  rw [div_div,mul_comm (a^2)]
  exact osc_corrector_max_cost hω hl hK (he n) hT j ha

end H2Path.Model.ResearchQuestion
