import HeatDiffusiveClock
import ConditionalCalibration

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

def oscForward {n} (ω ε : ℝ) (B : BilinearForm n) (T : ℝ) (hT : 0 ≤ T)
    (t : ℝ) (p : State n × WienerField n) : ℝ :=
  referenceMartingaleProcess ω ε p.1 B ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT) ((size n)^2*t) p.2 / (size n)^2

theorem oscForward_martingale {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (B : BilinearForm n)
    (hB : ∀ x y, B x y = B y x) {T : ℝ} (hT : 0 ≤ T) :
    Martingale (fun (t : Icc (0:ℝ) T) => oscForward ω ε B T hT t)
      (diffusiveHeatFiltration n ε.toNNReal T) ((slowLaw laws n).prod (siteWienerLaw n)) := by
  have H := slowLaw_reference_martingale hω hl (Real.toNNReal_pos.mpr he) B hB
    (mul_nonneg (sq_nonneg (size n)) hT)
  have H' := martingale_heatClock (laws:=laws) (T:=T) H
  have h := H'.smul ((size n)^2)⁻¹
  simp only [Real.coe_toNNReal _ he.le] at h
  convert h using 1
  funext t p
  simp only [oscForward,Pi.smul_apply,smul_eq_mul,heatClock,mul_comm,div_eq_mul_inv]

theorem oscForward_continuous {n} (ω ε : ℝ) (B : BilinearForm n) {T : ℝ} (hT : 0 ≤ T)
    (p : State n × WienerField n) : Continuous (fun t : Icc (0:ℝ) T => oscForward ω ε B T hT t p) := by
  have h := (continuousOn_referenceMartingaleProcess ω ε p.1 B
    (mul_nonneg (sq_nonneg (size n)) hT) p.2).domRestrict
  have hc : Continuous (heatClock n T) := (continuous_const.mul continuous_subtype_val).subtype_mk _
  exact (h.comp hc).div_const _

theorem oscForward_zero {n} (ω ε : ℝ) (B : BilinearForm n) {T : ℝ} (hT : 0 ≤ T) (p : State n × WienerField n) :
    oscForward ω ε B T hT 0 p = 0 := by simp [oscForward,referenceMartingaleProcess_zero_time]

end H2Path.Model.ResearchQuestion
