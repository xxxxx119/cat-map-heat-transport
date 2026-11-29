import H2Analysis.RawWienerCurve
import H2Analysis.WeightedForcing
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace H2Path.Model

/-- Physical-time integral of the response carried by the slow state and the Wiener field. -/
def referenceWeightIntegral {n : ℕ} (ω ε τ : ℝ) (hτ : 0 ≤ τ) (i : Site n)
    (p : State n × WienerField n) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 τ, ENNReal.ofReal (siteResponseWeight ω
    (referenceCurve ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2) p.1 τ hτ s) i)

/-- Clipping the time variable gives an everywhere measurable representative for
the time-restricted raw response density. -/
def clippedResponseWeight {n : ℕ} (ω ε τ : ℝ) (hτ : 0 ≤ τ) (i : Site n)
    (v : (State n × WienerField n) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (siteResponseWeight ω (referenceCurve ω (wienerAngle ε v.1.2)
    (continuous_wienerAngle ε v.1.2) v.1.1 τ hτ (projIcc 0 τ hτ v.2)) i)

theorem measurable_clippedResponseWeight {n : ℕ} (ω ε τ : ℝ) (hτ : 0 ≤ τ) (i : Site n) :
    Measurable (clippedResponseWeight ω ε τ hτ i) := by
  have hclip : Continuous (fun v : (State n × WienerField n) × ℝ =>
      (v.1,projIcc 0 τ hτ v.2)) := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have hw : Continuous (fun z : State n => siteResponseWeight ω z i) := by
    unfold siteResponseWeight elasticForce
    fun_prop
  exact ENNReal.measurable_ofReal.comp (hw.comp ((continuous_raw_wienerCurve ω ε hτ).comp hclip)).measurable

theorem referenceWeightIntegral_eq_clipped {n : ℕ} (ω ε τ : ℝ) (hτ : 0 ≤ τ) (i : Site n)
    (p : State n × WienerField n) :
    referenceWeightIntegral ω ε τ hτ i p =
      ∫⁻ s in Ioc 0 τ, clippedResponseWeight ω ε τ hτ i (p,s) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [clippedResponseWeight, projIcc_of_mem hτ (Ioc_subset_Icc_self hs)]

theorem measurable_time_integrated_response {n : ℕ} (ω ε τ : ℝ) (hτ : 0 ≤ τ) (i : Site n) :
    Measurable (referenceWeightIntegral ω ε τ hτ i) := by
  have heq := funext (referenceWeightIntegral_eq_clipped ω ε τ hτ i)
  rw [heq]
  exact (measurable_clippedResponseWeight ω ε τ hτ i).lintegral_prod_right'

end H2Path.Model
