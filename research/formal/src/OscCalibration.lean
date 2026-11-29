import OscModulus
import OscForward
import OscCurrent
import OscModes

noncomputable section
open MeasureTheory Set
namespace H2Path.Model.ResearchQuestion

theorem osc_zero_frequency_weights (n : ℕ) {j : ℕ} (hj : j < 2) :
    oscModeWeight n j = 0 := by
  funext i
  interval_cases j <;> simp [oscModeWeight,trigTest,waveNumber]

theorem osc_zero_frequency_corrector (n : ℕ) {j : ℕ} (hj : j < 2) :
    oscCorrector (oscModeWeight n j) = 0 := by
  rw [osc_zero_frequency_weights n hj]
  simp [oscCorrector]

/-- Both constant spatial modes have vanishing macroscopic drift and compensated
martingale, pointwise for all physical input paths and states. -/
theorem osc_zero_frequency_terms {n j : ℕ} (hj : j < 2) (ω ε : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) (p : State n × WienerField n) :
    oscWeightedU ω (oscModeWeight n j) p.1 = 0 ∧
    quadraticValue (oscCorrector (oscModeWeight n j)) p.1 = 0 ∧
    oscForward ω ε (oscCorrector (oscModeWeight n j)) T hT t p = 0 := by
  rw [osc_zero_frequency_corrector n hj,osc_zero_frequency_weights n hj]
  simp [oscWeightedU,quadraticValue,oscForward,referenceMartingaleProcess_zero_form]

theorem osc_reference_zero_window_event (n j : ℕ) (ω : ℝ) (ε : ℕ → ℝ) (h : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    modeModulusEvent 0 h r (fun p t => referenceTestValue ω ε 0 le_rfl j t n p) = ∅ :=
  osc_zero_horizon_event _ hr _

theorem osc_actual_equal_time_increments {n} (ω : ℝ) (ε : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : ℕ) (t : ℝ) (p : State n × WienerField n) :
    referenceTestValue ω ε T hT j t n p - referenceTestValue ω ε T hT j t n p = 0 ∧
    (∫ r in Icc t t, oscWeightedU ω (oscModeWeight n j)
      (physicalReference ω ε T hT n ((p.1,0,0),p.2) r)) = 0 ∧
    oscForward ω (ε n) (oscCorrector (oscModeWeight n j)) T hT t p -
      oscForward ω (ε n) (oscCorrector (oscModeWeight n j)) T hT t p = 0 := by simp

end H2Path.Model.ResearchQuestion
