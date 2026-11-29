import H2Analysis.Glued
import H2Analysis.Unique
import H2Analysis.MeasurableCat

noncomputable section
open Set MeasureTheory

namespace H2Path.Model

/-- Simultaneous Borel dependence on the full raw sample and time, together with
existence and pathwise uniqueness on the physical half-line for each legal clock. -/
theorem catState_unique_measurable_solution {n : ℕ} {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) :
    (Measurable fun x : Sample n × ℝ => catState ω ε x.1 x.2) ∧
    ∀ w : Sample n, w.2.2 ∈ unitInterval →
      satisfiesCatIVP ω ε w (catState ω ε w) ∧
      ∀ z : ℝ → State n, satisfiesCatIVP ω ε w z → EqOn z (catState ω ε w) (Ici 0) := by
  refine ⟨measurable_catState ω ε, fun w hσ => ?_⟩
  have hcat := catState_satisfiesCatIVP ω hε w hσ
  exact ⟨hcat, fun _ hz => satisfiesCatIVP_unique hω hε hσ hz hcat⟩

end H2Path.Model

