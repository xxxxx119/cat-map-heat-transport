import ConditionalRestart
import H2Analysis.ReferenceFixed

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

/-- A mode at time t on the originally selected horizon T agrees pathwise
with its value on the shorter horizon. The drivers and initial state agree. -/
theorem heat_reference_horizon {n} (ω : ℝ) (ε : ℕ → ℝ) {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) (j : ℕ) (p : State n × WienerField n) :
    referenceTestValue ω ε T hT j t n p = referenceTestValue ω ε t ht.1 j t n p := by
  unfold referenceTestValue physicalReference
  congr 1
  exact referenceState_horizon_consistent _ _ _ _ _ _ (mul_nonneg (sq_nonneg _) ht.1)
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) le_rfl

end H2Path.Model.ResearchQuestion
