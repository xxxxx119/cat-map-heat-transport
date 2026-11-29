import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace H2Path
/-- Exact quantifier form of the comparator's scalar asymptotic requirement. -/
def PcCostUniform : Prop :=
  ∀ α : ℝ, 4 < α → ∀ T : ℝ, 0 ≤ T → ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ (n : ℝ) ^ (-α) →
      (n : ℝ)^4 * ε * (1 + Real.log (2 + (n : ℝ)^2*T/ε))^4 < η
end H2Path
