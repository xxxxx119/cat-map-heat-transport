import FixedInitialQuadraticDynkin
import DynkinCalibration

noncomputable section
open Set MeasureTheory

namespace H2Path.Model.ResearchQuestion

theorem zero_form_pair {n : ℕ} (ω : ℝ) (x : State n) :
    quadraticValue (0 : BilinearForm n) x = 0 ∧ quadraticGenerator ω (0 : BilinearForm n) x = 0 := by
  simp [quadraticValue,quadraticGenerator]

theorem initial_time_identity {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ b, quadraticValue B (drivenPath ω ε z τ hτ 0 b) ∂siteWienerLaw n) =
      quadraticValue B z + ∫ s in Icc (0 : ℝ) 0,
        ∫ b, quadraticGenerator ω B (drivenPath ω ε z τ hτ s b) ∂siteWienerLaw n := by
  simp [drivenPath,referenceState_initial]

theorem zero_horizon_identity {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0) :
    (∫ b, quadraticValue B (drivenPath ω ε z 0 le_rfl t b) ∂siteWienerLaw n) =
      quadraticValue B z + ∫ s in Icc 0 t,
        ∫ b, quadraticGenerator ω B (drivenPath ω ε z 0 le_rfl s b) ∂siteWienerLaw n := by
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1
  exact initial_time_identity ω ε z B le_rfl

end H2Path.Model.ResearchQuestion
