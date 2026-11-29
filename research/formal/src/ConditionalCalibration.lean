import ConditionalCompensator
import DynkinCalibration

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

theorem referenceMartingaleProcess_zero_time {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ : ℝ} (hτ : 0 ≤ τ) (b : WienerField n) :
    referenceMartingaleProcess ω ε z B τ hτ 0 b = 0 := by
  simp [referenceMartingaleProcess,referenceCompensator]

theorem referenceMartingaleProcess_zero_horizon {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    (t : Icc (0:ℝ) 0) (b : WienerField n) : referenceMartingaleProcess ω ε z B 0 le_rfl t b = 0 := by
  have h : (t:ℝ) = 0 := le_antisymm t.2.2 t.2.1
  rw [h,referenceMartingaleProcess_zero_time]

theorem referenceCompensatedIncrement_equal_times {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) (b : WienerField n) :
    quadraticValue B (drivenPath ω ε z τ hτ t b) - quadraticValue B (drivenPath ω ε z τ hτ t b) -
      (∫ r in Icc t t, quadraticGenerator ω B (drivenPath ω ε z τ hτ r b)) = 0 := by
  simp

theorem referenceMartingaleProcess_zero_form {n} (ω ε : ℝ) (z : State n)
    {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) (b : WienerField n) :
    referenceMartingaleProcess ω ε z 0 τ hτ t b = 0 := by
  simp [referenceMartingaleProcess,referenceCompensator,quadraticValue,quadraticGenerator]

theorem referenceMartingaleProcess_energy {n} (ω ε : ℝ) (z : State n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) (b : WienerField n) :
    referenceMartingaleProcess ω ε z (energyForm n ω) τ hτ t b = 0 := by
  have hp (r : ℝ) (hr : r ∈ Icc 0 τ) :
      totalEnergy ω (drivenPath ω ε z τ hτ r b) = totalEnergy ω z :=
    referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ hr
  simp [referenceMartingaleProcess,referenceCompensator,quadraticGenerator_energyForm,
    quadraticValue_energyForm,hp t ht,hp 0 ⟨le_rfl,hτ⟩]

end H2Path.Model.ResearchQuestion
