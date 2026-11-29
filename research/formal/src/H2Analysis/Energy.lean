import H2Analysis.Model
import Mathlib.Tactic.Ring

noncomputable section
namespace H2Path.Model

theorem next_prev {n : ℕ} (i : Site n) : next (prev i) = i := by
  apply Fin.ext
  change (((i.val+n+2) % (n+3) + 1) % (n+3)) = i.val
  rw [Nat.mod_add_mod, show i.val+n+2+1 = i.val+(n+3) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem prev_next {n : ℕ} (i : Site n) : prev (next i) = i := by
  apply Fin.ext
  change (((i.val+1) % (n+3) + n + 2) % (n+3)) = i.val
  rw [Nat.add_assoc, Nat.mod_add_mod, show i.val+1+(n+2) = i.val+(n+3) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

def bondFlux {n : ℕ} (z : State n) (i : Site n) : ℝ :=
  -∑ d : Fin 2, z.2 i d * (z.1 (next i) d - z.1 i d)

/-- The formal directional differential of energyAt in direction dz. -/
def energyRate {n : ℕ} (ω : ℝ) (z dz : State n) (i : Site n) : ℝ :=
  ∑ d : Fin 2, (z.2 i d * dz.2 i d +
    (z.1 i d - z.1 (prev i) d) * (dz.1 i d - dz.1 (prev i) d) +
    ω^2 * z.1 i d * dz.1 i d)

theorem cell_energy_continuity {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ)
    (z : State n) (i : Site n) :
    energyRate ω z (cellGenerator ω ε y k z) i = bondFlux z (prev i) - bondFlux z i := by
  simp [energyRate, bondFlux, cellGenerator, quarterTurn, next_prev, Fin.sum_univ_two]
  ring

theorem cell_energy_rate_sum {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ) (z : State n) :
    (∑ i : Site n, energyRate ω z (cellGenerator ω ε y k z) i) = 0 := by
  simp_rw [cell_energy_continuity]
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  let e : Site n ≃ Site n := ⟨prev, next, next_prev, prev_next⟩
  exact Equiv.sum_comp e (bondFlux z)

/-- The exact second-order expansion identifies energyRate as the true first variation. -/
theorem energyAt_expansion {n : ℕ} (ω : ℝ) (z dz : State n) (i : Site n) (h : ℝ) :
    energyAt ω (z + h • dz) i =
      energyAt ω z i + h * energyRate ω z dz i + h^2 * energyAt ω dz i := by
  simp [energyAt, energyRate, Fin.sum_univ_two]
  ring

end H2Path.Model
