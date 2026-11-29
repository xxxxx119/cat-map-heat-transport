import H2Analysis.Energy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

noncomputable section
open Finset Real
open scoped BigOperators

namespace H2Path.Model

private def energyCoordinates {n : ℕ} (ω : ℝ) (z : State n) (i : Site n) : Fin 6 → ℝ :=
  ![z.2 i 0, z.2 i 1, z.1 i 0-z.1 (prev i) 0, z.1 i 1-z.1 (prev i) 1,
    ω*z.1 i 0, ω*z.1 i 1]

private theorem energyAt_nonneg' {n : ℕ} (ω : ℝ) (z : State n) (i : Site n) : 0 ≤ energyAt ω z i := by
  unfold energyAt
  positivity

private theorem local_energy_cauchy {n : ℕ} (ω : ℝ) (z v : State n) (i : Site n) :
    |energyAt ω z i-energyAt ω v i| ≤ √(energyAt ω (z-v) i)*√(energyAt ω (z+v) i) := by
  let d := energyCoordinates ω (z-v) i
  let p := energyCoordinates ω (z+v) i
  have hs (x : State n) : ∑ c : Fin 6, (energyCoordinates ω x i c)^2 = 2*energyAt ω x i := by
    simp [energyCoordinates,energyAt, Fin.sum_univ_succ]
    ring
  have hb : ∑ c : Fin 6, d c*p c = 2*(energyAt ω z i-energyAt ω v i) := by
    simp [d,p,energyCoordinates,energyAt,Fin.sum_univ_succ]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6)) d p
  rw [hb,show ∑ c, d c^2 = _ from hs (z-v), show ∑ c, p c^2 = _ from hs (z+v)] at h
  rw [← Real.sqrt_mul (energyAt_nonneg' _ _ _)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [h]

theorem observe_sub_le_energies {n : ℕ} (ω : ℝ) (z v : State n) (φ : ℝ → ℝ)
    (hφ : ∀ x, |φ x| ≤ 1) :
    |observe ω z φ - observe ω v φ| ≤ √(totalEnergy ω (z-v)) * √(totalEnergy ω (z+v)) / size n := by
  have hn : 0 < size n := by dsimp [size]; positivity
  rw [observe, observe, ← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum fun i _ => ?_) (Real.sum_sqrt_mul_sqrt_le Finset.univ
    (energyAt_nonneg' ω (z-v)) (energyAt_nonneg' ω (z+v)))
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hφ _)).trans (local_energy_cauchy ω z v i)

theorem observe_shell_squared_stability {n : ℕ} (ω : ℝ) (z v : State n) (φ : ℝ → ℝ)
    (hφ : ∀ x, |φ x| ≤ 1) (hz : totalEnergy ω z = size n) (hv : totalEnergy ω v = size n) :
    (observe ω z φ-observe ω v φ)^2 ≤ 4*totalEnergy ω (z-v) / size n := by
  have hn : 0 < size n := by dsimp [size]; positivity
  have hpar (i : Site n) : energyAt ω (z+v) i + energyAt ω (z-v) i =
      2*(energyAt ω z i + energyAt ω v i) := by
    simp [energyAt, Fin.sum_univ_two]
    ring
  have hp : totalEnergy ω (z+v) + totalEnergy ω (z-v) = 2*(totalEnergy ω z + totalEnergy ω v) := by
    simpa only [totalEnergy, ← Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_congr
      (rfl : (Finset.univ : Finset (Site n)) = Finset.univ) (fun i _ => hpar i)
  rw [hz,hv] at hp
  have hd : 0 ≤ totalEnergy ω (z-v) := Finset.sum_nonneg (fun i _ => energyAt_nonneg' _ _ i)
  have hs : 0 ≤ totalEnergy ω (z+v) := Finset.sum_nonneg (fun i _ => energyAt_nonneg' _ _ i)
  have hobs := (le_div_iff₀ hn).mp (observe_sub_le_energies ω z v φ hφ)
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hn.le) hobs 2
  rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hs] at hsq
  have hsum : totalEnergy ω (z+v) ≤ 4*size n := by linarith
  apply (le_div_iff₀ hn).mpr
  apply (mul_le_mul_iff_of_pos_right hn).mp
  nlinarith only [hsq,mul_le_mul_of_nonneg_left hsum hd]

end H2Path.Model

