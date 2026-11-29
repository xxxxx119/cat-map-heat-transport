import H2Analysis.Model
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open MeasureTheory
namespace H2Path.Model.ResearchQuestion

abbrev InitialComponent (n : ℕ) := Fin ((n+3)*2)
def initialIndex (n : ℕ) : Site n × Fin 2 ≃ InitialComponent n := finProdFinEquiv

def kineticShellState {n} (e : Site n → ℝ) (s : InitialComponent n → ℝ) : State n :=
  (0, fun i d => Real.sqrt (e i)*s (initialIndex n (i,d)))

theorem kineticShell_energyAt {n} (ω : ℝ) {e : Site n → ℝ} (he : ∀ i, 0 ≤ e i)
    {s : InitialComponent n → ℝ} (hs : ∀ k, s k^2=1) (i : Site n) :
    energyAt ω (kineticShellState e s) i = e i := by
  simp [energyAt,kineticShellState,mul_pow,hs,Real.sq_sqrt (he i)]

theorem kineticDual_bound {n} {ω : ℝ} (a : State n)
    (ha : ∀ z : State n, (linearEval a z)^2 ≤ 2*totalEnergy ω z) :
    ∑ i, ∑ d, (a.2 i d)^2 ≤ 1 := by
  let S := ∑ i, ∑ d, (a.2 i d)^2
  have h := ha (0,a.2)
  have hl : linearEval a (0,a.2) = S := by simp [linearEval,S,pow_two]
  have he : 2*totalEnergy ω ((0,a.2) : State n) = S := by
    unfold totalEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [energyAt]
    ring
  rw [hl,he] at h
  change S ≤ 1
  nlinarith [sq_nonneg (S-1)]

def kineticCoeff {n} (e : Site n → ℝ) (a : State n) (k : InitialComponent n) : ℝ :=
  a.2 ((initialIndex n).symm k).1 ((initialIndex n).symm k).2 * Real.sqrt (e ((initialIndex n).symm k).1)

theorem kineticShell_linearEval {n} (e : Site n → ℝ) (a : State n) (s : InitialComponent n → ℝ) :
    linearEval a (kineticShellState e s) = ∑ k, kineticCoeff e a k * s k := by
  rw [← Equiv.sum_comp (initialIndex n) (fun k => kineticCoeff e a k * s k), Fintype.sum_prod_type]
  simp [kineticCoeff,linearEval,kineticShellState,mul_assoc]

theorem kineticCoeff_sq_bound {n} {ω M : ℝ} (e : Site n → ℝ)
    (he : ∀ i, 0 ≤ e i) (hM : 0 ≤ M) (hle : ∀ i, e i ≤ M) (a : State n)
    (ha : ∀ z : State n, (linearEval a z)^2 ≤ 2*totalEnergy ω z) :
    ∑ k, (kineticCoeff e a k)^2 ≤ M := by
  rw [← Equiv.sum_comp (initialIndex n) (fun k => (kineticCoeff e a k)^2), Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ d, (a.2 i d)^2 * M := by
      gcongr with i _ d _
      simp only [kineticCoeff,Equiv.symm_apply_apply,mul_pow,Real.sq_sqrt (he i)]
      exact mul_le_mul_of_nonneg_left (hle i) (sq_nonneg _)
    _ = (∑ i, ∑ d, (a.2 i d)^2)*M := by simp only [Finset.sum_mul]
    _ ≤ 1*M := mul_le_mul_of_nonneg_right (kineticDual_bound a ha) hM
    _ = M := one_mul _

end H2Path.Model.ResearchQuestion
