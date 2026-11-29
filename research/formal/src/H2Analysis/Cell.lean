import H2Analysis.Model
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace H2Path.Model

/-- The actual frozen-cell cat generator, as a real linear map. -/
def cellGeneratorLinear {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ) :
    State n →ₗ[ℝ] State n where
  toFun := cellGenerator ω ε y k
  map_add' u v := by
    apply Prod.ext
    · rfl
    · funext i d
      by_cases hd : d = 0 <;>
        simp [cellGenerator, quarterTurn, hd] <;> ring
  map_smul' a v := by
    apply Prod.ext
    · rfl
    · funext i d
      by_cases hd : d = 0 <;>
        simp [cellGenerator, quarterTurn, hd] <;> ring

/-- Continuity follows in this finite-dimensional state space. -/
def cellGeneratorCLM {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ) :
    State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap (cellGeneratorLinear ω ε y k)

/-- The series used by the challenge converges for every frozen physical cell,
including arbitrary elapsed time and every initial vector. -/
theorem cellSeries_summable {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ) (d : ℝ)
    (z : State n) :
    Summable (fun j : ℕ => (d^j / (j.factorial : ℝ)) •
      ((cellGenerator ω ε y k)^[j] z)) := by
  let A := cellGeneratorCLM ω ε y k
  have hg : (A : State n → State n) = cellGenerator ω ε y k := rfl
  rw [← hg]
  have hi (j : ℕ) : ‖(⇑A)^[j] z‖ ≤ ‖A‖^j * ‖z‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        _ ≤ ‖A‖ * ‖(⇑A)^[j] z‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (‖A‖^j * ‖z‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg A)
        _ = _ := by ring
  apply ((Real.summable_pow_div_factorial (|d| * ‖A‖)).mul_right ‖z‖).of_norm_bounded
  intro j
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ j.factorial), mul_pow]
  calc
    _ ≤ (|d|^j / (j.factorial : ℝ)) * (‖A‖^j * ‖z‖) :=
      mul_le_mul_of_nonneg_left (hi j) (by positivity)
    _ = _ := by ring

/-- HasSum ties convergence directly to the concrete cellFlow used by catState. -/
theorem cellFlow_hasSum {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ) (d : ℝ)
    (z : State n) :
    HasSum (fun j : ℕ => (d^j / (j.factorial : ℝ)) •
      ((cellGenerator ω ε y k)^[j] z)) (cellFlow (cellGenerator ω ε y k) d z) :=
  (cellSeries_summable ω ε y k d z).hasSum

theorem cellFlow_zero {n : ℕ} (g : State n → State n) (z : State n) :
    cellFlow g 0 z = z := by
  unfold cellFlow
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

theorem elapsed_zero (σ ε : ℝ) (k : ℕ) : elapsed σ ε 0 k = 0 := by
  unfold elapsed
  apply max_eq_left
  exact sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))

/-- Initial datum of the concrete, clock-dependent folded trajectory. -/
theorem catState_zero {n : ℕ} (ω ε : ℝ) (w : Sample n) (hσ : w.2.2 ∈ unitInterval) :
    catState ω ε w 0 = w.1 := by
  have hf : ⌊w.2.2⌋₊ = 0 := Nat.floor_eq_zero.mpr hσ.2
  simp [catState, hf, elapsed_zero, cellFlow_zero, List.range_succ]

end H2Path.Model
