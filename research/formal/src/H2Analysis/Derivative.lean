import H2Analysis.Cell
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace H2Path.Model

/-- On finite-dimensional state vectors the coordinate series in Model is
the operator exponential, evaluated at the same vector. -/
theorem cellFlow_eq_operatorExp {n : ℕ} (A : State n →L[ℝ] State n)
    (d : ℝ) (z : State n) :
    cellFlow A d z = NormedSpace.exp (d • A) z := by
  let ev := ContinuousLinearMap.apply ℝ (State n) z
  have hs := ev.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (d • A))
  calc
    cellFlow A d z = ∑' j : ℕ, ev (((j.factorial : ℝ)⁻¹) • (d • A)^j) := by
      apply tsum_congr
      intro j
      simp [ev, smul_pow, smul_smul, div_eq_mul_inv, mul_comm, pow_apply_eq_iterate]
    _ = NormedSpace.exp (d • A) z := hs.tsum_eq

/-- The frozen-cell original cat ODE holds in the actual state space at
each duration d, for every microscopic forcing index and initial vector. -/
theorem frozenCell_hasDerivAt {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ)
    (z : State n) (d : ℝ) :
    HasDerivAt (fun t : ℝ => cellFlow (cellGenerator ω ε y k) t z)
      (cellGenerator ω ε y k (cellFlow (cellGenerator ω ε y k) d z)) d := by
  let A := cellGeneratorCLM ω ε y k
  change HasDerivAt (fun t : ℝ => cellFlow A t z) (A (cellFlow A d z)) d
  simp_rw [cellFlow_eq_operatorExp]
  exact (ContinuousLinearMap.apply ℝ (State n) z).hasFDerivAt.comp_hasDerivAt d
    (hasDerivAt_exp_smul_const' A d)

/-- The same frozen-cell equation, in the actual punctured-limit convention
used by satisfiesCatIVP, for every real linear observation. -/
theorem frozenCell_probe_derivativeAt {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ)
    (z : State n) (d : ℝ) (ℓ : State n →L[ℝ] ℝ) :
    derivativeAt (fun t => ℓ (cellFlow (cellGenerator ω ε y k) t z))
      (ℓ (cellGenerator ω ε y k (cellFlow (cellGenerator ω ε y k) d z))) d := by
  have h := ℓ.hasFDerivAt.comp_hasDerivAt d (frozenCell_hasDerivAt ω ε y k z d)
  simpa [derivativeAt, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    h.tendsto_slope_zero

/-- Both position and momentum component equations for every site and direction. -/
theorem frozenCell_coordinate_ode {n : ℕ} (ω ε : ℝ) (y : Field n) (k : ℕ)
    (z : State n) (d : ℝ) (i : Site n) (j : Fin 2) :
    let g := cellGenerator ω ε y k
    let path := fun t => cellFlow g t z
    derivativeAt (fun t => (path t).1 i j) ((path d).2 i j) d ∧
      derivativeAt (fun t => (path t).2 i j) ((g (path d)).2 i j) d := by
  let coord : Field n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : Plane →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Field n →L[ℝ] Plane)
  exact ⟨frozenCell_probe_derivativeAt ω ε y k z d
      (coord.comp (ContinuousLinearMap.fst ℝ (Field n) (Field n))),
    frozenCell_probe_derivativeAt ω ε y k z d
      (coord.comp (ContinuousLinearMap.snd ℝ (Field n) (Field n)))⟩

end H2Path.Model
