import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace H2Path
open Real

/-- Scalar assembly in PC §7. A single integer memory above any prescribed
threshold controls all three costs, uniformly in the horizon. -/
theorem finite_memory_log_assembly (c : ℝ) (hc : 0 < c) (m₀ : ℕ)
    (L : ℝ) (hL : 1 ≤ L) :
    ∃ m : ℕ, m₀ ≤ m ∧
      L * exp (-(c * (m : ℝ) / 2)) + (m : ℝ) * log (2 + L) +
          sqrt L * (m : ℝ) * exp (-(c * (m : ℝ))) ≤
        ((m₀ : ℝ) + 2 + 2 / c) * (1 + log (2 + L)) ^ 2 := by
  let x : ℝ := 2 + L
  let v : ℝ := 1 + log x
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith
  have hx : 0 < x := by linarith
  have hv : 1 ≤ v := by dsimp [v]; linarith [log_nonneg hx₁]
  have hc' : 0 ≤ 2 / c := by positivity
  let m : ℕ := m₀ + ⌈(2 / c) * v⌉₊
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  have hmcast : (m : ℝ) = (m₀ : ℝ) + (⌈(2 / c) * v⌉₊ : ℝ) := by
    simp [m]
  have hmlo : (2 / c) * v ≤ (m : ℝ) := by
    rw [hmcast]
    linarith [Nat.le_ceil ((2 / c) * v), Nat.cast_nonneg (α := ℝ) m₀]
  have hmhi : (m : ℝ) ≤ (m₀ : ℝ) + (2 / c) * v + 1 := by
    rw [hmcast]
    linarith [Nat.ceil_lt_add_one (mul_nonneg hc' (by linarith : 0 ≤ v))]
  have hvbound : v ≤ c * (m : ℝ) / 2 := by
    calc
      v = c * ((2 / c) * v) / 2 := by field_simp
      _ ≤ c * (m : ℝ) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmlo hc.le) (by norm_num)
  have hlog : log x ≤ c * (m : ℝ) / 2 := by dsimp [v] at hvbound; linarith
  have reciprocal (z : ℝ) (hz : log x ≤ z) : exp (-z) ≤ x⁻¹ := by
    calc
      exp (-z) ≤ exp (-log x) := exp_le_exp.mpr (neg_le_neg hz)
      _ = x⁻¹ := by rw [exp_neg, exp_log hx]
  have hLx : L * x⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hx).mpr (by dsimp [x]; linarith)
  have t₁ : L * exp (-(c * (m : ℝ) / 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (reciprocal _ hlog) (by linarith)).trans hLx
  have hcm : 0 ≤ c * (m : ℝ) := by positivity
  have hsqrt : sqrt L ≤ L := sqrt_le_self_iff.mpr (Or.inr hL)
  have t₃ : sqrt L * exp (-(c * (m : ℝ))) ≤ 1 :=
    (mul_le_mul hsqrt (reciprocal _ (by linarith : log x ≤ c * (m : ℝ)))
      (exp_pos _).le (by linarith)).trans hLx
  have hcost : L * exp (-(c * (m : ℝ) / 2)) + (m : ℝ) * log x +
      sqrt L * (m : ℝ) * exp (-(c * (m : ℝ))) ≤ 1 + (m : ℝ) * v := by
    calc
      _ = L * exp (-(c * (m : ℝ) / 2)) + (m : ℝ) * log x +
          (sqrt L * exp (-(c * (m : ℝ)))) * (m : ℝ) := by ring
      _ ≤ 1 + (m : ℝ) * log x + 1 * (m : ℝ) :=
        add_le_add (add_le_add t₁ (le_refl _))
          (mul_le_mul_of_nonneg_right t₃ (by positivity))
      _ = 1 + (m : ℝ) * v := by dsimp [v]; ring
  change _ ≤ ((m₀ : ℝ) + 2 + 2 / c) * v^2
  apply hcost.trans
  have hvpos : 0 ≤ v := by linarith
  have hs : v ≤ v^2 := by nlinarith [mul_nonneg hvpos (sub_nonneg.mpr hv)]
  have hms := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m₀)
  have hup := mul_le_mul_of_nonneg_right hmhi hvpos
  nlinarith only [hv, hs, hms, hup]

end H2Path
