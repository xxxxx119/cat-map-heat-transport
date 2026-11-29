import H2Analysis.Model
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Set

namespace H2Path.Model

/-- Dimensionless signal seen by one actual fast site. -/
def orbitSignal (y : Plane) (u : ℝ) : ℝ := observable (catMap^[⌊u⌋₊] y)

/-- Physical-time integral of the coefficient multiplying the quarter turn in cellGenerator. -/
def clockAngle (y : Plane) (ε σ s : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..s, orbitSignal y (σ + v / ε) / Real.sqrt ε

private theorem signal_integrable (y : Plane) (a b : ℝ) :
    IntervalIntegrable (orbitSignal y) volume a b := by
  have hm : Measurable (orbitSignal y) :=
    (measurable_of_countable (f := fun k : ℕ => observable (catMap^[k] y))).comp measurable_id.nat_floor
  apply IntegrableOn.intervalIntegrable
  apply Measure.integrableOn_of_bounded (M := 1) (isCompact_uIcc.measure_lt_top.ne) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun u => Real.abs_sin_le_one _)

theorem clockAngle_scaled (y : Plane) {ε : ℝ} (hε : 0 < ε) (σ s : ℝ) :
    clockAngle y ε σ s = Real.sqrt ε * ∫ u in σ..(σ+s/ε), orbitSignal y u := by
  unfold clockAngle
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div (fun t => orbitSignal y (σ+t)) hε.ne']
  rw [intervalIntegral.integral_comp_add_left]
  simp only [zero_div, add_zero, smul_eq_mul]
  field_simp [Real.sqrt_ne_zero'.mpr hε]
  rw [Real.sq_sqrt hε.le]
  ring

theorem clockAngle_shift_identity (y : Plane) {ε : ℝ} (hε : 0 < ε) (σ s : ℝ) :
    clockAngle y ε σ s - clockAngle y ε 0 s =
      Real.sqrt ε * ((∫ u in (s/ε)..(s/ε+σ), orbitSignal y u) -
        ∫ u in (0:ℝ)..σ, orbitSignal y u) := by
  rw [clockAngle_scaled y hε, clockAngle_scaled y hε, zero_add, add_comm σ (s/ε), ← mul_sub]
  congr 1
  have h := intervalIntegral.integral_add_adjacent_intervals
    (signal_integrable y 0 σ) (signal_integrable y σ (s/ε+σ))
  have k := intervalIntegral.integral_add_adjacent_intervals
    (signal_integrable y 0 (s/ε)) (signal_integrable y (s/ε) (s/ε+σ))
  linarith

/-- Uniform in the physical time, in the fast data and in the site. The original
clock can depend on every initial coordinate. -/
theorem clockAngle_shift_le (y : Plane) {ε σ : ℝ} (hε : 0 < ε) (hσ : σ ∈ unitInterval)
    (s : ℝ) : |clockAngle y ε σ s - clockAngle y ε 0 s| ≤ 2 * Real.sqrt ε := by
  rw [clockAngle_shift_identity y hε, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb (a b : ℝ) : |∫ u in a..b, orbitSignal y u| ≤ |b-a| := by
    simpa [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := (1:ℝ))
        (f := orbitSignal y) (fun u _ => Real.abs_sin_le_one _))
  have h1 := hb (s/ε) (s/ε+σ)
  have h2 := hb 0 σ
  simp only [add_sub_cancel_left, sub_zero, abs_of_nonneg hσ.1] at h1 h2
  have h3 := abs_sub (∫ u in (s/ε)..(s/ε+σ), orbitSignal y u) (∫ u in (0:ℝ)..σ, orbitSignal y u)
  have h4 : |(∫ u in (s/ε)..(s/ε+σ), orbitSignal y u) -
      ∫ u in (0:ℝ)..σ, orbitSignal y u| ≤ 2 := by linarith [hσ.2]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg ε)

end H2Path.Model

