import H2Analysis.ClockAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace H2Path.Model

/-- In a microcell interior, the derivative of the actual integrated clock angle
is exactly the scalar coefficient used in the ODE at that site. -/
theorem clockAngle_hasDerivAt (y : Plane) {ε σ s : ℝ} (hε : 0 < ε)
    (hσ : σ ∈ unitInterval) (hs : 0 < s) (hsw : ∀ j : ℕ, σ+s/ε ≠ (j:ℝ)) :
    HasDerivAt (clockAngle y ε σ)
      (observable (catMap^[⌊σ+s/ε⌋₊] y) / Real.sqrt ε) s := by
  let f := fun v : ℝ => orbitSignal y (σ+v/ε) / Real.sqrt ε
  have hc : Continuous (fun v : ℝ => σ+v/ε) := continuous_const.add (continuous_id.div_const ε)
  have hm : Measurable f :=
    ((measurable_of_countable (f := fun k : ℕ => observable (catMap^[k] y))).comp
      hc.measurable.nat_floor).div_const _
  have hi : IntervalIntegrable f volume 0 s := by
    apply IntegrableOn.intervalIntegrable
    apply Measure.integrableOn_of_bounded (M := 1 / Real.sqrt ε)
      (isCompact_uIcc.measure_lt_top.ne) hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro v
    change |orbitSignal y (σ+v/ε) / Real.sqrt ε| ≤ _
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
  let k := ⌊σ+s/ε⌋₊
  have hnon := add_nonneg hσ.1 (div_nonneg hs.le hε.le)
  have hl : (k:ℝ) < σ+s/ε := lt_of_le_of_ne (Nat.floor_le hnon) (Ne.symm (hsw k))
  have hu : σ+s/ε < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hloc : f =ᶠ[𝓝 s] fun _ => f s := by
    filter_upwards [hc.continuousAt.eventually_const_lt hl, hc.continuousAt.eventually_lt_const hu]
      with v h₁ h₂
    have hk : ⌊σ+v/ε⌋₊ = k :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h₁.le)).mpr ⟨h₁.le, h₂⟩
    simp only [f, orbitSignal, hk, k]
  exact intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.congr_of_eventuallyEq hloc)

/-- Momentum coordinates of the frozen operator written using the derivative
of the very same common-clock primitive. -/
theorem cellGenerator_momentum_from_clockAngle {n : ℕ} (ω : ℝ) {ε σ s : ℝ}
    (hε : 0 < ε) (hσ : σ ∈ unitInterval) (hs : 0 < s) (hsw : ∀ j : ℕ, σ+s/ε ≠ (j:ℝ))
    (y : Field n) (z : State n) (i : Site n) (d : Fin 2) :
    (cellGenerator ω ε y ⌊σ+s/ε⌋₊ z).2 i d =
      z.1 (next i) d + z.1 (prev i) d - (2+ω^2)*z.1 i d +
      deriv (clockAngle (y i) ε σ) s * quarterTurn (z.2 i) d := by
  rw [(clockAngle_hasDerivAt (y i) hε hσ hs hsw).deriv]
  rfl

end H2Path.Model
