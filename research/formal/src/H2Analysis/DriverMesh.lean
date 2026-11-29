import H2Analysis.OrbitCovariance

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace H2Path.Model

/-- Unscaled orbit sum up to, but excluding, microcell k. -/
def orbitPartialSum (y : Plane) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range k, observable ((catMap^[a]) y)

/-- Exact affine interpolation of the unshifted physical driver, including endpoints. -/
theorem clockAngle_unshifted_interpolate (y : Plane) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    let u := s/ε
    let k := ⌊u⌋₊
    clockAngle y ε 0 s =
      Real.sqrt ε * (orbitPartialSum y k + (u - k)*observable ((catMap^[k]) y)) := by
  let u := s/ε
  let k := ⌊u⌋₊
  have hu : 0 ≤ u := div_nonneg hs hε.le
  have hk : (k:ℝ) ≤ u := Nat.floor_le hu
  have huk : u < (k:ℝ)+1 := Nat.lt_floor_add_one u
  have he : EqOn (orbitSignal y) (fun _ => observable ((catMap^[k]) y)) (uIoo (k:ℝ) u) := by
    rw [uIoo_of_le hk]
    intro v hv
    simp only [orbitSignal, Nat.floor_eq_on_Ico k v ⟨hv.1.le,hv.2.trans huk⟩]
  have htail : (∫ v in (k:ℝ)..u, orbitSignal y v) = (u-k)*observable ((catMap^[k]) y) := by
    rw [intervalIntegral.integral_congr_uIoo he]
    simp
  have hi : IntervalIntegrable (orbitSignal y) volume 0 (k:ℝ) := by
    have hm : Measurable (orbitSignal y) :=
      (measurable_of_countable (f := fun j : ℕ => observable (catMap^[j] y))).comp measurable_id.nat_floor
    apply IntegrableOn.intervalIntegrable
    apply Measure.integrableOn_of_bounded (M := 1) (isCompact_uIcc.measure_lt_top.ne) hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun v => Real.abs_sin_le_one _)
  have hm := clockAngle_unshifted_mesh y hε k
  rw [clockAngle_scaled y hε, zero_add, mul_div_cancel_left₀ _ hε.ne', ← Finset.mul_sum] at hm
  have hsum : (∫ v in (0:ℝ)..(k:ℝ), orbitSignal y v) = orbitPartialSum y k :=
    mul_left_cancel₀ (Real.sqrt_pos.mpr hε).ne' hm
  change clockAngle y ε 0 s = Real.sqrt ε * (orbitPartialSum y k + (u - k)*observable ((catMap^[k]) y))
  rw [clockAngle_scaled y hε, zero_add]
  change Real.sqrt ε * (∫ v in (0:ℝ)..u, orbitSignal y v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi ((intervalIntegrable_congr_uIoo he).mpr intervalIntegrable_const),
    htail, hsum]

/-- For any comparison path B in orbit-sum units, the physical error is bounded by
the integer-grid error, the reference oscillation inside its current cell, and
three bounded increments covering the common clock shift and the last partial cell. -/
theorem clockAngle_comparison_interpolate (y : Plane) (B : ℝ → ℝ) {ε σ s : ℝ}
    (hε : 0 < ε) (hσ : σ ∈ unitInterval) (hs : 0 ≤ s) :
    let u := s/ε
    let k := ⌊u⌋₊
    |clockAngle y ε σ s - Real.sqrt ε * B u| ≤
      Real.sqrt ε * (3 + |orbitPartialSum y k - B k| + |B u-B k|) := by
  let u := s/ε
  let k := ⌊u⌋₊
  let A := orbitPartialSum y k
  let tail := (u-(k:ℝ))*observable ((catMap^[k]) y)
  have hu : 0 ≤ u := div_nonneg hs hε.le
  have hfrac : |u - (k:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu))]
    linarith [Nat.lt_floor_add_one u]
  have htail : |tail| ≤ 1 := by
    dsimp [tail]
    rw [abs_mul]
    calc
      _ ≤ 1 * |observable ((catMap^[k]) y)| := mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
      _ = _ := one_mul _
      _ ≤ 1 := Real.abs_sin_le_one _
  have hinner : |A+tail-B u| ≤ 1 + |A-B k| + |B u-B k| := by
    calc
      _ = |(tail + (A-B k))+(B k-B u)| := by congr 1; ring
      _ ≤ |tail + (A-B k)|+|B k-B u| := abs_add_le _ _
      _ ≤ (|tail|+|A-B k|)+|B k-B u| := by gcongr; apply abs_add_le
      _ ≤ _ := by rw [abs_sub_comm (B k) (B u)]; linarith
  have h := abs_sub_le (clockAngle y ε σ s) (clockAngle y ε 0 s) (Real.sqrt ε * B u)
  have hzero : clockAngle y ε 0 s = Real.sqrt ε * (A+tail) := clockAngle_unshifted_interpolate y hε hs
  have he : |clockAngle y ε 0 s - Real.sqrt ε * B u| ≤
      Real.sqrt ε * (1 + |A-B k|+|B u-B k|) := by
    rw [hzero, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
  change |clockAngle y ε σ s - Real.sqrt ε * B u| ≤ Real.sqrt ε * (3 + |A-B k|+|B u-B k|)
  linarith [clockAngle_shift_le y hε hσ s]

/-- Brownian normalization for the actual orbit's one-step variance one half.
This inequality is deterministic and applies to every candidate Brownian path. -/
theorem clockAngle_standardBrownian_interpolate (y : Plane) (B : ℝ → ℝ) {ε σ s : ℝ}
    (hε : 0 < ε) (hσ : σ ∈ unitInterval) (hs : 0 ≤ s) :
    let u := s/ε
    let k := ⌊u⌋₊
    |clockAngle y ε σ s - Real.sqrt ε * B u / Real.sqrt 2| ≤
      Real.sqrt ε * (3 + |orbitPartialSum y k - B k/Real.sqrt 2| + |B u-B k|/Real.sqrt 2) := by
  simpa only [mul_div_assoc, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] using
    clockAngle_comparison_interpolate y (fun x => B x / Real.sqrt 2) hε hσ hs

/-- Finite grid and cell-oscillation estimates supply a bound simultaneously
at every physical time from zero through the specified final mesh endpoint. -/
theorem clockAngle_uniform_of_finite_grid (y : Plane) (B : ℝ → ℝ) {ε σ : ℝ}
    (hε : 0 < ε) (hσ : σ ∈ unitInterval) (K : ℕ) (D V : ℝ)
    (hgrid : ∀ j ≤ K, |orbitPartialSum y j-B j| ≤ D)
    (hcell : ∀ j : ℕ, j ≤ K → ∀ u ∈ Icc (j:ℝ) (j+1), |B u-B j| ≤ V) :
    ∀ s ∈ Icc 0 (ε*K), |clockAngle y ε σ s - Real.sqrt ε*B (s/ε)| ≤ Real.sqrt ε*(3+D+V) := by
  intro s hs
  let u := s/ε
  let k := ⌊u⌋₊
  have hu : 0 ≤ u := div_nonneg hs.1 hε.le
  have hK : u ≤ K := (div_le_iff₀ hε).mpr (by simpa [mul_comm] using hs.2)
  have hk : k ≤ K := Nat.floor_le_of_le hK
  have hv := hcell k hk u ⟨Nat.floor_le hu, (Nat.lt_floor_add_one u).le⟩
  calc
    _ ≤ Real.sqrt ε*(3+|orbitPartialSum y k-B k|+|B u-B k|) :=
      clockAngle_comparison_interpolate y B hε hσ hs.1
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hgrid k hk]) (Real.sqrt_nonneg ε)

end H2Path.Model
