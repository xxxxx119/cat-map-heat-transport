import H2Analysis.Glued
import H2Analysis.Unique
import H2Analysis.CatBridge

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace H2Path.Model

/-- Conservation on every legal physical trajectory after any number of clock switches. -/
theorem catState_totalEnergy {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    totalEnergy ω (catState ω ε w s) = totalEnergy ω w.1 :=
  (catState_satisfiesCatIVP ω hε w hσ).totalEnergy_eq hσ hε hs

/-- Both slots encoding frequency zero agree with the deterministic heat evolution. -/
theorem cat_zero_frequency_exact {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ρ : ProbabilityMeasure ℝ) (w : Sample n) (hσ : w.2.2 ∈ unitInterval)
    (hshell : totalEnergy ω w.1 = size n) {t : ℝ} (ht : 0 ≤ t) :
    catMode ω ε w t 0 = heatMode ω ρ t 0 ∧
      catMode ω ε w t 1 = heatMode ω ρ t 1 := by
  have hE := catState_totalEnergy ω hε w hσ (mul_nonneg (sq_nonneg (size n)) ht)
  have hsize : size n ≠ 0 := by dsimp [size]; positivity
  have hcos : trigTest 0 = fun _ => (1:ℝ) := by funext; simp [trigTest,waveNumber]
  have hsin : trigTest 1 = fun _ => (0:ℝ) := by funext; simp [trigTest,waveNumber]
  have hzp : heatMode ω ρ t 0 = 1 := by simp [heatMode,hcos,waveNumber]
  have hzs : heatMode ω ρ t 1 = 0 := by simp [heatMode,hsin,waveNumber]
  constructor
  · rw [hzp,catMode,hcos]
    simp only [observe, mul_one]
    change totalEnergy ω (catState ω ε w ((size n)^2*t)) / size n = 1
    rw [hE, hshell, div_self hsize]
  · simp [catMode,hsin,observe,hzs]

/-- The original law gives *exactly zero* mass to zero-frequency deviations at any
time in the whole macroscopic observation interval. No coupling is used here. -/
theorem cat_zero_frequency_bad_mass {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hlegal : legalInitial ω laws ρ) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (T : ℝ) {r : ℝ} (hr : 0 ≤ r) {j : ℕ} (hj : j = 0 ∨ j = 1) :
    (laws n : Measure (Sample n))
      (modeErrorEvent T r (fun w t => catMode ω ε w t j - heatMode ω ρ t j)) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(hlegal.2.1 n).1] with w hw
  rintro ⟨t,ht,he⟩
  dsimp only at he
  have hz := cat_zero_frequency_exact ω hε ρ w hw.2 hw.1 ht.1
  rcases hj with rfl | rfl
  · rw [hz.1, sub_self, abs_zero] at he
    exact hr.not_gt he
  · rw [hz.2, sub_self, abs_zero] at he
    exact hr.not_gt he

end H2Path.Model

