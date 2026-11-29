import H2Analysis.ReferenceStability
import H2Analysis.ObservationStability
import H2Analysis.CatReferenceIdentity

noncomputable section
open Set
namespace H2Path.Model

theorem observe_rotateState {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (z : State n) (φ : ℝ → ℝ) :
    observe ω (rotateState θ z) φ = observe ω z φ := by
  have he (i : Site n) : energyAt ω (rotateState θ z) i = energyAt ω z i := by
    simp [energyAt, rotateState, undoClockRotation, Fin.sum_univ_two]
    linear_combination (norm := ring) ((z.2 i 0)^2+(z.2 i 1)^2) * Real.sin_sq_add_cos_sq (θ i)
  simp only [observe,he]

/-- Deterministic response for every bounded test on the original energy shell.
Common initial angles give the same incoming gauge coordinates. -/
theorem reference_observe_angle_stability {n : ℕ} (ω : ℝ) (θ η : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (hη : ∀ i, Continuous (fun t => η t i))
    (z : State n) (hz : totalEnergy ω z = size n) (h0 : θ 0 = η 0)
    (T : ℝ) (hT : 0 ≤ T) {δ : ℝ} (hd : ∀ t ∈ Icc 0 T, ∀ i, |θ t i-η t i| ≤ δ)
    (φ : ℝ → ℝ) (hφ : ∀ x, |φ x| ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (observe ω (referenceState ω θ hθ z T hT s) φ -
      observe ω (referenceState ω η hη z T hT s) φ)^2 ≤ 64*(10+4*ω^2)*s^2*δ^2 := by
  simp only [referenceState,observe_rotateState,h0]
  let u := rotateState (η 0) z
  have hu : totalEnergy ω u = size n := (totalEnergy_rotateState ω _ _).trans hz
  have h := referenceCurve_angle_stability ω θ η hθ hη u T hT hd hs
  have ho := observe_shell_squared_stability ω _ _ φ hφ
    ((referenceCurve_totalEnergy ω θ hθ u T hT hs).trans hu)
    ((referenceCurve_totalEnergy ω η hη u T hT hs).trans hu)
  rw [hu] at h
  have hn : 0 < size n := by dsimp [size]; positivity
  apply ho.trans
  apply (div_le_iff₀ hn).mpr
  linarith only [h]

/-- Removing the possibly dependent original common clock costs O(s² ε) in
squared empirical observations, uniformly over all legal initial configurations. -/
theorem cat_clock_shift_observe_squared {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) (hz : totalEnergy ω w.1 = size n)
    (φ : ℝ → ℝ) (hφ : ∀ x, |φ x| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (observe ω (catState ω ε w s) φ -
      observe ω (catState ω ε (w.1,(w.2.1,0)) s) φ)^2 ≤ 256*(10+4*ω^2)*s^2*ε := by
  let w₀ : Sample n := (w.1,(w.2.1,0))
  have hσ₀ : w₀.2.2 ∈ unitInterval := ⟨le_rfl, zero_lt_one⟩
  have ht : s ∈ Icc 0 s := ⟨hs,le_rfl⟩
  let θ := fun t (i : Site n) => clockAngle (w.2.1 i) ε w.2.2 t
  let η := fun t (i : Site n) => clockAngle (w.2.1 i) ε 0 t
  have h0 : θ 0 = η 0 := by funext i; simp [θ,η,clockAngle]
  have hd (t : ℝ) (_ : t ∈ Icc 0 s) (i : Site n) : |θ t i-η t i| ≤ 2*Real.sqrt ε :=
    clockAngle_shift_le _ hε hσ _
  have hb := reference_observe_angle_stability ω θ η (fun _ => continuous_clockAngle _ _ _)
    (fun _ => continuous_clockAngle _ _ _) w.1 hz h0 s hs hd φ hφ ht
  have h1 := referenceState_clockAngle_eq_catState ω hε w hσ s hs ht
  have h2 := referenceState_clockAngle_eq_catState ω hε w₀ hσ₀ s hs ht
  change (observe ω (catState ω ε w s) φ - observe ω (catState ω ε w₀ s) φ)^2 ≤ _
  rw [←h1,←h2]
  apply hb.trans
  rw [mul_pow,Real.sq_sqrt hε.le]
  ring_nf
  exact le_rfl

end H2Path.Model

