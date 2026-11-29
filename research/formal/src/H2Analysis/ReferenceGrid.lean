import H2Analysis.CatBridge
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace H2Path.Model

/-- Oscillation on the macroscopic interval, with a strict mesh size. -/
def modeModulusEvent {Ω : Type*} (T h r : ℝ) (X : Ω → ℝ → ℝ) : Set Ω :=
  {w | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, dist s t < h ∧ r < |X w s - X w t|}

/-- A uniformly Lipschitz drift plus a remainder small in pathwise probability
gives the required short-time modulus. The remainder can contain a corrector and
a martingale once their maximal estimates have been established. -/
theorem mode_modulus_of_decomposition {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (X drift rem : (n : ℕ) → Ω n → ℝ → ℝ)
    {T K : ℝ} (hK : 0 ≤ K)
    (hsplit : ∀ n w t, t ∈ Icc 0 T → X n w t = drift n w t + rem n w t)
    (hdrift : ∀ n w s, s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
      |drift n w s - drift n w t| ≤ K * dist s t)
    (hrem : ∀ a : ℝ, 0 < a → Tendsto (fun n => μ n (modeErrorEvent T a (rem n))) atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, μ n (modeModulusEvent T h r (X n)) ≤ η := by
  intro r hr η hη
  have ha : 0 < r/4 := by linarith
  have hk : 0 < K+1 := by linarith
  refine ⟨(r/4)/(K+1), div_pos ha hk, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hrem (r/4) ha) η hη] with n hn
  apply le_trans (measure_mono (t := modeErrorEvent T (r/4) (rem n)) ?_) hn
  rintro w ⟨s,hs,t,ht,hd,hbig⟩
  by_contra hb
  have hbad (u : ℝ) (hu : u ∈ Icc 0 T) : |rem n w u| ≤ r/4 :=
    le_of_not_gt (fun hu' => hb ⟨u,hu,hu'⟩)
  have hmesh := (lt_div_iff₀ hk).mp hd
  have hd' := hdrift n w s hs t ht
  rw [hsplit n w s hs, hsplit n w t ht] at hbig
  have hu := abs_sub_le (rem n w s) 0 (rem n w t)
  simp only [sub_zero, zero_sub, abs_neg] at hu
  have hv := abs_add_le (drift n w s-drift n w t) (rem n w s-rem n w t)
  have heq : drift n w s + rem n w s - (drift n w t + rem n w t) =
      (drift n w s - drift n w t) + (rem n w s - rem n w t) := by ring
  rw [heq] at hbig
  nlinarith [dist_nonneg (x := s) (y := t), hbad s hs, hbad t ht]

/-- Compact-grid transfer. Finite-dimensional estimates are only required at each fixed
time. The modulus hypothesis permits any prescribed eventual probability tolerance. -/
theorem mode_path_limit_of_grid {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ → ℝ)
    (T : ℝ) (H : ℝ → ℝ) (hH : ContinuousOn H (Icc 0 T))
    (hfixed : ∀ t ∈ Icc 0 T, ∀ r : ℝ, 0 < r →
      Tendsto (fun n => μ n {w | r < |X n w t - H t|}) atTop (𝓝 0))
    (hmod : ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, μ n (modeModulusEvent T h r (X n)) ≤ η) :
    ∀ r : ℝ, 0 < r → Tendsto (fun n =>
      μ n (modeErrorEvent T r (fun w t => X n w t - H t))) atTop (𝓝 0) := by
  classical
  intro r hr
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  let a := r / 3
  have ha : 0 < a := by dsimp [a]; linarith
  have hhalf : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨h, hh, hm⟩ := hmod a ha (η/2) hhalf
  obtain ⟨u, hu, hheat⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hH)) a ha
  obtain ⟨grid, hgrid, hf, hnet⟩ :=
    finite_cover_balls_of_compact (s := Icc 0 T) isCompact_Icc (lt_min hh hu)
  let g := hf.toFinset
  let E (n : ℕ) (s : ℝ) := {w : Ω n | a < |X n w s-H s|}
  have hg (s : ℝ) (hs : s ∈ g) : s ∈ grid := hf.mem_toFinset.mp hs
  have hs : Tendsto (fun n => ∑ s ∈ g, μ n (E n s)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum g (fun s hs => hfixed s (hgrid (hg s hs)) a ha)
  filter_upwards [hm, ENNReal.tendsto_nhds_zero.mp hs (η/2) hhalf] with n hn hn'
  have hsub : modeErrorEvent T r (fun w t => X n w t-H t) ⊆
      modeModulusEvent T h a (X n) ∪ ⋃ s ∈ g, E n s := by
    rintro w ⟨t,ht,hbig⟩
    obtain ⟨s,hg'⟩ := Set.mem_iUnion.mp (hnet ht)
    obtain ⟨hs,hd⟩ := Set.mem_iUnion.mp hg'
    change dist t s < min h u at hd
    by_cases hosc : a < |X n w t-X n w s|
    · exact Or.inl ⟨t,ht,s,hgrid hs,hd.trans_le (min_le_left _ _),hosc⟩
    · apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨s,Set.mem_iUnion.mpr ⟨hf.mem_toFinset.mpr hs, ?_⟩⟩
      change a < |X n w s - H s|
      have hh' := hheat s (hgrid hs) t ht
        (by simpa [dist_comm] using hd.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at hh'
      have h1 := abs_sub_le (X n w t) (X n w s) (H t)
      have h2 := abs_sub_le (X n w s) (H s) (H t)
      change r < |X n w t-H t| at hbig
      dsimp [a] at *
      linarith
  calc
    _ ≤ μ n (modeModulusEvent T h a (X n) ∪ ⋃ s ∈ g, E n s) := measure_mono hsub
    _ ≤ μ n (modeModulusEvent T h a (X n)) + μ n (⋃ s ∈ g, E n s) := measure_union_le _ _
    _ ≤ η/2 + η/2 := add_le_add hn ((measure_biUnion_finset_le _ _).trans hn')
    _ = η := ENNReal.add_halves _

/-- Instantiate the finite-grid argument with the actual state observation and the
explicit Fourier multiplier of the target heat flow. This produces the exact
reference-limit field needed by ModeCoupling from fixed-time and modulus estimates. -/
theorem reference_modes_from_grid {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (R : (n : ℕ) → Ω n → ℝ → State n)
    (ω T : ℝ) (ρ : ProbabilityMeasure ℝ)
    (hfixed : ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 T → ∀ r : ℝ, 0 < r →
      Tendsto (fun n => μ n {w | r < |observe ω (R n w t) (trigTest j) - heatMode ω ρ t j|})
        atTop (𝓝 0))
    (hmod : ∀ (j : ℕ) (r : ℝ), 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, μ n (modeModulusEvent T h r
        (fun w t => observe ω (R n w t) (trigTest j))) ≤ η) :
    ∀ (j : ℕ) (r : ℝ), 0 < r → Tendsto (fun n =>
      μ n (modeErrorEvent T r (fun w t =>
        observe ω (R n w t) (trigTest j) - heatMode ω ρ t j))) atTop (𝓝 0) := by
  intro j
  apply mode_path_limit_of_grid μ _ T (fun t => heatMode ω ρ t j) _ (hfixed j) (hmod j)
  exact (show Continuous (fun t => heatMode ω ρ t j) by unfold heatMode; fun_prop).continuousOn

end H2Path.Model

