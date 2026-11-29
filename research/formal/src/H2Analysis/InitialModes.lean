import H2Analysis.CatBridge
import H2Analysis.Cell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace H2Path.Model

private def modePhase (j : ℕ) : ℝ := if j % 2 = 0 then Real.pi / 2 else 0

private theorem trig_as_sin (j : ℕ) (x : ℝ) :
    trigTest j x = Real.sin (waveNumber j * x + modePhase j) := by
  by_cases h : j % 2 = 0 <;> simp [trigTest, modePhase, h, Real.sin_add_pi_div_two]

theorem trig_continuous (j : ℕ) : Continuous (trigTest j) := by
  simp_rw [funext (trig_as_sin j)]
  fun_prop

theorem trig_periodic (j : ℕ) : unitPeriodic (trigTest j) := by
  intro x
  simp_rw [trig_as_sin]
  have h : waveNumber j * (x+1) + modePhase j =
      (waveNumber j * x + modePhase j) + ((j/2 : ℕ) : ℝ) * (2*Real.pi) := by
    unfold waveNumber
    ring
  rw [h, Real.sin_add_nat_mul_two_pi]

theorem trig_le_one (j : ℕ) (x : ℝ) : |trigTest j x| ≤ 1 := by
  rw [trig_as_sin]
  exact Real.abs_sin_le_one _

/-- The initial concentration assumption applies to every Fourier test after a
fixed rescaling, independent of chain size. -/
theorem trig_in_scaled_smooth_ball (j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ smoothUnitBall m (fun x => trigTest j x / C) := by
  let v := waveNumber j
  let a := modePhase j
  let C := (1 + |v|)^m
  have hC : 0 < C := pow_pos (by positivity) _
  refine ⟨C, hC, ?_, ?_⟩
  · intro x
    exact congrArg (fun u : ℝ => u / C) (trig_periodic j x)
  · let jet : ℕ → ℝ → ℝ := fun k x =>
      (v^k / C) * Real.sin (v*x + a + k * (Real.pi/2))
    refine ⟨jet, ?_, ?_, ?_⟩
    · funext x
      simp [jet, v, a, trig_as_sin, div_eq_mul_inv, mul_comm]
    · intro k hk
      refine ⟨by dsimp [jet]; fun_prop, fun x => ?_⟩
      change |(v^k / C) * _| ≤ 1
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hC]
      have hk' : |v|^k ≤ C := (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |v| ≤ 1+|v|) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg v] : 1 ≤ 1 + |v|) hk)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        ((div_le_one hC).mpr hk')
    · intro k _ x
      have hd : HasDerivAt (fun y : ℝ => v*y+a+(k:ℝ)*(Real.pi/2)) v x := by
        simpa using ((((hasDerivAt_id x).const_mul v).add_const a).add_const ((k:ℝ)*(Real.pi/2)))
      have hs := hd.sin.const_mul (v^k / C)
      have hstep : HasDerivAt (jet k) (jet (k+1) x) x := by
        convert hs using 1
        dsimp [jet]
        push_cast
        rw [show v*x+a+((k:ℝ)+1)*(Real.pi/2) =
            (v*x+a+(k:ℝ)*(Real.pi/2))+Real.pi/2 by ring,
          Real.sin_add_pi_div_two, pow_succ]
        ring
      simpa [derivativeAt, smul_eq_mul, div_eq_mul_inv, mul_comm] using hstep.tendsto_slope_zero

private theorem observe_div {n : ℕ} (ω : ℝ) (z : State n) (φ : ℝ → ℝ) (C : ℝ) :
    observe ω z (fun x => φ x / C) = observe ω z φ / C := by
  simp only [observe, ← mul_div_assoc, ← Finset.sum_div]
  ring

private theorem initialVar_div {n : ℕ} (ω : ℝ) (μ : Measure (Sample n)) (φ : ℝ → ℝ) (C : ℝ) :
    initialVar ω μ (fun x => φ x / C) = initialVar ω μ φ / C^2 := by
  unfold initialVar initialMean
  simp only [observe_div, integral_div, ← sub_div, div_pow]

theorem initial_mode_variance_tendsto {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (j : ℕ) :
    Tendsto (fun n => initialVar ω (laws n : Measure (Sample n)) (trigTest j)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := hl.2.2.2.1
  obtain ⟨C,hC,hball⟩ := trig_in_scaled_smooth_ball j m
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := hm (δ/C^2) (by positivity)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := hk n hn _ hball
  rw [initialVar_div] at h
  have hnneg : 0 ≤ initialVar ω (laws n : Measure (Sample n)) (trigTest j) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnneg]
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hC)).mp h

private theorem observe_shell_bound {n : ℕ} (ω : ℝ) (z : State n)
    (hz : totalEnergy ω z = size n) (j : ℕ) : |observe ω z (trigTest j)| ≤ 1 := by
  have hs : 0 < size n := by dsimp [size]; positivity
  rw [observe, abs_div, abs_of_pos hs, div_le_one hs, ← hz]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have he : 0 ≤ energyAt ω z i := by unfold energyAt; positivity
  rw [abs_mul, abs_of_nonneg he]
  exact mul_le_of_le_one_right he (trig_le_one j _)

theorem initial_mode_probability {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (j : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (laws n : Measure (Sample n))
      {w | r < |observe ω w.1 (trigTest j) - heatMode ω ρ 0 j|}) atTop (𝓝 0) := by
  have hm := hl.2.2.1 _ (trig_continuous j) (trig_periodic j)
  change Tendsto _ atTop (𝓝 _) at hm
  have hbias : ∀ᶠ n in atTop, |initialMean ω (laws n : Measure (Sample n)) (trigTest j)
       - heatMode ω ρ 0 j| < r/2 := by
    simpa [Real.dist_eq, heatMode] using (Metric.tendsto_nhds.mp hm (r/2) (half_pos hr))
  have hv := initial_mode_variance_tendsto hl j
  have hlim : Tendsto (fun n => ENNReal.ofReal
      (initialVar ω (laws n : Measure (Sample n)) (trigTest j) / (r/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hv.div_const ((r/2)^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hbias] with n hn
  let μ := (laws n : Measure (Sample n))
  let X : Sample n → ℝ := fun w => observe ω w.1 (trigTest j)
  have hmeas : Measurable X := by
    dsimp [X, observe, energyAt]
    fun_prop
  have hLp : MemLp X 2 μ := MemLp.of_bound hmeas.aestronglyMeasurable 1 (by
    filter_upwards [(hl.2.1 n).1] with w hw
    exact observe_shell_bound ω w.1 hw.1 j)
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hLp (half_pos hr)).trans_eq ?_)
  · intro w hw
    change r < |X w - heatMode ω ρ 0 j| at hw
    change r/2 ≤ |X w - initialMean ω μ (trigTest j)|
    have ht := abs_sub_le (X w) (initialMean ω μ (trigTest j)) (heatMode ω ρ 0 j)
    change |initialMean ω μ (trigTest j) - heatMode ω ρ 0 j| < r/2 at hn
    linarith
  · rw [variance_eq_integral hmeas.aemeasurable]
    rfl

end H2Path.Model

