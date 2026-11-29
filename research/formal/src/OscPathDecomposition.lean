import OscCurrentPath
import OscEnergyBounds
import OscForward

noncomputable section
open Set MeasureTheory H2Path
namespace H2Path.Model.ResearchQuestion

/-- The current decomposition on the original observation path, for either ordering
of the two macroscopic times. The integral is oriented from s to t. -/
theorem osc_path_increment_identity {n} (ω ε : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : ℕ) (p : State n × WienerField n) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    let Z := fun r => drivenPath ω ε p.1 ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT)
      ((size n)^2*r) p.2
    let B := oscCorrector (oscModeWeight n j)
    observe ω (Z t) (trigTest j) - observe ω (Z s) (trigTest j) =
      -2*(∫ r in s..t, oscWeightedU ω (oscModeWeight n j) (Z r)) +
      (quadraticValue B (Z t)-quadraticValue B (Z s))/(size n)^2 -
      (oscForward ω ε B T hT t p - oscForward ω ε B T hT s p) := by
  let c := (size n)^2
  have hc : 0 < c := by dsimp [c,size]; positivity
  have hcT := mul_nonneg hc.le hT
  let X := fun v => drivenPath ω ε p.1 (c*T) hcT v p.2
  let B := oscCorrector (oscModeWeight n j)
  let U := fun v => oscWeightedU ω (oscModeWeight n j) (X v)
  have hm {r : ℝ} (hr : r ∈ Icc 0 T) : c*r ∈ Icc 0 (c*T) :=
    ⟨mul_nonneg hc.le hr.1,mul_le_mul_of_nonneg_left hr.2 hc.le⟩
  have anchor (r : ℝ) (hr : r ∈ Icc 0 T) :
      observe ω (X (c*r)) (trigTest j)-observe ω (X 0) (trigTest j) =
        -2*(∫ u in 0..r, U (c*u)) +
        (quadraticValue B (X (c*r))-quadraticValue B (X 0))/c -
        oscForward ω ε B T hT r p := by
    have h := oscCurrent_decomposition ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2)
      p.1 hcT (hm hr) j
    change observe ω (X (c*r)) (trigTest j)-observe ω (X 0) (trigTest j) =
      ((∫ v in Icc 0 (c*r), quadraticGenerator ω B (X v)) -
      2*(∫ v in Icc 0 (c*r), U v))/c at h
    have hclock := intervalIntegral.integral_comp_mul_left (a := 0) (b := r) U hc.ne'
    rw [mul_zero,intervalIntegral.integral_of_le (hm hr).1,← integral_Icc_eq_integral_Ioc,
      smul_eq_mul] at hclock
    rw [h,hclock]
    change _ = -2*(c⁻¹*_) + (_-_)/c -
      (quadraticValue B (X (c*r))-quadraticValue B (X 0)-
        (∫ v in Icc 0 (c*r), quadraticGenerator ω B (X v)))/c
    ring
  have hx : ContinuousOn X (Icc 0 (c*T)) :=
    continuousOn_referenceState ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2) p.1 (c*T) hcT
  have hu : ContinuousOn (fun r => U (c*r)) (Icc 0 T) :=
    ((continuous_oscWeightedU _ _).comp_continuousOn hx).comp
      (continuous_const.mul continuous_id).continuousOn (fun _ hr => hm hr)
  have ii {r : ℝ} (hr : r ∈ Icc 0 T) : IntervalIntegrable (fun u => U (c*u)) volume 0 r :=
    (hu.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have hd := intervalIntegral.integral_interval_sub_left (ii ht) (ii hs)
  change observe ω (X (c*t)) (trigTest j) - observe ω (X (c*s)) (trigTest j) =
    -2*(∫ r in s..t, U (c*r)) + (_-_)/c -
    (oscForward ω ε B T hT t p - oscForward ω ε B T hT s p)
  rw [← hd]
  linear_combination anchor t ht - anchor s hs

/-- Uniform deterministic estimates for the drift and endpoint corrector on the
original shell. The stochastic term retains both forward-martingale endpoints. -/
theorem osc_path_increment {n} (ω ε : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : ℕ) (p : State n × WienerField n) (hp : totalEnergy ω p.1 = size n)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    let Z := fun r => drivenPath ω ε p.1 ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT)
      ((size n)^2*r) p.2
    let B := oscCorrector (oscModeWeight n j)
    |observe ω (Z s) (trigTest j)-observe ω (Z t) (trigTest j)| ≤
      (24*(waveNumber j)^2)*dist s t + 24*|waveNumber j|/size n +
      |oscForward ω ε B T hT s p| + |oscForward ω ε B T hT t p| := by
  let N := size n
  have hN : 0 < N := by dsimp [N,size]; positivity
  have hS := mul_nonneg (sq_nonneg N) hT
  let Z := fun r => drivenPath ω ε p.1 (N^2*T) hS (N^2*r) p.2
  let B := oscCorrector (oscModeWeight n j)
  let g := fun r => oscWeightedU ω (oscModeWeight n j) (Z r)
  have shell {r : ℝ} (hr : r ∈ Icc 0 T) : totalEnergy ω (Z r) = N :=
    (referenceState_totalEnergy ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2)
      p.1 (N^2*T) hS ⟨mul_nonneg (sq_nonneg _) hr.1,mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩).trans hp
  have hb {r : ℝ} (hr : r ∈ Icc 0 T) : |quadraticValue B (Z r)| ≤ 12*|waveNumber j| * N :=
    (osc_corrector_bound ω j (Z r)).trans_eq (by rw [shell hr])
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := s) (b := t)
    (C := 12*(waveNumber j)^2) (by
      intro r hr
      rw [Real.norm_eq_abs]
      have E := shell (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))
      exact (osc_u_bound ω j (Z r)).trans_eq (by rw [E]; change 12*(_/N)*N = _; field_simp))
  rw [Real.norm_eq_abs,abs_sub_comm t s,← Real.dist_eq] at hh
  have Hc : |(quadraticValue B (Z t)-quadraticValue B (Z s))/N^2| ≤ 24*|waveNumber j|/N := by
    rw [abs_div,abs_of_nonneg (sq_nonneg N)]
    apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb ht) (hb hs))) (sq_nonneg N)).trans_eq
    field_simp
    ring
  have H := osc_path_increment_identity ω ε hT j p hs ht
  change _ = -2*(∫ r in s..t, g r) + (quadraticValue B (Z t)-quadraticValue B (Z s))/N^2 -
    (oscForward ω ε B T hT t p - oscForward ω ε B T hT s p) at H
  change |observe ω (Z s) (trigTest j) - observe ω (Z t) (trigTest j)| ≤ _
  rw [abs_sub_comm,H]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_sub _ _)).trans ?_)
  rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0)]
  linarith

end H2Path.Model.ResearchQuestion
