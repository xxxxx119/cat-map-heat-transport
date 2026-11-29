import MeanVolterraFDR
import MeanVolterraStability
import OscEnergyBounds

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

open private observe_shell_bound from H2Analysis.InitialModes

private theorem meanOcc_split {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j : ℕ) :
    meanOcc ω ε z T hT t (meanModeU ω j) =
      meanOcc ω ε z T hT t (meanReplacementObservable ω j) +
      diffusion ω * meanOcc ω ε z T hT t (fun x => observe ω x (trigTest j)) := by
  have eq : meanModeU (n:=n) ω j = fun x =>
      meanReplacementObservable ω j x + diffusion ω*observe ω x (trigTest j) := by
    funext x
    rw [meanReplacementObservable_eq]
    ring
  rw [eq,meanOcc_add (g:=fun x => diffusion ω*observe ω x (trigTest j)) hω ε z hT ht (continuous_meanReplacementObservable ω j)
    (continuous_const.mul (continuous_mean_observe ω j)),meanOcc_smul]

/-- Uniform deterministic-shell budget for the signed mode Volterra residual. -/
theorem meanVolterra_residual {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε) (z : State n)
    (hz : totalEnergy ω z = size n) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j : ℕ) :
    |meanY ω ε z T hT j t - observe ω z (trigTest j) +
      2*diffusion ω*(waveNumber j)^2*(∫ r in Icc 0 t, meanY ω ε z T hT j r)| ≤
      24*|waveNumber j|/size n + 2*diffusion ω*((waveNumber j)^2-meanModeEigenvalue n j)*T +
        2*(waveNumber j)^2*|meanOcc ω ε z T hT t (meanReplacementObservable ω j)| := by
  let k := waveNumber j
  let μ := meanModeEigenvalue n j
  let D := diffusion ω
  let O := meanOcc ω ε z T hT t
  let G := quadraticGenerator ω (oscCorrector (oscModeWeight n j))
  let E := fun x : State n => observe ω x (trigTest j)
  let V := meanReplacementObservable ω j (n:=n)
  have hD : 0 ≤ D := by dsimp [D,diffusion]; positivity
  have hm : 0 ≤ μ := meanModeEigenvalue_nonneg n j
  have hmk : μ ≤ k^2 := meanModeEigenvalue_le n j
  have hK : 0 ≤ 2*D*(k^2-μ) := mul_nonneg (mul_nonneg (by norm_num) hD) (sub_nonneg.mpr hmk)
  have hG : |O G| ≤ 24*|k|/size n := by
    have h := meanOcc_dynkin_bound hω he z hT ht hz (oscCorrector (oscModeWeight n j))
      (oscCorrector_symmetric _) (fun x hx => (osc_corrector_bound ω j x).trans_eq (by rw [hx]))
    apply h.trans_eq
    have hn : size n ≠ 0 := by unfold size; positivity
    dsimp [k]
    field_simp
    <;> ring
  have hE : |O E| ≤ T := by
    simpa only [one_mul] using (meanOcc_bound (ε:=ε) hT ht hz zero_le_one
      (fun x hx => observe_shell_bound ω x hx j))
  change |meanY ω ε z T hT j t-E z+2*D*k^2*O E| ≤ _
  have H : meanY ω ε z T hT j t-E z = O G-2*μ*(O V+D*O E) := by
    exact (meanY_fdr hω ε z hT ht j).trans (by rw [meanOcc_split hω ε z hT ht j])
  rw [H, show O G-2*μ*(O V+D*O E)+2*D*k^2*O E = O G+2*D*(k^2-μ)*O E-2*μ*O V by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul (2*D*(k^2-μ)), abs_of_nonneg hK,abs_mul (2*μ),abs_of_nonneg (mul_nonneg (by norm_num) hm)]
  exact add_le_add (add_le_add hG (mul_le_mul_of_nonneg_left hE hK))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk (by norm_num)) (abs_nonneg _))

private theorem baseBudget_tendsto (ω T : ℝ) (j : ℕ) :
    Tendsto (fun n => 24*|waveNumber j|/size n +
      2*diffusion ω*((waveNumber j)^2-meanModeEigenvalue n j)*T) atTop (𝓝 0) := by
  have hs : Tendsto size atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => 24*|waveNumber j|/size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h2 := (((tendsto_const_nhds (x:=2*diffusion ω)).mul
    ((tendsto_const_nhds (x:=(waveNumber j)^2)).sub (meanModeEigenvalue_tendsto j))).mul_const T)
  simpa only [sub_self,mul_zero,zero_mul,add_zero] using h1.add h2

/-- Uniformity includes all deterministic initial states on the physical energy shell
and all observation times in the fixed macroscopic horizon. -/
theorem meanResponse_uniform_of_integrated_replacement {ω : ℝ} (hω : 0 < ω) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (repl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      ∀ t ∈ Icc 0 T, |meanOcc ω (ε n) z T hT t (meanReplacementObservable ω j)| ≤ δ)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      ∀ t ∈ Icc 0 T, |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
      heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ := by
  let K := 2*(waveNumber j)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let η := (δ/4)/(K+1)
  have hη : 0 < η := div_pos (by positivity) (by linarith)
  have hsmall : K*η ≤ δ/4 := by
    calc K*η ≤ (K+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
         _ = δ/4 := by dsimp [η]; field_simp [show K+1 ≠ 0 by linarith]
  have hb := (baseBudget_tendsto ω T j).eventually_lt_const (show 0 < δ/4 by positivity)
  filter_upwards [hb,repl η hη] with n hn hr
  intro z hz t ht
  have hD : 0 ≤ diffusion ω := by unfold diffusion; positivity
  have hL : 0 ≤ 2*diffusion ω*(waveNumber j)^2 := by positivity
  have hh := meanVolterra_stability hT hL (show 0 ≤ δ/2 by positivity)
    (continuousOn_meanY hω (ε n) z hT j) (fun r hvr =>
      (meanVolterra_residual hω (he n) z hz hT hvr j).trans (show _ ≤ δ/2 by
        have hp := mul_le_mul_of_nonneg_left (hr z hz r hvr) hK
        change _ + K*|_| ≤ δ/2
        linarith [hp.trans hsmall])) ht
  rw [show 2*(δ/2) = δ by ring] at hh
  simpa only [meanY_original,heatMultiplier,neg_mul] using hh

/-- The pointwise conclusion has exactly the quantifiers and response of ReferenceHydroInputs.meanResponse. -/
theorem meanResponse_of_integrated_replacement {ω : ℝ} (hω : 0 < ω) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (repl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      ∀ t ∈ Icc 0 T, |meanOcc ω (ε n) z T hT t (meanReplacementObservable ω j)| ≤ δ)
    (t : ℝ) (ht : t ∈ Ioc 0 T) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z : State n, totalEnergy ω z = size n →
      |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
      heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ := by
  filter_upwards [meanResponse_uniform_of_integrated_replacement hω ε he hT j repl δ hδ] with n hn
  exact fun z hz => hn z hz t ⟨ht.1.le,ht.2⟩

end H2Path.Model.ResearchQuestion
