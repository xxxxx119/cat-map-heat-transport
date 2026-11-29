import MeanVolterraFourier
import MeanOccupation
import ProductConditionalWindow

noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace H2Path.Model.ResearchQuestion

open private observe_shell_bound from H2Analysis.InitialModes

def meanMacroPath {n} (ω ε : ℝ) (z : State n) (T : ℝ) (hT : 0 ≤ T) (t : ℝ) (b : WienerField n) :=
  drivenPath ω ε z ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT) ((size n)^2*t) b

def meanY {n} (ω ε : ℝ) (z : State n) (T : ℝ) (hT : 0 ≤ T) (j : ℕ) (t : ℝ) :=
  ∫ b, observe ω (meanMacroPath ω ε z T hT t b) (trigTest j) ∂siteWienerLaw n

theorem meanY_original {n} (ω : ℝ) (ε : ℕ → ℝ) (z : State n) (T : ℝ) (hT : 0 ≤ T) (j : ℕ) (t : ℝ) :
    conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z = meanY ω (ε n) z T hT j t := rfl

theorem continuous_mean_observe {n : ℕ} (ω : ℝ) (j : ℕ) :
    Continuous (fun x : State n => observe ω x (trigTest j)) := by unfold observe energyAt; fun_prop

private theorem validMicro {n : ℕ} {T t : ℝ} (ht : t ∈ Icc 0 T) : (size n)^2*t ∈ Icc 0 ((size n)^2*T) :=
  ⟨mul_nonneg (sq_nonneg _) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩

theorem continuousOn_meanY {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) {T : ℝ}
    (hT : 0 ≤ T) (j : ℕ) : ContinuousOn (meanY ω ε z T hT j) (Icc 0 T) :=
  ((reference_observable_integral hω ε z (mul_nonneg (sq_nonneg _) hT) (continuous_mean_observe ω j)).2).comp
    (continuous_const.mul continuous_id).continuousOn (fun _ hr => validMicro hr)

theorem meanOcc_micro_scale {n} (ω ε : ℝ) (z : State n) {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : State n → ℝ) : meanOcc ω ε z T hT t f =
      (∫ s in Icc 0 ((size n)^2*t), ∫ b, f (drivenPath ω ε z ((size n)^2*T)
        (mul_nonneg (sq_nonneg _) hT) s b) ∂siteWienerLaw n)/(size n)^2 := by
  let N := size n
  let g := fun s => ∫ b, f (drivenPath ω ε z (N^2*T) (mul_nonneg (sq_nonneg _) hT) s b) ∂siteWienerLaw n
  have hp : 0 < N := by dsimp [N,size]; positivity
  change (∫ r in Icc 0 t, g (N^2*r)) = (∫ s in Icc 0 (N^2*t), g s)/N^2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_mul_left g (pow_ne_zero 2 hp.ne'),mul_zero,
    intervalIntegral.integral_of_le (mul_nonneg (sq_nonneg N) ht),← integral_Icc_eq_integral_Ioc]
  simp [div_eq_mul_inv,smul_eq_mul,mul_comm]

/-- The same physical, fixed-horizon forward quadratic martingale is centered
also under a deterministic initial state, at every macroscopic time in the horizon. -/
theorem oscForward_fixed_centered {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε) (z : State n)
    (B : BilinearForm n) (hB : ∀ x y, B x y = B y x) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    (∫ b, oscForward ω ε B T hT t (z,b) ∂siteWienerLaw n) = 0 := by
  let N := size n
  let S := N^2*T
  let s := N^2*t
  have hS : 0 ≤ S := mul_nonneg (sq_nonneg _) hT
  have hs : s ∈ Icc 0 S := validMicro ht
  let e := ε.toNNReal
  have ee : (e:ℝ) = ε := Real.coe_toNNReal _ he.le
  let M := fun (r : Icc (0:ℝ) S) => referenceMartingaleProcess ω e z B S hS r
  have hm := fixedInitial_reference_martingale hω (Real.toNNReal_pos.mpr he) z B hB hS
  have H := hm.setIntegral_eq (i:=(⟨0,le_rfl,hS⟩ : Icc (0:ℝ) S)) (j:=(⟨s,hs⟩ : Icc (0:ℝ) S))
    hs.1 (s:=Set.univ) MeasurableSet.univ
  simp only [setIntegral_univ,Real.coe_toNNReal _ he.le,referenceMartingaleProcess_zero_time,integral_zero] at H
  simp only [oscForward,integral_div]
  exact (congrArg (fun r : ℝ => r/N^2) H.symm).trans (zero_div _)

/-- Signed finite-lattice FDR after averaging on the actual Wiener field. -/
theorem meanY_fdr {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j : ℕ) :
    meanY ω ε z T hT j t-observe ω z (trigTest j) =
      meanOcc ω ε z T hT t (quadraticGenerator ω (oscCorrector (oscModeWeight n j))) -
        2*meanModeEigenvalue n j*meanOcc ω ε z T hT t (meanModeU ω j) := by
  let N := size n
  let S := N^2*T
  let s := N^2*t
  have hS : 0 ≤ S := mul_nonneg (sq_nonneg _) hT
  have hs : s ∈ Icc 0 S := validMicro ht
  let B := oscCorrector (oscModeWeight n j)
  let G := quadraticGenerator ω B
  let U := oscWeightedU ω (oscModeWeight n j)
  let Y := fun b : WienerField n => observe ω (drivenPath ω ε z S hS s b) (trigTest j)
  let A := observe ω z (trigTest j)
  let I := fun f : State n → ℝ => pathWindowIntegral ω ε z f S hS 0 s
  have eq (b : WienerField n) : Y b-A = (I G b-2*I U b)/N^2 := by
    simpa only [Y,A,I,B,G,U,pathWindowIntegral,drivenPath,referenceState_initial,N] using
      oscCurrent_decomposition ω (wienerAngle ε b) (continuous_wienerAngle ε b) z hS hs j
  have iY : Integrable Y (siteWienerLaw n) := (reference_observable_integral hω ε z hS (continuous_mean_observe ω j)).1 s hs
  have cG : Continuous G := continuous_quadraticGenerator ω B
  have cU : Continuous U := continuous_oscWeightedU ω _
  have iG := integrable_pathWindowIntegral hω ε z cG hS le_rfl hs.2
  have iU := integrable_pathWindowIntegral hω ε z cU hS le_rfl hs.2
  have H := integral_congr_ae (μ:=siteWienerLaw n) (ae_of_all _ eq)
  rw [integral_sub iY (integrable_const A),integral_const,probReal_univ,one_smul,
    integral_div,integral_sub iG (iU.const_mul 2),integral_const_mul,
    integral_pathWindowIntegral hω ε z cG hS le_rfl hs.2,integral_pathWindowIntegral hω ε z cU hS le_rfl hs.2] at H
  have Ueq : U = fun x => meanModeEigenvalue n j*meanModeU ω j x := funext (oscWeightedU_mode_eigenvalue ω j)
  change (∫ b, Y b ∂siteWienerLaw n) - A = meanOcc ω ε z T hT t G - _
  rw [show 2*meanModeEigenvalue n j*meanOcc ω ε z T hT t (meanModeU ω j) =
      2*meanOcc ω ε z T hT t U by rw [Ueq,meanOcc_smul];ring]
  rw [meanOcc_micro_scale ω ε z hT ht.1 G,meanOcc_micro_scale ω ε z hT ht.1 U,H]
  ring

end H2Path.Model.ResearchQuestion
