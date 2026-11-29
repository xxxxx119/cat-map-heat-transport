import HeatModeCenter
import FixedInitialQuadraticDynkin
import OscPathDecomposition

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

def meanOcc {n} (ω ε : ℝ) (z : State n) (T : ℝ) (hT : 0 ≤ T) (t : ℝ) (f : State n → ℝ) : ℝ :=
  ∫ r in Icc 0 t, ∫ b, f (drivenPath ω ε z ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT)
    ((size n)^2*r) b) ∂siteWienerLaw n

private theorem mean_microtime {n : ℕ} {T r : ℝ} (hr : r ∈ Icc 0 T) :
    (size n)^2*r ∈ Icc 0 ((size n)^2*T) :=
  ⟨mul_nonneg (sq_nonneg _) hr.1,mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩

private theorem meanOcc_integrable {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {f : State n → ℝ} (hf : Continuous f) :
    IntegrableOn (fun r => ∫ b, f (drivenPath ω ε z ((size n)^2*T)
      (mul_nonneg (sq_nonneg _) hT) ((size n)^2*r) b) ∂siteWienerLaw n) (Icc 0 t) := by
  have h := (reference_observable_integral hω ε z (mul_nonneg (sq_nonneg (size n)) hT) hf).2
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact h.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hu => mean_microtime ⟨hu.1,hu.2.trans ht.2⟩)

theorem meanOcc_add {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {f g : State n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanOcc ω ε z T hT t (fun x => f x + g x) =
      meanOcc ω ε z T hT t f + meanOcc ω ε z T hT t g := by
  unfold meanOcc
  rw [← integral_add (meanOcc_integrable hω ε z hT ht hf) (meanOcc_integrable hω ε z hT ht hg)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have h := mean_microtime (n:=n) (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)
  exact integral_add ((reference_observable_integral hω ε z _ hf).1 _ h)
    ((reference_observable_integral hω ε z _ hg).1 _ h)

theorem meanOcc_smul {n} (ω ε : ℝ) (z : State n) {T : ℝ} (hT : 0 ≤ T) (t c : ℝ) (f : State n → ℝ) :
    meanOcc ω ε z T hT t (fun x => c*f x) = c*meanOcc ω ε z T hT t f := by
  simp only [meanOcc,integral_const_mul]

def meanOccLinear {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) (T : ℝ) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : C(State n,ℝ) →ₗ[ℝ] ℝ where
  toFun f := meanOcc ω ε z T hT t f
  map_add' f g := meanOcc_add hω ε z hT ht f.continuous g.continuous
  map_smul' c f := meanOcc_smul ω ε z hT t c f

theorem meanOcc_bound {n} {ω ε : ℝ} {z : State n} {T t C : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hz : totalEnergy ω z = size n) {f : State n → ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, totalEnergy ω x = size n → |f x| ≤ C) :
    |meanOcc ω ε z T hT t f| ≤ C*T := by
  unfold meanOcc
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht.2 hC)
  have hinner (r : ℝ) (hr : r ∈ Set.uIoc 0 t) : ‖∫ b, f (drivenPath ω ε z ((size n)^2*T)
    (mul_nonneg (sq_nonneg _) hT) ((size n)^2*r) b) ∂siteWienerLaw n‖ ≤ C := by
    rw [uIoc_of_le ht.1] at hr
    have H := mean_microtime (n:=n) (show r ∈ Icc 0 T from ⟨hr.1.le,hr.2.trans ht.2⟩)
    simpa using norm_integral_le_of_norm_le_const (μ:=siteWienerLaw n) (C:=C)
      (f:=fun b => f (drivenPath ω ε z ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT) ((size n)^2*r) b))
      (ae_of_all _ (fun b =>
      hb _ ((referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z
        ((size n)^2*T) (mul_nonneg (sq_nonneg _) hT) H).trans hz)))
  simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using intervalIntegral.norm_integral_le_of_norm_le_const hinner

theorem meanOcc_dynkin_bound {n} {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε) (z : State n) {T t C : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hz : totalEnergy ω z = size n) (B : BilinearForm n)
    (hB : ∀ x y,B x y=B y x) (hb : ∀ x, totalEnergy ω x = size n → |quadraticValue B x| ≤ C) :
    |meanOcc ω ε z T hT t (quadraticGenerator ω B)| ≤ 2*C/(size n)^2 := by
  let N := size n
  have hp : 0 < N := by dsimp [N,size]; positivity
  let hS := mul_nonneg (sq_nonneg N) hT
  let X := drivenPath ω ε z (N^2*T) hS
  let g (s : ℝ) := ∫ b, quadraticGenerator ω B (X s b) ∂siteWienerLaw n
  have h := reference_dynkin_expectation hω he z B hB hS (mean_microtime ht)
  change (∫ b, quadraticValue B (X (N^2*t) b) ∂siteWienerLaw n) = quadraticValue B z + ∫ s in Icc 0 (N^2*t), g s at h
  have hscale : meanOcc ω ε z T hT t (quadraticGenerator ω B) =
      (∫ s in Icc 0 (N^2*t),g s)/N^2 := by
    change (∫ r in Icc 0 t, g (N^2*r)) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_comp_mul_left g (pow_ne_zero 2 hp.ne'),mul_zero,
      intervalIntegral.integral_of_le (mul_nonneg (sq_nonneg N) ht.1),← integral_Icc_eq_integral_Ioc]
    simp [div_eq_mul_inv,smul_eq_mul,mul_comm]
  rw [hscale,abs_div,abs_of_nonneg (sq_nonneg N)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh : |∫ b, quadraticValue B (X (N^2*t) b) ∂siteWienerLaw n| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ:=siteWienerLaw n) (C:=C)
      (f:=fun b => quadraticValue B (X (N^2*t) b)) (ae_of_all _ (fun b =>
      hb _ ((referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z _ hS
       (mean_microtime ht)).trans hz)))
  rw [show (∫ s in Icc 0 (N^2*t),g s) = (∫ b,quadraticValue B (X (N^2*t) b) ∂siteWienerLaw n)-quadraticValue B z by linarith]
  exact (abs_sub _ _).trans (by linarith [hb z hz])

end H2Path.Model.ResearchQuestion
