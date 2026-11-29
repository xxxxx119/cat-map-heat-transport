import InitialProfile
import H2Analysis.ReferenceFixed

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace H2Path.Model.ResearchQuestion

private theorem profile_sine_setIntegral {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ico 0 a, Real.sin (2*Real.pi*x)) =
    (1 - Real.cos (2*Real.pi*a))/(2*Real.pi) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  apply (eq_div_iff (by positivity : 2*Real.pi ≠ 0)).2
  rw [mul_comm,intervalIntegral.mul_integral_comp_mul_left,integral_sin]
  simp

/-- The original periodic test with index 3 detects the nonconstant profile. -/
theorem initialProfile_sine :
    (∫ u, trigTest 3 u ∂(initialProfile : Measure ℝ)) = 1/Real.pi := by
  let f := fun x : ℝ => Real.sin (2*Real.pi*x)
  have htrig : trigTest 3 = f := by funext x; norm_num [trigTest,waveNumber,f]
  have cf : Continuous f := by dsimp [f]; fun_prop
  have hi (a : ℝ) : IntegrableOn f (Ico 0 a) volume :=
    (cf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  rw [htrig]
  change (∫ x, f x ∂(ENNReal.ofReal (1/2) • volume.restrict (Ico 0 1) +
    volume.restrict (Ico 0 (1/2)))) = _
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top) (hi _),integral_smul_measure]
  dsimp only [f]
  rw [profile_sine_setIntegral (by norm_num : (0:ℝ) ≤ 1),
    profile_sine_setIntegral (by norm_num : (0:ℝ) ≤ 1/2),mul_one,Real.cos_two_pi,
    show 2*Real.pi*(1/2) = Real.pi by ring,Real.cos_pi]
  simp
  ring

theorem initialProfile_heatMode (ω t : ℝ) :
    heatMode ω initialProfile t 3 = heatMultiplier ω t 3 / Real.pi := by
  rw [heatMode,initialProfile_sine,heatMultiplier]
  ring

end H2Path.Model.ResearchQuestion
