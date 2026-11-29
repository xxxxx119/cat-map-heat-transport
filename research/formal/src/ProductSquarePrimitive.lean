import ConditionalCompensator
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

/-- Ordinary chain rule for the square of a pathwise drift integral.
Only continuity on the prescribed interval is used. -/
theorem square_primitive_integral {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 t)) :
    2 * (∫ r in Icc 0 t, (∫ u in Icc 0 r, g u) * g r) = (∫ r in Icc 0 t, g r)^2 := by
  let k := IccExtend ht (fun r : Icc 0 t => g r)
  have hk : Continuous k := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hg)
  have keq (r : ℝ) (hr : r ∈ Icc 0 t) : k r = g r := IccExtend_of_mem ht _ hr
  let A := fun v : ℝ => ∫ u in 0..v, k u
  have hA (x : ℝ) : HasDerivAt A (k x) x := intervalIntegral.integral_hasDerivAt_right
    (hk.intervalIntegrable ..) hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have eqA (r : ℝ) (hr : r ∈ Icc 0 t) : A r = ∫ u in Icc 0 r, g u := by
    dsimp [A]
    rw [intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun u hu => keq u ⟨hu.1,hu.2.trans hr.2⟩
  have hsq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun r => (A r)^2) (f' := fun r => 2 * (A r*k r))
    (fun r _ => by convert (hA r).pow 2 using 1; ring)
    ((continuous_const.mul (cA.mul hk)).intervalIntegrable ..)
  have h0 : A 0 = 0 := by simp [A]
  have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,integral_const_mul,h0,
    zero_pow (by decide : 2 ≠ 0),sub_zero,eqA t htt] at hsq
  rw [← hsq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun r hr => by rw [eqA r hr,keq r hr]

/-- A deterministic algebraic identity isolates the only martingale cross term.
The variation correction in the finite-variation drift comes from the chain rule. -/
theorem square_compensation_identity {t : ℝ} (ht : 0 ≤ t) (F G Γ : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 t)) (hG : ContinuousOn G (Icc 0 t))
    (hΓ : ContinuousOn Γ (Icc 0 t)) :
    let A := fun r : ℝ => ∫ u in Icc 0 r, G u
    let M := fun r : ℝ => F r - F 0 - A r
    (M t)^2 - (∫ r in Icc 0 t, Γ r) =
      (F t * F t - F 0 * F 0 - (∫ r in Icc 0 t, F r*G r + F r*G r + Γ r)) -
        2*F 0*M t - 2*(∫ r in Icc 0 t, (M t-M r)*G r) := by
  dsimp only
  let A := fun r : ℝ => ∫ u in Icc 0 r, G u
  let M := fun r : ℝ => F r-F 0-A r
  change (M t)^2 - _ = (_ - _ - _) - 2*F 0*M t - 2*(∫ r in Icc 0 t, (M t-M r)*G r)
  have FG := (hF.mul hG).integrableOn_compact (μ := volume) isCompact_Icc
  have GG := hG.integrableOn_compact (μ := volume) isCompact_Icc
  have cA : ContinuousOn A (Icc 0 t) := intervalIntegral.continuousOn_primitive_Icc GG
  have AG := (cA.mul hG).integrableOn_compact (μ := volume) isCompact_Icc
  have eq (r : ℝ) : (M t-M r)*G r = ((M t+F 0)*G r-F r*G r)+A r*G r := by dsimp [M]; ring
  simp_rw [eq]
  have p := integral_add (FG.add FG) (hΓ.integrableOn_compact isCompact_Icc)
  have q := integral_add FG FG
  have c := integral_add ((GG.const_mul (M t+F 0)).sub FG) AG
  have d := integral_sub (GG.const_mul (M t+F 0)) FG
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at p q c d
  rw [p,q,c,d,integral_const_mul]
  have hsq : 2 * (∫ r in Icc 0 t, A r * G r) = (A t)^2 := square_primitive_integral ht G hG
  change (M t)^2 - _ = _ - 2 * F 0 * M t - 2 * ((M t + F 0) * A t - _ + _)
  dsimp only [M]
  linear_combination hsq

end H2Path.Model.ResearchQuestion
