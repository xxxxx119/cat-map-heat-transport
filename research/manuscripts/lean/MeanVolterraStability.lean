import HeatWeightedMean

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

open private hasDerivAt_of_window_primitive from HeatWeightedMean

private theorem mean_exponential_equation (a L t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-L*t)*a - a + L*(∫ r in Icc 0 t, Real.exp (-L*r)*a) = 0 := by
  let q := fun r : ℝ => Real.exp (-L*r)*a
  have cq : Continuous q := by dsimp [q]; fun_prop
  have dq (r : ℝ) : HasDerivAt q (-L*q r) r := by
    convert (((hasDerivAt_id r).const_mul (-L)).exp.mul_const a) using 1 <;> dsimp [q] <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cq.continuousOn (fun r _ => dq r)
    ((continuous_const.mul cq).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,integral_const_mul] at H
  change q t-a+L*(∫ r in Icc 0 t, q r) = 0
  have q0 : q 0 = a := by simp [q]
  rw [q0] at H
  linarith

/-- A uniform error R in a scalar dissipative Volterra equation costs at most 2R.
The estimate holds down to t = 0 and does not accumulate an error at each mesh point. -/
theorem meanVolterra_stability {T L R a : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {y : ℝ → ℝ} (cy : ContinuousOn y (Icc 0 T))
    (H : ∀ t ∈ Icc 0 T, |y t-a+L*(∫ r in Icc 0 t, y r)| ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |y t-Real.exp (-L*t)*a| ≤ 2*R := by
  let q := fun r : ℝ => Real.exp (-L*r)*a
  let err := fun r => y r-q r
  let D := fun t => L*(∫ r in Icc 0 t, err r)
  have cq : Continuous q := by dsimp [q]; fun_prop
  have ce : ContinuousOn err (Icc 0 T) := cy.sub cq.continuousOn
  have cD : ContinuousOn D (Icc 0 T) := continuousOn_const.mul
    (intervalIntegral.continuousOn_primitive_Icc (ce.integrableOn_compact isCompact_Icc))
  have dD (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt D (L*err r) r := by
    apply HasDerivAt.const_mul
    apply hasDerivAt_of_window_primitive (A:=0) _ ce hr
    intro u _
    simp
  have bound (r : ℝ) (hr : r ∈ Icc 0 T) : |err r+D r| ≤ R := by
    have eq := mean_exponential_equation a L r hr.1
    change q r-a+L*(∫ u in Icc 0 r, q u) = 0 at eq
    change |y r-q r+L*(∫ u in Icc 0 r, y u-q u)| ≤ R
    rw [integral_sub ((cy.mono (Icc_subset_Icc_right hr.2)).integrableOn_compact isCompact_Icc)
      (cq.continuousOn.integrableOn_compact isCompact_Icc)]
    rw [show y r-q r+L*((∫ u in Icc 0 r, y u) - (∫ u in Icc 0 r, q u)) =
      y r-a+L*(∫ u in Icc 0 r, y u) by linarith]
    exact H r hr
  let P (b r : ℝ) := Real.exp (L*r)*(D r+b)
  have cP (b : ℝ) : ContinuousOn (P b) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (cD.add continuousOn_const)
  have dP (b r : ℝ) (hr : r ∈ interior (Icc 0 T)) :
      HasDerivWithinAt (P b) (L*Real.exp (L*r)*(err r+D r+b)) (interior (Icc 0 T)) r := by
    rw [interior_Icc] at hr
    apply HasDerivAt.hasDerivWithinAt
    have hd := (((hasDerivAt_id r).const_mul L).exp.mul ((dD r hr).add_const b))
    convert hd using 1
    · ext u
      simp [P,add_comm]
    · dsimp
      ring
  have upper := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T) (cP (-R)) (dP (-R))
    (fun r hr => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL (Real.exp_pos _).le)
      (by have hh := (abs_le.mp (bound r (interior_subset hr))).2; linarith))
  have lower := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) T) (cP R) (dP R)
    (fun r hr => mul_nonneg (mul_nonneg hL (Real.exp_pos _).le)
      (by have hh := (abs_le.mp (bound r (interior_subset hr))).1; linarith))
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hU := upper hz ht ht.1
  have hV := lower hz ht ht.1
  have hzero (b : ℝ) : P b 0 = b := by simp [P,D]
  rw [hzero] at hU hV
  have ub : D t ≤ R := by
    have hh : Real.exp (L*t)*(D t-R) ≤ 0 := (show P (-R) t ≤ -R from hU).trans (neg_nonpos.mpr hR)
    by_contra! hn
    exact (not_lt_of_ge hh) (mul_pos (Real.exp_pos _) (sub_pos.mpr hn))
  have lb : -R ≤ D t := by
    have hh : 0 ≤ Real.exp (L*t)*(D t+R) := hR.trans hV
    linarith [(mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hh]
  exact abs_le.mpr (by
    change -(2*R) ≤ err t ∧ err t ≤ 2*R
    have he := abs_le.mp (bound t ht)
    constructor <;> linarith [he.1,he.2])

end H2Path.Model.ResearchQuestion
