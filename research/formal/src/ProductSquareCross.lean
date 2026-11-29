import ConditionalQuadraticDynkin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

theorem fixed_referenceMartingaleProcess_bound {n : ℕ} {ω : ℝ} (hω : 0 < ω) (ε : ℝ)
    (z : State n) (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : WienerField n, ∀ r ∈ Icc 0 τ,
      ‖referenceMartingaleProcess ω ε z B τ hτ r b‖ ≤ K := by
  obtain ⟨F,hF⟩ := bound_on_energy_level hω z (continuous_quadraticValue B)
  obtain ⟨G,hG⟩ := bound_on_energy_level hω z (continuous_quadraticGenerator ω B)
  have hF0 := (norm_nonneg _).trans (hF z rfl)
  have hG0 := (norm_nonneg _).trans (hG z rfl)
  refine ⟨F+F+G*τ,by positivity,?_⟩
  intro b r hr
  have H (u : ℝ) (hu : u ∈ Icc 0 τ) : totalEnergy ω (drivenPath ω ε z τ hτ u b) = totalEnergy ω z :=
    referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ hu
  have hc : ‖referenceCompensator ω ε z B τ hτ r b‖ ≤ G*volume.real (Icc 0 r) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' isCompact_Icc.measure_lt_top
    exact ae_of_all _ fun u hu => hG _ (H u ⟨hu.1,hu.2.trans hr.2⟩)
  rw [Real.volume_real_Icc_of_le hr.1,sub_zero] at hc
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (hF _ (H r hr)) (hF _ (H 0 ⟨le_rfl,hτ⟩))))
    (hc.trans (mul_le_mul_of_nonneg_left hr.2 hG0)))

attribute [local instance] Measure.Subtype.measureSpace

set_option maxHeartbeats 230000 in
/-- The integral of the past drift times a future martingale increment is
centered. Conditional pull-out is applied at each intermediate physical time. -/
theorem square_cross_centered {n : ℕ} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0} (he : 0 < e)
    (z : State n) (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {t : ℝ} (ht : 0 ≤ t) :
    let M := referenceMartingaleProcess ω e z B t ht
    let g := fun r b => quadraticGenerator ω B (drivenPath ω e z t ht r b)
    let W := fun b : WienerField n => ∫ r in Icc 0 t, (M t b-M r b)*g r b
    Integrable W (siteWienerLaw n) ∧ (∫ b, W b ∂siteWienerLaw n) = 0 := by
  let M := referenceMartingaleProcess ω e z B t ht
  let g := fun r b => quadraticGenerator ω B (drivenPath ω e z t ht r b)
  let X := fun (r : Icc 0 t) (b : WienerField n) => (M t b - M r b)*g r b
  let μ := siteWienerLaw n
  have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have mM (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable (M s) :=
    (stronglyMeasurable_referenceMartingaleProcess_physical ω e z B ht ⟨s,hs.1⟩ hs.2).measurable.mono
      ((physicalFiltration n e).le ⟨s,hs.1⟩) le_rfl
  have mg (r : ℝ) (hr : r ∈ Icc 0 t) : Measurable (g r) :=
    (continuous_quadraticGenerator ω B).measurable.comp (continuous_drivenPath_at_time ω e z ht r hr).measurable
  have cont (b) : Continuous (fun r : Icc 0 t => X r b) := by
    have c : ContinuousOn (fun r => (M t b-M r b)*g r b) (Icc 0 t) :=
      (continuousOn_const.sub (continuousOn_referenceMartingaleProcess ω e z B ht b)).mul
      ((continuous_quadraticGenerator ω B).comp_continuousOn
        (continuousOn_referenceState ω (wienerAngle e b) (continuous_wienerAngle e b) z t ht))
    exact continuousOn_iff_continuous_domRestrict.mp c
  have mX (r : Icc 0 t) : Measurable (X r) := ((mM t htt).sub (mM r r.2)).mul (mg r r.2)
  obtain ⟨K,hK,HK⟩ := fixed_referenceMartingaleProcess_bound hω e z B ht
  obtain ⟨G,HG⟩ := bound_on_energy_level hω z (continuous_quadraticGenerator ω B)
  have bound (r : Icc 0 t) (b : WienerField n) : ‖X r b‖ ≤ (K+K)*G := by
    change ‖(M t b-M r b)*g r b‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((norm_sub_le ..).trans (add_le_add (HK b t htt) (HK b r r.2)))
      (HG _ (referenceState_totalEnergy _ _ _ _ _ ht r.2)) (norm_nonneg _) (add_nonneg hK hK)
  have : IsFiniteMeasure (volume : Measure (Icc 0 t)) := by
    constructor
    change (Measure.comap Subtype.val (volume : Measure ℝ)) (univ : Set (Icc 0 t)) < ⊤
    rw [comap_subtype_coe_apply measurableSet_Icc,image_univ,Subtype.range_coe_subtype]
    exact isCompact_Icc.measure_lt_top
  have joint : Integrable (Function.uncurry X) (volume.prod μ) :=
    Integrable.of_bound (measurable_uncurry_of_continuous_of_measurable cont mX).aestronglyMeasurable
      ((K+K)*G) (ae_of_all _ (fun p => bound p.1 p.2))
  have window (b : WienerField n) : (∫ r : Icc 0 t, X r b) = ∫ r in Icc 0 t, (M t b-M r b)*g r b :=
    integral_subtype measurableSet_Icc (fun u : ℝ => (M t b-M u b)*g u b)
  have inner (r : Icc 0 t) : (∫ b, X r b ∂μ) = 0 := by
    let s : ℝ≥0 := ⟨r,r.2.1⟩
    let m := physicalFiltration n e s
    have hm := (physicalFiltration n e).le s
    have hend := fixedInitial_conditional_quadratic_dynkin hω he z B hB ht s r.2.2 le_rfl
    have eq : referenceDynkinIncrement ω e z B t ht s t = M t - M r :=
      funext fun b => referenceDynkinIncrement_eq_sub ω e z B ht r.2.1 r.2.2 le_rfl b
    rw [eq] at hend
    have ag : StronglyMeasurable[m] (g r) := ((continuous_quadraticGenerator ω B).measurable.comp
      (measurable_drivenPath_from_history ω e s (measurable_const (a:=z)) (W:=id)
        (measurable_stoppedWienerField_physical n e s) ht r.2 le_rfl)).stronglyMeasurable
    have iX : Integrable ((M t-M r)*g r) μ := Integrable.of_bound
      (mX r).aestronglyMeasurable _ (ae_of_all _ (bound r))
    have iM := (integrable_referenceMartingaleProcess hω e z B ht htt).sub
      (integrable_referenceMartingaleProcess hω e z B ht r.2)
    have H := (condExp_mul_of_stronglyMeasurable_right ag iX iM).trans (hend.mul (Filter.EventuallyEq.rfl))
    simp only [zero_mul] at H
    change (∫ b, ((M t-M r)*g r) b ∂μ) = 0
    rw [← integral_condExp hm,integral_congr_ae H]
    simp
  constructor
  · exact joint.integral_prod_right.congr (ae_of_all _ window)
  · calc
      _ = ∫ b, ∫ r : Icc 0 t, X r b ∂volume ∂μ :=
        integral_congr_ae (ae_of_all _ fun b => (window b).symm)
      _ = ∫ r : Icc 0 t, ∫ b, X r b ∂μ ∂volume := (integral_integral_swap joint).symm
      _ = 0 := by simp_rw [inner]; simp

end H2Path.Model.ResearchQuestion
