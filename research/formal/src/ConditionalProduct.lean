import FixedInitialQuadraticDynkin
import Mathlib.Probability.Martingale.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace H2Path.Model.ResearchQuestion

/-- If every deterministic past state centers a kernel against the future law,
the same kernel evaluated at the random past state has conditional mean zero. -/
theorem centered_future_condExp {Ω P X Y : Type*}
    [MeasurableSpace Ω] [mP : MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    [IsProbabilityMeasure ν] {past : Ω → P} {future : Ω → Y}
    (mp : Measurable past) (hi : IndepFun past future μ)
    (law : HasLaw future ν μ) {x : Ω → X}
    (mx : Measurable[MeasurableSpace.comap past mP] x)
    (K : X × Y → ℝ) (mK : Measurable K) (center : ∀ a, (∫ y, K (a,y) ∂ν) = 0)
    (integ : Integrable (fun w => K (x w, future w)) μ) :
    μ[fun w => K (x w, future w) | MeasurableSpace.comap past mP] =ᵐ[μ] 0 := by
  classical
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq mp.comap_le integ
    (fun _ _ _ => (integrable_const (0:ℝ)).integrableOn) _ stronglyMeasurable_zero.aestronglyMeasurable
  intro S hS _
  let YS (w : Ω) := (S.indicator (fun _ => (1:ℝ)) w, x w)
  have mYS : Measurable[MeasurableSpace.comap past mP] YS :=
    (measurable_const.indicator hS).prodMk mx
  have mg := mYS.mono mp.comap_le le_rfl
  have ind : IndepFun YS future μ := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    obtain ⟨U,hU,e⟩ := mYS hA
    rw [← e]
    exact hi.measure_inter_preimage_eq_mul U B hU hB
  let η := μ.map YS
  have : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map_iff mg.aemeasurable |>.mpr inferInstance
  have joint := ind.hasLaw_prod (show HasLaw YS η μ from ⟨mg.aemeasurable,rfl⟩) law
  let W (p : (ℝ × X) × Y) := p.1.1 * K (p.1.2,p.2)
  have mW : Measurable W := (measurable_fst.comp measurable_fst).mul
    (mK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have indicator_eq :
      S.indicator (fun w => K (x w,future w)) = fun w => W (YS w,future w) := by
    funext w
    by_cases hw : w ∈ S <;> simp [W,YS,hw]
  have hc := integ.indicator (mp.comap_le _ hS)
  rw [indicator_eq] at hc
  have hW : Integrable W (η.prod ν) := by
    rw [← joint.map_eq,integrable_map_measure mW.aestronglyMeasurable joint.aemeasurable]
    exact hc
  simp only [integral_zero]
  rw [← integral_indicator (mp.comap_le _ hS),indicator_eq]
  change 0 = ∫ w, (W ∘ (fun u => (YS u,future u))) w ∂μ
  rw [joint.integral_comp (f := W) mW.aestronglyMeasurable,integral_prod W hW]
  simp [W,integral_const_mul,center]

end H2Path.Model.ResearchQuestion
