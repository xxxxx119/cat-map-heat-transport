import H2Analysis.ReferenceHydro
import HeatVarianceConversion

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

/-- Both time variables are quantified inside one full-measure event. -/
theorem osc_modulus_ae {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Y M : (n : ℕ) → Ω n → ℝ → ℝ)
    {T D C : ℝ} (hD : 0 ≤ D)
    (hpath : ∀ n, ∀ᵐ w ∂μ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |Y n w s-Y n w t| ≤ D*dist s t+C/size n+|M n w s|+|M n w t|)
    (htail : ∀ a : ℝ, 0<a → Tendsto (fun n => μ n (modeErrorEvent T a (M n))) atTop (𝓝 0)) :
    ∀ r : ℝ, 0<r → ∀ η : ℝ≥0∞, 0<η → ∃ h : ℝ, 0<h ∧
      ∀ᶠ n in atTop, μ n (modeModulusEvent T h r (Y n)) ≤ η := by
  intro r hr η hη
  have hp : 0 < D+1 := by linarith
  have ha : 0 < r/4 := by linarith
  refine ⟨r/4/(D+1),div_pos ha hp,?_⟩
  have hs : Tendsto size atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => C/size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  filter_upwards [hc.eventually_lt_const ha,ENNReal.tendsto_nhds_zero.mp (htail _ ha) η hη] with n hn hηn
  apply le_trans (measure_mono_ae (t:=modeErrorEvent T (r/4) (M n)) ?_) hηn
  filter_upwards [hpath n] with w hw
  rintro ⟨s,hs,t,ht,hst,hbig⟩
  by_contra H
  have small (u : ℝ) (hu : u ∈ Icc 0 T) : |M n w u| ≤ r/4 := le_of_not_gt (fun h => H ⟨u,hu,h⟩)
  have hnear := (lt_div_iff₀ hp).mp hst
  nlinarith [hw s hs t ht,small s hs,small t ht,dist_nonneg (x:=s) (y:=t)]

theorem osc_zero_horizon_event {Ω : Type*} (h : ℝ) {r : ℝ} (hr : 0 ≤ r) (Y : Ω → ℝ → ℝ) :
    modeModulusEvent 0 h r Y = ∅ := by
  ext w
  constructor
  · rintro ⟨s,hs,t,ht,_,hbig⟩
    have := le_antisymm hs.2 hs.1
    have := le_antisymm ht.2 ht.1
    simp_all
    linarith
  · simp

end H2Path.Model.ResearchQuestion
