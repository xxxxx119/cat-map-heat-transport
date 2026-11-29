import HeatFourthMoment
import H2Analysis.InitialModes

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

open private observe_shell_bound from H2Analysis.InitialModes

/-- The ENNReal variance used by the original hydro statement equals the ordinary
joint mean square. The original shell makes the square at most four almost surely. -/
theorem heat_average_variance_eq_joint {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ) {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) (j n : ℕ) :
    (∫⁻ z, conditionalReferenceVariance (referenceTestValue ω ε T hT j t n) z ∂slowLaw laws n) =
      ENNReal.ofReal (∫ p : State n × WienerField n,
        (referenceTestValue ω ε T hT j t n p -
          conditionalReferenceMean (referenceTestValue ω ε T hT j t n) p.1)^2
          ∂(slowLaw laws n).prod (siteWienerLaw n)) := by
  let Y := referenceTestValue ω ε T hT j t n
  let f := fun p : State n × WienerField n => (Y p - conditionalReferenceMean Y p.1)^2
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  have hY : Measurable Y := measurable_referenceTestValue ω ε T hT j ht n
  have hm : Measurable (conditionalReferenceMean Y) := hY.stronglyMeasurable.integral_prod_right'.measurable
  have mf : Measurable f := (hY.sub (hm.comp measurable_fst)).pow_const 2
  have shell (z : State n) (hz : totalEnergy ω z = size n) (b : WienerField n) : ‖Y (z,b)‖ ≤ 1 := by
    apply observe_shell_bound ω _ _ j
    exact (referenceState_totalEnergy ω _ _ z _ _
      ⟨mul_nonneg (sq_nonneg _) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩).trans hz
  have hi : Integrable f μ := by
    apply Integrable.of_bound mf.aestronglyMeasurable 4
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    have hmean : ‖conditionalReferenceMean Y p.1‖ ≤ 1 := by
      simpa [conditionalReferenceMean] using norm_integral_le_of_norm_le_const
        (μ := siteWienerLaw n) (ae_of_all _ (shell p.1 hp))
    have h := (norm_sub_le (Y p) (conditionalReferenceMean Y p.1)).trans
      (add_le_add (shell p.1 hp p.2) hmean)
    change ‖(Y p - conditionalReferenceMean Y p.1)^2‖ ≤ _
    rw [norm_pow]
    nlinarith [norm_nonneg (Y p - conditionalReferenceMean Y p.1)]
  change _ = ENNReal.ofReal (∫ p, f p ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact (lintegral_prod (fun p => ENNReal.ofReal (f p)) mf.ennreal_ofReal.aemeasurable).symm

theorem heat_variance_limit_of_bound {V : ℕ → ℝ≥0∞} {K : ℝ}
    (hV : ∀ n, V n ≤ ENNReal.ofReal (6*K/size n)) : Tendsto V atTop (𝓝 0) := by
  have hs : Tendsto size atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop
    exact Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n => 6*K/size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ => (0:ℝ≥0∞)) tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal H) (fun _ => zero_le) hV

end H2Path.Model.ResearchQuestion
