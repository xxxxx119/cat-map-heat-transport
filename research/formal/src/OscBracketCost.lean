import OscBracketLocal
import OscModes
import OscForward

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

def oscCostCoefficient (j : ℕ) : ℝ := 1152 * |waveNumber j|^2

theorem oscCostCoefficient_nonneg (j : ℕ) : 0 ≤ oscCostCoefficient j := by
  unfold oscCostCoefficient; positivity

theorem osc_corrector_bracket_mean {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (j : ℕ) :
    let B := oscCorrector (oscModeWeight n j)
    (∫ p : State n × WienerField n, quadraticBracket B B (drivenPath ω ε p.1 τ hτ r p.2)
      ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ oscCostCoefficient j*K*size n := by
  let W := |waveNumber j|
  let Z := fun p : State n × WienerField n => drivenPath ω ε p.1 τ hτ r p.2
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let e := fun (i : Site n) p => (energyAt ω (Z p) i)^2
  let B := oscCorrector (oscModeWeight n j)
  have hi (i : Site n) : Integrable (e i) μ := (osc_site_energy_second hω hl hK ε hτ hr i).1
  have hm (i : Site n) : (∫ p,e i p ∂μ) ≤ 9*K := (osc_site_energy_second hω hl hK ε hτ hr i).2
  have bi := integrable_slow_stateObservable hω hl ε (continuous_quadraticBracket B B) hτ hr
  change (∫ p, quadraticBracket B B (Z p) ∂μ) ≤ _
  calc
    _ ≤ ∫ p,128*W^2*∑ i,e i p ∂μ := integral_mono bi
      ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
      (fun p => oscCorrector_bracket_local ω _ (abs_nonneg _) (oscModeWeight_abs_le n j) (Z p))
    _ = 128*W^2*∑ i,∫ p,e i p ∂μ := by rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ 128*W^2*∑ _ : Site n,9*K := by gcongr with i; exact hm i
    _ = _ := by simp [W,oscCostCoefficient,size]; ring

theorem osc_corrector_microscopic_cost {n} {ω K ε : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hK : dualFourthBound ω laws K) (he : 0 < ε) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ)
    (j : ℕ) :
    let B := oscCorrector (oscModeWeight n j)
    let f := fun p : State n × WienerField n => (referenceMartingaleProcess ω ε p.1 B τ hτ t p.2)^2
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    Integrable f μ ∧ (∫ p,f p ∂μ) ≤ (oscCostCoefficient j*K*size n)*t := by
  let B := oscCorrector (oscModeWeight n j)
  have H := osc_slow_second_moment hω hl he B (oscCorrector_symmetric _) hτ ht
  refine ⟨H.1,H.2.trans_le ?_⟩
  let f := fun r => ∫ p : State n × WienerField n, quadraticBracket B B (drivenPath ω ε p.1 τ hτ r p.2)
    ∂(slowLaw laws n).prod (siteWienerLaw n)
  let C := oscCostCoefficient j*K*size n
  change (∫ r in Icc 0 t,f r) ≤ C*t
  have hi : ContinuousOn f (Icc 0 t) :=
    (continuousOn_slow_driven_mean hω hl ε hτ (fun p => quadraticBracket B B p.2)
      ((continuous_quadraticBracket B B).comp continuous_snd)).mono (Icc_subset_Icc_right ht.2)
  calc
    _ ≤ ∫ _r in Icc 0 t, C := by
      apply setIntegral_mono_on (hi.integrableOn_compact isCompact_Icc)
        (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
      intro r hr
      exact osc_corrector_bracket_mean hω hl hK ε hτ ⟨hr.1,hr.2.trans ht.2⟩ j
    _ = C*t := by rw [setIntegral_const,Real.volume_real_Icc_of_le ht.1,sub_zero,smul_eq_mul,mul_comm]

/-- A single, fixed corrector throughout the macroscopic window. The N⁻⁴
from the square, the N² change of clock and the N site sum yield 1/N. -/
theorem osc_corrector_diffusive_cost {n} {ω K ε : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (he : 0 < ε) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (j : ℕ) :
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    let f := fun p => (oscForward ω ε (oscCorrector (oscModeWeight n j)) T hT t p)^2
    Integrable f μ ∧ (∫ p,f p ∂μ) ≤ oscCostCoefficient j*t*K/size n := by
  let N := size n
  let B := oscCorrector (oscModeWeight n j)
  have hN : 0 < N := by dsimp [N,size]; positivity
  have hτ : 0 ≤ N^2*T := mul_nonneg (sq_nonneg N) hT
  have htime : N^2*t ∈ Icc 0 (N^2*T) := ⟨mul_nonneg (sq_nonneg _) ht.1,
    mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have H := osc_corrector_microscopic_cost (n:=n) hω hl hK he hτ htime j
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let g := fun p : State n × WienerField n => (referenceMartingaleProcess ω ε p.1 B (N^2*T) hτ (N^2*t) p.2)^2
  change Integrable g μ ∧ (∫ p, g p ∂μ) ≤ (oscCostCoefficient j*K*N)*(N^2*t) at H
  have eq (p : State n × WienerField n) : (oscForward ω ε B T hT t p)^2 = g p / N^4 := by
    change (_/N^2)^2 = _^2/N^4
    rw [div_pow]; ring
  change Integrable (fun p => (oscForward ω ε B T hT t p)^2) μ ∧
    (∫ p,(oscForward ω ε B T hT t p)^2 ∂μ) ≤ oscCostCoefficient j*t*K/N
  simp_rw [eq]
  refine ⟨H.1.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right H.2 (by positivity : 0 ≤ N^4)).trans_eq (by
    field_simp)

end H2Path.Model.ResearchQuestion
