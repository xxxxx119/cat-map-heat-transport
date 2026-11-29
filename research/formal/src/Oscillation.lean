import OscProbability
import OscPathDecomposition
import OscModulus
import HeatVariance

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace H2Path.Model.ResearchQuestion

/-- An explicit macroscopic mesh and a finite-size tail for the original event. -/
theorem reference_mode_modulus_rate {n} {ω K : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℕ → ℝ) (he : 0 < ε n) {T : ℝ} (hT : 0 ≤ T) (j : ℕ) {r : ℝ} (hr : 0 < r)
    (hn : 24 * |waveNumber j| / size n ≤ r/4) :
    ((slowLaw laws n).prod (siteWienerLaw n))
      (modeModulusEvent T ((r/4)/(24*(waveNumber j)^2+1)) r
        (fun p t => referenceTestValue ω ε T hT j t n p)) ≤
      ENNReal.ofReal (16*oscCostCoefficient j*T*K/(size n*r^2)) := by
  let M := fun (p : State n × WienerField n) t =>
    oscForward ω (ε n) (oscCorrector (oscModeWeight n j)) T hT t p
  have ha : 0 < r/4 := by linarith
  apply le_trans (measure_mono_ae (t:=modeErrorEvent T (r/4) M) ?_) ?_
  · filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    rintro ⟨s,hs,t,ht,hclose,hbig⟩
    by_contra H
    have small (u : ℝ) (hu : u ∈ Icc 0 T) : |M p u| ≤ r/4 := le_of_not_gt (fun h => H ⟨u,hu,h⟩)
    have near := (lt_div_iff₀ (by positivity : 0 < 24*(waveNumber j)^2+1)).mp hclose
    have inc := osc_path_increment ω (ε n) hT j p hp hs ht
    change |referenceTestValue ω ε T hT j s n p-referenceTestValue ω ε T hT j t n p| ≤
      (24*(waveNumber j)^2)*dist s t+24 * |waveNumber j| /size n+|M p s|+|M p t| at inc
    nlinarith [small s hs,small t ht,dist_nonneg (x:=s) (y:=t)]
  · have h := osc_corrector_max_cost (n:=n) hω hl hK he hT j ha
    apply h.trans_eq
    congr 1
    have hs : 0 < size n := by unfold size; positivity
    field_simp
    ring

theorem referenceHydro_oscillation_proved {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, 2 ≤ j → ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, ((slowLaw laws n).prod (siteWienerLaw n))
        (modeModulusEvent T h r (fun p t => referenceTestValue ω ε T hT j t n p)) ≤ η := by
  intro j _
  obtain ⟨K,_,hK⟩ := legalInitial_dualFourthBound hl
  let M := fun n (p : State n × WienerField n) t =>
    oscForward ω (ε n) (oscCorrector (oscModeWeight n j)) T hT t p
  apply osc_modulus_ae _ _ M (D:=24*(waveNumber j)^2) (C:=24 * |waveNumber j|) (by positivity)
  · intro n
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    intro s hs t ht
    exact osc_path_increment ω (ε n) hT j p hp hs ht
  · intro a ha
    exact osc_corrector_max_vanishes hω hl hK ε he hT j ha

/-- The only remaining analytic input for this original reference structure is its
unchanged deterministic-initial-state mean-response estimate. -/
theorem referenceHydroInputs_of_meanResponse {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) {T : ℝ} (hT : 0 ≤ T)
    (meanResponse : ∀ j : ℕ, 2 ≤ j → ∀ t ∈ Ioc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ z : State n, totalEnergy ω z = size n →
        |conditionalReferenceMean (referenceTestValue ω ε T hT j t n) z -
          heatMultiplier ω t j * observe ω z (trigTest j)| ≤ δ) :
    ReferenceHydroInputs ω laws T hT ε :=
  ⟨meanResponse,referenceHydro_variance_proved hω hl ε he hT,
    referenceHydro_oscillation_proved hω hl ε he hT⟩

end H2Path.Model.ResearchQuestion
