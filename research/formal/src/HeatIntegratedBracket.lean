import HeatBracket
import HeatReverse

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.Elementwise
namespace H2Path.Model.ResearchQuestion
open private bracketLinear heatPairing from HeatDissipation

/-- The integrated bracket of the backward family is bounded by its initial
HS budget, independently of the microscopic horizon and of the chain size. -/
theorem heat_integrated_bracket_le {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (hK0 : 0 ≤ K) (ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (B : SqMat (HeatIndex n)) (hB : B.transpose = B) :
    let S := fun r => heatBackward (heatHamiltonian n ω) heatSiteMatrix B (τ-r)
    (∫ r in Icc 0 τ, ∫ p : State n × WienerField n,
      quadraticBracket (heatEnergyForm ω (S r)) (heatEnergyForm ω (S r))
        (drivenPath ω ε p.1 τ hτ r p.2) ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ K*hs B B := by
  let A := heatHamiltonian n ω
  let J := heatSiteMatrix (n:=n)
  let S := fun r => heatBackward A J B (τ-r)
  let D := fun r => ∑ i, hs (bracket (S r) (J i)) (bracket (S r) (J i))
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let m := fun r => ∫ p : State n × WienerField n, quadraticBracket (heatEnergyForm ω (S r))
    (heatEnergyForm ω (S r)) (drivenPath ω ε p.1 τ hτ r p.2) ∂μ
  have cs : Continuous S := (continuous_iff_continuousAt.mpr (fun t =>
    (heatBackward_hasDerivAt A J B t).continuousAt)).comp (continuous_const.sub continuous_id)
  have cd : Continuous D := by
    apply continuous_finsetSum
    intro i _
    let L := (bracketLinear (J i)).toContinuousLinearMap
    change Continuous (fun t => heatPairing (L (S t)) (L (S t)))
    exact (heatPairing.continuous.comp (L.continuous.comp cs)).clm_apply (L.continuous.comp cs)
  have hm := continuousOn_heat_bracket_mean hω hl ε hτ S cs
  have hb := heatBackward_reverse_budget A J (heatHamiltonian_skew n ω) heatSiteMatrix_skew B hτ
  have cD : Continuous (fun r => (K/2)*D r) := continuous_const.mul cd
  change (∫ r in Icc 0 τ, m r) ≤ _
  calc
    _ ≤ ∫ r in Icc 0 τ, (K/2)*D r := by
      apply setIntegral_mono_on (hm.integrableOn_compact isCompact_Icc)
        (cD.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      intro r hr
      exact heat_bracket_expectation_le hω hl hK ε hτ hr (S r)
        (heatBackward_symmetric A J (heatHamiltonian_skew n ω) heatSiteMatrix_skew B hB (τ-r))
    _ = K*((1/2 : ℝ)*(∫ r in Icc 0 τ,D r)) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hK0

end H2Path.Model.ResearchQuestion
