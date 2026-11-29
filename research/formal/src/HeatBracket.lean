import HeatCoordinateMoment
import HeatGeneratorBridge
import HeatMeanContinuity

noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise
namespace H2Path.Model.ResearchQuestion

/-- Pointwise bound with the same K as legalInitial, including the one-half
covariance density and every physical site. -/
theorem heat_bracket_expectation_le {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (B : SqMat (HeatIndex n))
    (hB : B.transpose = B) :
    (∫ p : State n × WienerField n, quadraticBracket (heatEnergyForm ω B) (heatEnergyForm ω B)
        (drivenPath ω ε p.1 τ hτ r p.2) ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤
      (K/2)*∑ i : Site n, hs (bracket B (heatSiteMatrix i)) (bracket B (heatSiteMatrix i)) := by
  let X := fun p : State n × WienerField n => drivenPath ω ε p.1 τ hτ r p.2
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let C := fun i => bracket B (heatSiteMatrix i)
  let f := fun (i : Site n) p => (quadraticValue (heatEnergyForm ω (C i)) (X p))^2
  have hi (i) : Integrable (f i) μ := integrable_slow_stateObservable hω hl ε
    ((continuous_quadraticValue (heatEnergyForm ω (C i))).pow 2) hτ hr
  have hd (x : State n) : quadraticBracket (heatEnergyForm ω B) (heatEnergyForm ω B) x =
      (1/2 : ℝ) * ∑ i, (quadraticValue (heatEnergyForm ω (C i)) x)^2 := by
    rw [quadraticBracket_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [heatEnergyForm_rotation ω B hB i x]
  simp_rw [hd]
  change (∫ p,(1/2:ℝ)*∑ i, f i p ∂μ) ≤ _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ (1/2:ℝ) * ∑ i,K*hs (C i) (C i) := by
      gcongr with i
      exact heat_site_commutator_fourth hω hl hK ε hτ hr B i
    _ = _ := by rw [←Finset.mul_sum]; ring


end H2Path.Model.ResearchQuestion
