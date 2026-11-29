import HeatRankFour
import HeatCoordinates
import HeatMeanContinuity
import ProductObservable

noncomputable section
open Matrix MeasureTheory Set
namespace H2Path.Model.ResearchQuestion

theorem heatCoords_squared_norm {n} (ω : ℝ) (x : State n) :
    (∑ k : HeatIndex n, (heatCoords ω x k)^2) = 2*totalEnergy ω x := by
  rw [Fintype.sum_prod_type]
  simp only [heatCoordinates_energyAt,←Finset.mul_sum,totalEnergy]

/-- Each site commutator is supported on its two momentum rows and columns.
The factor four for the quadratic form cancels the square of its one-half. -/
theorem heat_site_commutator_fourth {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (B : SqMat (HeatIndex n)) (i : Site n) :
    let C := bracket B (heatSiteMatrix i)
    (∫ p : State n × WienerField n, (quadraticValue (heatEnergyForm ω C)
      (drivenPath ω ε p.1 τ hτ r p.2))^2 ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ K*hs C C := by
  classical
  let S : Finset (HeatIndex n) := {(i,0),(i,1)}
  let C := bracket B (heatSiteMatrix i)
  have hcard : S.card ≤ 2 := by simp [S]
  have hrow (k : HeatIndex n) (hk : k ∉ S) (j : HeatIndex n) : heatSiteMatrix i k j = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [heatSiteMatrix_apply,hk.1,hk.2]
  have hcol (j : HeatIndex n) (hj : j ∉ S) (k : HeatIndex n) : heatSiteMatrix i k j = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [heatSiteMatrix_apply,hj.1,hj.2]
  have H := physical_strip_matrix_fourth hω hl hK ε hτ hr (heatCoords ω) (heatCoords_squared_norm ω)
    S hcard C (site_commutator_support S B (heatSiteMatrix i) hrow hcol)
  let X := fun p : State n × WienerField n => heatCoords ω (drivenPath ω ε p.1 τ hτ r p.2)
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  change (∫ p,(X p ⬝ᵥ (C.mulVec (X p))/2)^2 ∂μ) ≤ K*hs C C
  change (∫ p,(X p ⬝ᵥ (C.mulVec (X p)))^2 ∂μ) ≤ 4*K*hs C C at H
  simp_rw [div_pow]
  rw [integral_div]
  linarith

theorem continuousOn_heat_bracket_mean {n} {ω : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (S : ℝ → SqMat (HeatIndex n)) (hS : Continuous S) :
    ContinuousOn (fun r => ∫ p : State n × WienerField n,
      quadraticBracket (heatEnergyForm ω (S r)) (heatEnergyForm ω (S r))
        (drivenPath ω ε p.1 τ hτ r p.2) ∂(slowLaw laws n).prod (siteWienerLaw n)) (Icc 0 τ) := by
  apply continuousOn_slow_driven_mean hω hl ε hτ (fun q =>
    quadraticBracket (heatEnergyForm ω (S q.1)) (heatEnergyForm ω (S q.1)) q.2)
  have E : Continuous (fun x : State n => heatCoords ω x) := (heatCoords ω).continuous_of_finiteDimensional
  have ci (i : Site n) : Continuous (fun q : ℝ × State n =>
      (heatEnergyForm ω (S q.1) q.2 (siteRotation i q.2))^2) := by
    apply Continuous.pow
    change Continuous (fun q : ℝ × State n =>
      ∑ j, heatCoords ω q.2 j * ∑ k, S q.1 j k * heatCoords ω (siteRotation i q.2) k)
    apply continuous_finsetSum
    intro j _
    apply ((continuous_apply j).comp (E.comp continuous_snd)).mul
    apply continuous_finsetSum (f := fun k (q : ℝ × State n) => S q.1 j k * heatCoords ω (siteRotation i q.2) k)
    intro k _
    have H : Continuous (fun t : ℝ => S t j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp hS)
    exact (H.comp continuous_fst).mul ((continuous_apply k).comp
      (E.comp ((continuous_siteRotation i).comp continuous_snd)))
  simp only [quadraticBracket_self]
  exact (continuous_const (y := (1/2 : ℝ))).mul (continuous_finsetSum _ (fun i _ => ci i))

end H2Path.Model.ResearchQuestion
