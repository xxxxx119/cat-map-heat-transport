import ProductConditionalWindow
import DynkinSplit
import H2Analysis.ResponseMoment

noncomputable section
open MeasureTheory Set
namespace H2Path.Model.ResearchQuestion

/-- The constant and normalization in the original `fourthMoment` hypothesis. -/
def dualFourthBound (ω : ℝ) (laws : Laws) (K : ℝ) : Prop :=
  ∀ n (a : State n), (∀ z, (linearEval a z)^2 ≤ 2 * totalEnergy ω z) →
    (∫ w : Sample n, |linearEval a w.1|^4 ∂(laws n : Measure (Sample n))) ≤ K

theorem legalInitial_dualFourthBound {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) : ∃ K : ℝ, 0 ≤ K ∧ dualFourthBound ω laws K :=
  hl.2.2.2.2

def physicalReferenceLinear {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun r => θ r i)) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) :
    State n →ₗ[ℝ] State n :=
  (rotationOperator (fun i => -θ r i)).toLinearMap.comp
    ((referenceCurveLinear ω θ hθ τ hτ r hr).comp (rotationOperator (θ 0)).toLinearMap)

theorem physicalReference_linear_fourth {n} {ω K : ℝ} {laws : Laws} (hK : dualFourthBound ω laws K)
    (θ : ℝ → Site n → ℝ) (hθ : ∀ i, Continuous (fun r => θ r i)) {τ r : ℝ}
    (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (L : State n →ₗ[ℝ] ℝ)
    (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) :
    (∫ z, (L (referenceState ω θ hθ z τ hτ r))^4 ∂slowLaw laws n) ≤ K := by
  let T := physicalReferenceLinear ω θ hθ hτ hr
  obtain ⟨a,ha⟩ := exists_linearEval (L.comp T)
  have hnorm (z : State n) : (linearEval a z)^2 ≤ 2*totalEnergy ω z := by
    rw [ha]
    exact (hL (T z)).trans_eq (congrArg (2*·) (referenceState_totalEnergy ω θ hθ z τ hτ hr))
  have H := hK n a hnorm
  simp_rw [ha,Even.pow_abs (by decide : Even 4)] at H
  let f := fun z => ((L.comp T) z)^4
  have hm : Measurable f := (L.comp T).continuous_of_finiteDimensional.measurable.pow_const 4
  change (∫ z, f z ∂(laws n : Measure (Sample n)).map Prod.fst) ≤ K
  rw [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  exact H

/-- Averaging the fixed-path estimate over the independent Wiener field preserves
the very same fourth-moment constant, at every physical time and every width. -/
theorem drivenPath_linear_fourth {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (L : State n →ₗ[ℝ] ℝ)
    (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) :
    Integrable (fun p : State n × WienerField n => (L (drivenPath ω ε p.1 τ hτ r p.2))^4)
      ((slowLaw laws n).prod (siteWienerLaw n)) ∧
    (∫ p : State n × WienerField n, (L (drivenPath ω ε p.1 τ hτ r p.2))^4
      ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ K := by
  have hi := integrable_slow_stateObservable hω hl ε (L.continuous_of_finiteDimensional.pow 4) hτ hr
  change Integrable (fun p : State n × WienerField n => (L (drivenPath ω ε p.1 τ hτ r p.2))^4) _ at hi
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _ : WienerField n,K ∂siteWienerLaw n := by
      apply integral_mono hi.integral_prod_right (integrable_const _)
      exact fun b => physicalReference_linear_fourth hK (wienerAngle ε b)
        (continuous_wienerAngle ε b) hτ hr L hL
    _ = K := by simp

/-- One normalized physical direction times one direction of squared
energy-dual norm at most `c`. This uses two fourth moments of linear probes. -/
theorem drivenPath_mixed_probe {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (L R : State n →ₗ[ℝ] ℝ)
    (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ z, (R z)^2 ≤ c*(2*totalEnergy ω z)) :
    let f := fun p : State n × WienerField n =>
      (L (drivenPath ω ε p.1 τ hτ r p.2) * R (drivenPath ω ε p.1 τ hτ r p.2))^2
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    Integrable f μ ∧ (∫ p,f p ∂μ) ≤ K*c := by
  let X := fun p : State n × WienerField n => drivenPath ω ε p.1 τ hτ r p.2
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  have hi := integrable_slow_stateObservable hω hl ε
    ((L.continuous_of_finiteDimensional.mul R.continuous_of_finiteDimensional).pow 2) hτ hr
  refine ⟨hi,?_⟩
  change (∫ p, (L (X p)*R (X p))^2 ∂μ) ≤ K*c
  rcases hc.eq_or_lt with ec | cp
  · have zeroR (z) : R z = 0 := by have H := hR z; rw [←ec,zero_mul] at H; nlinarith
    simp [zeroR,←ec]
  let a := Real.sqrt c
  have ha : 0 < a := Real.sqrt_pos.mpr cp
  have ha2 : a^2 = c := Real.sq_sqrt hc
  let V := a⁻¹ • R
  have hV (z : State n) : (V z)^2 ≤ 2*totalEnergy ω z := by
    change (a⁻¹*R z)^2 ≤ _
    rw [←div_eq_inv_mul,div_pow,div_le_iff₀ (by positivity),ha2,mul_comm]
    exact hR z
  obtain ⟨LI,LE⟩ := drivenPath_linear_fourth hω hl hK ε hτ hr L hL
  obtain ⟨VI,VE⟩ := drivenPath_linear_fourth hω hl hK ε hτ hr V hV
  let g := fun p => ((L (X p))^4 + (V (X p))^4)/2
  have gi : Integrable g μ := (LI.add VI).div_const 2
  have ge : (∫ p,g p ∂μ) ≤ K := by
    dsimp only [g]
    change Integrable (fun p => L (X p)^4) μ at LI
    change Integrable (fun p => V (X p)^4) μ at VI
    rw [integral_div,integral_add LI VI]
    linarith only [LE,VE]
  calc
    _ ≤ ∫ p,c*g p ∂μ := by
      apply integral_mono hi (gi.const_mul c)
      intro p
      have hRV : R (X p) = a*V (X p) := by change _ = a*(a⁻¹*R _); field_simp
      change (L (X p)*R (X p))^2 ≤ c*g p
      rw [hRV,←ha2]
      have H : (L (X p)*V (X p))^2 ≤ g p := by
        dsimp only [g]; nlinarith [sq_nonneg ((L (X p))^2-(V (X p))^2)]
      nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg a)]
    _ = c*(∫ p,g p ∂μ) := integral_const_mul ..
    _ ≤ K*c := (mul_le_mul_of_nonneg_left ge hc).trans_eq (mul_comm ..)

end H2Path.Model.ResearchQuestion
