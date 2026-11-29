import H2Analysis.WienerDriver
import H2Analysis.SiteHistories

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace H2Path.Model

/-- Squared maximum of the *actual* cat partial sums minus the normalized Wiener
coordinate, at all mesh points from zero through L. -/
def gridSquared (L : ℕ) (x : Plane × WienerPath) : ℝ≥0∞ :=
  (Finset.range (L+1)).sup fun k => ENNReal.ofReal ((
    (∑ i ∈ Finset.range k, siteHistory x.1 i) - x.2 (k : ℝ≥0) / Real.sqrt 2)^2)

theorem measurable_gridSquared (L : ℕ) : Measurable (gridSquared L) := by
  have hterm (k : ℕ) : Measurable fun x : Plane × WienerPath =>
      ENNReal.ofReal (((∑ i ∈ Finset.range k, siteHistory x.1 i) - x.2 (k : ℝ≥0) / Real.sqrt 2)^2) := by
    have hsum : Measurable fun x : Plane × WienerPath => ∑ i ∈ Finset.range k, siteHistory x.1 i :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp (measurable_siteHistory.comp measurable_fst)
    have he : Measurable fun x : Plane × WienerPath => x.2 (k : ℝ≥0) :=
      (continuous_eval_const (k : ℝ≥0)).measurable.comp measurable_snd
    exact ENNReal.measurable_ofReal.comp ((hsum.sub (he.div_const _)).pow_const 2)
  unfold gridSquared
  generalize Finset.range (L+1) = S
  induction S using Finset.induction_on with
  | empty => simpa using (measurable_const : Measurable fun _ : Plane × WienerPath => (⊥ : ℝ≥0∞))
  | insert k S hk ih =>
    simp only [Finset.sup_insert]
    exact (hterm k).max ih

/-- One-site positive-time strong approximation. The quantifier on C precedes
the horizon, and both marginals and the finite maximum use concrete laws. -/
def oneSiteStrongApprox : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ ν : ProbabilityMeasure (Plane × WienerPath),
    (ν : Measure (Plane × WienerPath)).fst = Measure.pi (fun _ : Fin 2 => coordinateHaar) ∧
    (ν : Measure (Plane × WienerPath)).snd = wienerLaw ∧
    (∫⁻ u, gridSquared L u ∂(ν : Measure (Plane × WienerPath))) ≤
      ENNReal.ofReal (C * (1 + Real.log (2 + (L:ℝ)))^4)

/-- Transfer a one-site strong approximation, with no loss in the site-averaged
mesh cost, to the law of the original clocked sample. -/
theorem lift_strong_approx_to_original (hA : oneSiteStrongApprox)
    {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, ∃ κ : ProbabilityMeasure (Sample n × (Site n → WienerPath)),
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.fst = laws n ∧
      (κ : Measure (Sample n × (Site n → WienerPath))).map Prod.snd =
        Measure.pi (fun _ : Site n => (wienerLaw : Measure WienerPath)) ∧
      ((∑ i : Site n, ∫⁻ x, gridSquared L (x.1.2.1 i, x.2 i)
          ∂(κ : Measure (Sample n × (Site n → WienerPath)))) / (n+3 : ℕ)) ≤
        ENNReal.ofReal (C * (1 + Real.log (2+(L:ℝ)))^4) := by
  obtain ⟨C,hC,hν⟩ := hA
  refine ⟨C,hC,fun n L => ?_⟩
  obtain ⟨ν,hy,hB,hcost⟩ := hν L
  obtain ⟨κ,h1,h2,hfd,_⟩ := lift_coupled_wiener hl n ν hy hB
  refine ⟨κ,h1,h2,?_⟩
  rwa [lifted_average_site_cost ν κ hfd _ (measurable_gridSquared L)]

end H2Path.Model

