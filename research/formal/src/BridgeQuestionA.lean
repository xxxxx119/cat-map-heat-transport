import H2Analysis.FinalSupply
import H2Analysis.OrbitCovariance

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace H2Path.ResearchQuestion

/-- The maximum discrepancy of the two partial-sum paths, including the empty sum. -/
def partialSumMax (n : ℕ) (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0 :=
  (Finset.range (n + 1)).sup fun k =>
    Real.toNNReal (abs (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      (w.1 i - w.2 i)))

/-- Research question only. Zaitsev, Theorem 1 (Sakhanenko), in product-law form.
The two marginals encode independence within each increment vector. The variance
parameter is allowed to be zero. Nonnegative exponential moments use the extended
integral so that a divergent integral cannot satisfy the finite upper bound. -/
def sakhanenkoFiniteExponentialCoupling : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (τ : ℝ), 0 < τ →
    ∀ (μ : Fin n → ProbabilityMeasure ℝ) (v : Fin n → ℝ≥0),
      (∀ i, Integrable (fun x : ℝ => x) (μ i : Measure ℝ)) →
      (∀ i, (∫ x : ℝ, x ∂(μ i : Measure ℝ)) = 0) →
      (∀ i, Integrable (fun x : ℝ => x ^ 2) (μ i : Measure ℝ)) →
      (∀ i, (∫ x : ℝ, x ^ 2 ∂(μ i : Measure ℝ)) = (v i : ℝ)) →
      (∀ i, (∫⁻ x : ℝ, ENNReal.ofReal
        (abs x ^ 3 * Real.exp (abs x / τ)) ∂(μ i : Measure ℝ)) ≤
        ENNReal.ofReal (τ * (v i : ℝ))) →
      ∃ ν : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)),
        (ν : Measure ((Fin n → ℝ) × (Fin n → ℝ))).fst =
          Measure.pi (fun i => (μ i : Measure ℝ)) ∧
        (ν : Measure ((Fin n → ℝ) × (Fin n → ℝ))).snd =
          Measure.pi (fun i => gaussianReal 0 (v i)) ∧
        (∫⁻ w, ENNReal.ofReal (Real.exp (c * (partialSumMax n w : ℝ) / τ))
          ∂(ν : Measure ((Fin n → ℝ) × (Fin n → ℝ)))) ≤
          ENNReal.ofReal (1 + Real.sqrt (∑ i, (v i : ℝ)) / τ)

#check sakhanenkoFiniteExponentialCoupling
#check H2Path.Model.observable_iterate_frequency
#check H2Path.Model.haar_orbit_product
#print axioms H2Path.Model.haar_orbit_product

end H2Path.ResearchQuestion
