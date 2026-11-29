import HeatExpansion
import HeatGeneratorBridge
import HeatWeightedMean

noncomputable section
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace H2Path.Model.ResearchQuestion

variable {n : ℕ}

/-- The terminal form evolved for the remaining microscopic time. -/
def heatRemaining (ω : ℝ) (S : SqMat (HeatIndex n)) (τ r : ℝ) :=
  heatBackward (heatHamiltonian n ω) heatSiteMatrix S (τ-r)

def heatCoeff (ω : ℝ) (S : SqMat (HeatIndex n)) (τ r : ℝ) (p : HeatPair n) : ℝ :=
  heatRemaining ω S τ r p.1 p.2

def heatCoeffPrime (ω : ℝ) (S : SqMat (HeatIndex n)) (τ r : ℝ) (p : HeatPair n) : ℝ :=
  -(heatMatrixGenerator (heatHamiltonian n ω) heatSiteMatrix (heatRemaining ω S τ r)) p.1 p.2

theorem heatCoeff_derivative (ω : ℝ) (S : SqMat (HeatIndex n)) (τ : ℝ) (p : HeatPair n) (r : ℝ) :
    HasDerivAt (fun v => heatCoeff ω S τ v p) (heatCoeffPrime ω S τ r p) r := by
  have h := heatBackward_hasDerivAt (heatHamiltonian n ω) heatSiteMatrix S (τ-r)
  have e := hasDerivAt_pi.mp (hasDerivAt_pi.mp h p.1) p.2
  simpa [heatCoeff,heatCoeffPrime,heatRemaining,Function.comp_def] using
    e.comp r ((hasDerivAt_id r).const_sub τ)

theorem heatRemaining_symmetric (ω : ℝ) (S : SqMat (HeatIndex n)) (hS : S.transpose = S) (τ r : ℝ) :
    (heatRemaining ω S τ r).transpose = heatRemaining ω S τ r :=
  heatBackward_symmetric _ _ (heatHamiltonian_skew n ω) heatSiteMatrix_skew _ hS _

theorem heatCoeff_value (ω : ℝ) (S : SqMat (HeatIndex n)) (τ r : ℝ) (x : State n) :
    weightedHeatValue (heatPairForm ω) (heatCoeff ω S τ) r x =
      quadraticValue (heatEnergyForm ω (heatRemaining ω S τ r)) x :=
  heatPair_diagonal_value ω _ x

theorem heatCoeff_bracket (ω : ℝ) (S : SqMat (HeatIndex n)) (hS : S.transpose = S) (τ r : ℝ) (x : State n) :
    weightedHeatBracket (heatPairForm ω) (heatCoeff ω S τ) r x =
      quadraticBracket (heatEnergyForm ω (heatRemaining ω S τ r))
        (heatEnergyForm ω (heatRemaining ω S τ r)) x := by
  rw [weightedHeatBracket,heatFormSum_bracket]
  simp only [heatCoeff,heatPair_reconstruct ω _ (heatRemaining_symmetric ω S hS τ r)]

theorem heatCoeff_cancel (ω : ℝ) (S : SqMat (HeatIndex n)) (hS : S.transpose = S) (τ r : ℝ) (x : State n) :
    ∑ p : HeatPair n, (heatCoeffPrime ω S τ r p * quadraticValue (heatPairForm ω p) x +
      heatCoeff ω S τ r p * quadraticGenerator ω (heatPairForm ω p) x) = 0 := by
  have h := heatRemaining_symmetric ω S hS τ r
  rw [Finset.sum_add_distrib,heatFormSum_generator]
  simp only [heatCoeffPrime,neg_mul,Finset.sum_neg_distrib,heatPair_diagonal_value,
    heatCoeff,heatPair_reconstruct ω _ h]
  rw [heatGenerator_pullback ω _ h]
  ring

end H2Path.Model.ResearchQuestion
