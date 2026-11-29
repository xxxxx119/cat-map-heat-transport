import NonuniformInitial

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace H2Path.Model.ResearchQuestion

-- The existence and nonuniformity claims use the same measure and laws.
example : ∃ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
    (∀ ω : ℝ, 0 < ω → legalInitial ω laws ρ) ∧
    (ρ : Measure ℝ) (Ico 0 (1/2)) = 3/4 ∧ (ρ : Measure ℝ) ≠ volume.restrict (Ico 0 1) ∧
    (∫ x, trigTest 3 x ∂(ρ : Measure ℝ)) = 1/Real.pi :=
  nonuniform_legalInitial_exists

example (ω : ℝ) (n : ℕ) : ∀ᵐ w ∂(twoTemperatureLaws n : Measure (Sample n)),
    energyAt ω w.1 0 = 3/2 ∧ energyAt ω w.1 (Fin.last (n+2)) = 1/2 := by
  filter_upwards [twoTemperature_localEnergy ω n] with w hw
  exact ⟨(hw 0).trans (initialProfileEnergy_first n),(hw _).trans (initialProfileEnergy_last n)⟩

example (ω : ℝ) (n : ℕ) (a : State n)
    (ha : ∀ z : State n, (linearEval a z)^2 ≤ 2 * totalEnergy ω z) :
    (∫ w, |linearEval a w.1|^4 ∂(twoTemperatureLaws n : Measure (Sample n))) ≤ 27/4 :=
  twoTemperature_fourth_bound ω a ha

example (ω : ℝ) (n : ℕ) (φ : ℝ → ℝ) :
    initialVar ω (twoTemperatureLaws n : Measure (Sample n)) φ = 0 :=
  kineticLaw_var ω (initialProfileEnergy_nonneg n) φ

example (ω t : ℝ) : heatMode ω initialProfile t 3 = heatMultiplier ω t 3 / Real.pi :=
  initialProfile_heatMode ω t

end H2Path.Model.ResearchQuestion
