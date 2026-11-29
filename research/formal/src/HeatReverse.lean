import HeatDissipation

noncomputable section
open Matrix Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

theorem heat_reverse_setIntegral (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ r in Icc 0 τ, f (τ-r)) = ∫ r in Icc 0 τ, f r := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]
  simpa using intervalIntegral.integral_comp_sub_left (a:=0) (b:=τ) f τ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem heatBackward_reverse_dissipation (A : SqMat ι) (J : κ → SqMat ι)
    (hA : A.transpose = -A) (hJ : ∀ i, (J i).transpose = -J i) (B : SqMat ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1/2 : ℝ) * (∫ r in Icc 0 τ, ∑ i, hs (bracket (heatBackward A J B (τ-r)) (J i))
      (bracket (heatBackward A J B (τ-r)) (J i))) =
      hs B B - hs (heatBackward A J B τ) (heatBackward A J B τ) := by
  rw [heat_reverse_setIntegral (fun t => ∑ i, hs (bracket (heatBackward A J B t) (J i))
    (bracket (heatBackward A J B t) (J i))) hτ]
  linarith [heatBackward_dissipation A J hA hJ B hτ]

theorem heatBackward_reverse_budget (A : SqMat ι) (J : κ → SqMat ι)
    (hA : A.transpose = -A) (hJ : ∀ i, (J i).transpose = -J i) (B : SqMat ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1/2 : ℝ) * (∫ r in Icc 0 τ, ∑ i, hs (bracket (heatBackward A J B (τ-r)) (J i))
      (bracket (heatBackward A J B (τ-r)) (J i))) ≤ hs B B := by
  rw [heatBackward_reverse_dissipation A J hA hJ B hτ]
  exact sub_le_self _ (heat_hs_nonneg _)

end H2Path.Model.ResearchQuestion
