import HeatCoordinates
import H2Analysis.InitialModes

noncomputable section
open Matrix
namespace H2Path.Model.ResearchQuestion

/-- Each diagonal entry weights one kinetic, bond or pinning energy component. -/
def terminalHeatMatrix (n j : ℕ) : H2Path.SqMat (HeatIndex n) :=
  diagonal (fun a => trigTest j ((a.1.val:ℝ) / size n) / size n)

theorem terminalHeatMatrix_symmetric (n j : ℕ) :
    (terminalHeatMatrix n j).transpose = terminalHeatMatrix n j := by simp [terminalHeatMatrix]

theorem terminalHeatMatrix_value {n} (ω : ℝ) (j : ℕ) (x : State n) :
    quadraticValue (heatEnergyForm ω (terminalHeatMatrix n j)) x = observe ω x (trigTest j) := by
  rw [quadraticValue,heatEnergyForm_apply]
  simp only [terminalHeatMatrix,dotProduct,mulVec_diagonal,Fintype.sum_prod_type]
  unfold observe
  have localEq (i : Site n) :
      (∑ d : Fin 6, heatCoords ω x (i,d) * (trigTest j ((i.val:ℝ)/size n) / size n * heatCoords ω x (i,d))) =
      (trigTest j ((i.val:ℝ)/size n) / size n) * (2 * energyAt ω x i) := by
    rw [← heatCoordinates_energyAt ω x i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [localEq]
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem terminalHeatMatrix_hs_bound (n j : ℕ) :
    H2Path.hs (terminalHeatMatrix n j) (terminalHeatMatrix n j) ≤ 6 / size n := by
  let N := size n
  have hN : 0 < N := by dsimp [N,size]; positivity
  have h (i : HeatIndex n) :
      (trigTest j ((i.1.val:ℝ) / N)/N) * (trigTest j ((i.1.val:ℝ) / N)/N) ≤ 1/N^2 := by
    have hφ := abs_le.mp (trig_le_one j ((i.1.val:ℝ)/N))
    rw [div_mul_div_comm,← sq,← sq N]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hφ.2) (show 0 ≤ 1+trigTest j ((i.1.val:ℝ)/N) by linarith [hφ.1])]
  calc
    _ = ∑ i : HeatIndex n, (trigTest j ((i.1.val:ℝ)/N)/N)*(trigTest j ((i.1.val:ℝ)/N)/N) := by
      simp [H2Path.hs,terminalHeatMatrix,trace,N,diag]
    _ ≤ ∑ _ : HeatIndex n, 1/N^2 := Finset.sum_le_sum fun i _ => h i
    _ = 6/N := by
      simp only [Finset.sum_const,Finset.card_univ,HeatIndex,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      dsimp [N,size,Site]
      push_cast
      field_simp

end H2Path.Model.ResearchQuestion
