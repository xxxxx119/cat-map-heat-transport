import HeatCoordinates
import HeatExpansionAlgebra

noncomputable section
open Matrix
namespace H2Path.Model.ResearchQuestion

abbrev HeatPair (n : ℕ) := HeatIndex n × HeatIndex n

/-- Symmetrized coordinate products; no basis of the embedded subspace is needed. -/
def heatPairForm {n} (ω : ℝ) (p : HeatPair n) : BilinearForm n := by
  apply LinearMap.mk₂ ℝ (fun x y : State n =>
    (heatCoords ω x p.1 * heatCoords ω y p.2 + heatCoords ω x p.2 * heatCoords ω y p.1)/2)
  all_goals intros; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem heatPairForm_symmetric {n} (ω : ℝ) (p : HeatPair n) (x y : State n) :
    heatPairForm ω p x y = heatPairForm ω p y x := by
  change (heatCoords ω x p.1 * heatCoords ω y p.2 + heatCoords ω x p.2 * heatCoords ω y p.1)/2 =
    (heatCoords ω y p.1 * heatCoords ω x p.2 + heatCoords ω y p.2 * heatCoords ω x p.1)/2
  ring

theorem heatPair_reconstruct {n} (ω : ℝ) (S : H2Path.SqMat (HeatIndex n))
    (hS : S.transpose = S) :
    (∑ p : HeatPair n, S p.1 p.2 • heatPairForm ω p) = heatEnergyForm ω S := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [heatFormSum_apply,heatEnergyForm_apply]
  let u := heatCoords ω x
  let v := heatCoords ω y
  change (∑ p : HeatPair n,S p.1 p.2*((u p.1*v p.2+u p.2*v p.1)/2)) = dotProduct u (S.mulVec v)
  have hij (i j : HeatIndex n) : S j i = S i j := congrFun (congrFun hS i) j
  let E (i j : HeatIndex n) := u i*(S i j*v j)
  have term (i j : HeatIndex n) : S i j*((u i*v j+u j*v i)/2) = (E i j+E j i)/2 := by
    dsimp only [E]
    rw [hij i j]
    ring
  rw [Fintype.sum_prod_type]
  simp only [term,← Finset.sum_div,Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, E j i) = ∑ i, ∑ j, E i j by rw [Finset.sum_comm]]
  simp only [add_self_div_two,E,dotProduct,Matrix.mulVec,Finset.mul_sum]

theorem heatPair_diagonal_value {n} (ω : ℝ) (S : H2Path.SqMat (HeatIndex n)) (x : State n) :
    (∑ p : HeatPair n, S p.1 p.2 * quadraticValue (heatPairForm ω p) x) =
      quadraticValue (heatEnergyForm ω S) x := by
  rw [quadraticValue,heatEnergyForm_apply,Fintype.sum_prod_type]
  let u := heatCoords ω x
  change (∑ i, ∑ j, S i j * (((u i*u j+u j*u i)/2)/2)) = dotProduct u (S.mulVec u)/2
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end H2Path.Model.ResearchQuestion
