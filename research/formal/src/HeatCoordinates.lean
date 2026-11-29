import DynkinSplit
import H2Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open Matrix
namespace H2Path.Model.ResearchQuestion

abbrev HeatIndex (n : ℕ) := Site n × Fin 6

/-- In order: two momenta, the two incoming bond differences, then the two
pinned position coordinates. This is an isometry for the physical energy norm. -/
def heatCoords {n : ℕ} (ω : ℝ) : State n →ₗ[ℝ] (HeatIndex n → ℝ) where
  toFun x a := ![x.2 a.1 0,x.2 a.1 1,x.1 a.1 0 - x.1 (prev a.1) 0,
    x.1 a.1 1 - x.1 (prev a.1) 1,ω*x.1 a.1 0,ω*x.1 a.1 1] a.2
  map_add' := by intro x y; funext ⟨i,d⟩; fin_cases d <;> simp <;> ring
  map_smul' := by intro c x; funext ⟨i,d⟩; fin_cases d <;> simp <;> ring

theorem heatCoordinates_energyAt {n} (ω : ℝ) (x : State n) (i : Site n) :
    ∑ d : Fin 6, (heatCoords ω x (i,d))^2 = 2*energyAt ω x i := by
  simp [heatCoords,energyAt,Fin.sum_univ_succ]
  ring

def heatEnergyForm {n} (ω : ℝ) (B : SqMat (HeatIndex n)) : BilinearForm n where
  toFun x := {
    toFun := fun y => dotProduct (heatCoords ω x) (B.mulVec (heatCoords ω y))
    map_add' := by intro y z; simp [Matrix.mulVec_add,dotProduct_add]
    map_smul' := by intro c y; simp [Matrix.mulVec_smul,dotProduct_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change heatCoords ω (x+y) ⬝ᵥ (B *ᵥ heatCoords ω z) = _ + _
    rw [map_add,add_dotProduct]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change heatCoords ω (c • x) ⬝ᵥ (B *ᵥ heatCoords ω z) = c * _
    rw [map_smul,smul_dotProduct]
    rfl

theorem heatEnergyForm_apply {n} (ω : ℝ) (B : SqMat (HeatIndex n)) (x y : State n) :
    heatEnergyForm ω B x y = dotProduct (heatCoords ω x) (B.mulVec (heatCoords ω y)) := rfl

theorem heatEnergyForm_symmetric {n} (ω : ℝ) (B : SqMat (HeatIndex n)) (hB : B.transpose = B) :
    ∀ x y, heatEnergyForm ω B x y = heatEnergyForm ω B y x := by
  intro x y
  simpa only [heatEnergyForm_apply,hB] using B.dotProduct_transpose_mulVec (heatCoords ω x) (heatCoords ω y)

private def heatElasticMap (n : ℕ) (ω : ℝ) : (HeatIndex n → ℝ) →ₗ[ℝ] (HeatIndex n → ℝ) where
  toFun w a := ![w (next a.1,2) - w (a.1,2) - ω*w (a.1,4),
    w (next a.1,3) - w (a.1,3) - ω*w (a.1,5), w (a.1,0) - w (prev a.1,0),
    w (a.1,1) - w (prev a.1,1), ω*w (a.1,0), ω*w (a.1,1)] a.2
  map_add' := by intro x y; funext ⟨i,d⟩; fin_cases d <;> simp <;> ring
  map_smul' := by intro c x; funext ⟨i,d⟩; fin_cases d <;> simp <;> ring

def heatHamiltonian (n : ℕ) (ω : ℝ) : SqMat (HeatIndex n) := LinearMap.toMatrix' (heatElasticMap n ω)

private def heatTurnMap {n} (i : Site n) : (HeatIndex n → ℝ) →ₗ[ℝ] (HeatIndex n → ℝ) where
  toFun w a := if a = (i,0) then w (i,1) else if a = (i,1) then -w (i,0) else 0
  map_add' := by intro x y; funext a; by_cases h : a=(i,0) <;> by_cases k : a=(i,1) <;> simp [h,k] <;> ring
  map_smul' := by intro c x; funext a; by_cases h : a=(i,0) <;> by_cases k : a=(i,1) <;> simp [h,k]

def heatSiteMatrix {n} (i : Site n) : SqMat (HeatIndex n) := LinearMap.toMatrix' (heatTurnMap i)

theorem heatSiteMatrix_apply {n} (i : Site n) (a b : HeatIndex n) :
    heatSiteMatrix i a b = if a=(i,0) ∧ b=(i,1) then 1 else if a=(i,1) ∧ b=(i,0) then -1 else 0 := by
  simp only [heatSiteMatrix,LinearMap.toMatrix'_apply,heatTurnMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
  by_cases a0 : a=(i,0) <;> by_cases a1 : a=(i,1) <;> by_cases b0 : b=(i,0) <;>
    by_cases b1 : b=(i,1) <;> simp [a0,a1,b0,b1,eq_comm]

theorem heatSiteMatrix_skew {n} (i : Site n) : (heatSiteMatrix i).transpose = -heatSiteMatrix i := by
  ext a b
  simp only [Matrix.transpose_apply,Matrix.neg_apply,heatSiteMatrix_apply]
  split_ifs <;> simp_all

private theorem heat_next_eq {n} (i j : Site n) : next i = j ↔ prev j = i := by
  constructor
  · rintro rfl; exact prev_next i
  · rintro rfl; exact next_prev j

theorem heatHamiltonian_skew (n : ℕ) (ω : ℝ) : (heatHamiltonian n ω).transpose = -heatHamiltonian n ω := by
  ext ⟨i,d⟩ ⟨j,c⟩
  fin_cases d <;> fin_cases c <;> simp [heatHamiltonian,heatElasticMap,Pi.single_apply,Prod.mk.injEq]
  all_goals simp only [heat_next_eq i j,heat_next_eq j i,(show j=i ↔ i=j from eq_comm)]

theorem heatCoords_elasticDrift {n} (ω : ℝ) (z : State n) :
    heatCoords ω (elasticDrift ω z) = (heatHamiltonian n ω).mulVec (heatCoords ω z) := by
  rw [heatHamiltonian,LinearMap.toMatrix'_mulVec]
  funext ⟨i,d⟩
  fin_cases d <;> simp [heatCoords,heatElasticMap,elasticDrift,elasticForce,prev_next] <;> ring

theorem heatCoords_siteRotation {n} (ω : ℝ) (i : Site n) (z : State n) :
    heatCoords ω (siteRotation i z) = (heatSiteMatrix i).mulVec (heatCoords ω z) := by
  rw [heatSiteMatrix,LinearMap.toMatrix'_mulVec]
  funext ⟨j,d⟩
  by_cases hj : j=i
  · subst j; fin_cases d <;> simp [heatCoords,heatTurnMap,siteRotation,quarterTurn]
  · fin_cases d <;> simp [heatCoords,heatTurnMap,siteRotation,hj,Pi.single_eq_of_ne hj]

end H2Path.Model.ResearchQuestion
