import HeatDissipation
import HeatCoordinates

noncomputable section
open Matrix
namespace H2Path.Model.ResearchQuestion

private theorem bracket_pullback {n} (ω : ℝ) (B L : SqMat (HeatIndex n)) (hL : L.transpose = -L)
    (V : State n → State n) (hV : ∀ u, heatCoords ω (V u) = L.mulVec (heatCoords ω u)) (x y : State n) :
    heatEnergyForm ω (bracket B L) x y =
      heatEnergyForm ω B x (V y) + heatEnergyForm ω B (V x) y := by
  let p := heatCoords ω x
  let q := heatCoords ω y
  have hl := L.dotProduct_transpose_mulVec p (B.mulVec q)
  rw [hL,neg_mulVec,dotProduct_neg,dotProduct_comm (B.mulVec q)] at hl
  simp only [heatEnergyForm_apply,hV,bracket,sub_mulVec,←mulVec_mulVec,dotProduct_sub]
  change p ⬝ᵥ (B *ᵥ L *ᵥ q) - p ⬝ᵥ (L *ᵥ B *ᵥ q) = p ⬝ᵥ (B *ᵥ L *ᵥ q) + (L *ᵥ p) ⬝ᵥ (B *ᵥ q)
  linarith

theorem heatEnergyForm_rotation {n} (ω : ℝ) (B : SqMat (HeatIndex n)) (hB : B.transpose = B)
    (i : Site n) (x : State n) :
    heatEnergyForm ω B x (siteRotation i x) = quadraticValue (heatEnergyForm ω (bracket B (heatSiteMatrix i))) x := by
  rw [quadraticValue,bracket_pullback ω B (heatSiteMatrix i) (heatSiteMatrix_skew i)
    (siteRotation i) (heatCoords_siteRotation ω i),heatEnergyForm_symmetric ω B hB (siteRotation i x) x]
  ring

private def heatMatrixValueLinear {n} (ω : ℝ) (x : State n) : SqMat (HeatIndex n) →ₗ[ℝ] ℝ where
  toFun B := quadraticValue (heatEnergyForm ω B) x
  map_add' := by intro B D; simp [quadraticValue,heatEnergyForm_apply,add_mulVec,dotProduct_add,add_div]
  map_smul' := by intro c B; simp [quadraticValue,heatEnergyForm_apply,smul_mulVec,dotProduct_smul]; ring

/-- The signed elastic and rotation matrix commutators act on the *original*
physical quadratic generator under the energy-coordinate embedding. -/
theorem heatGenerator_pullback {n} (ω : ℝ) (B : SqMat (HeatIndex n)) (hB : B.transpose = B) (x : State n) :
    quadraticGenerator ω (heatEnergyForm ω B) x =
      quadraticValue (heatEnergyForm ω (heatMatrixGenerator (heatHamiltonian n ω) heatSiteMatrix B)) x := by
  let V := heatMatrixValueLinear ω x
  have a : V (bracket B (heatHamiltonian n ω)) = heatEnergyForm ω B x (elasticDrift ω x) := by
    change heatEnergyForm ω (bracket B (heatHamiltonian n ω)) x x / 2 = _
    rw [bracket_pullback ω B _ (heatHamiltonian_skew n ω) (elasticDrift ω) (heatCoords_elasticDrift ω),
      heatEnergyForm_symmetric ω B hB (elasticDrift ω x) x]
    ring
  have j (i : Site n) : V (bracket (bracket B (heatSiteMatrix i)) (heatSiteMatrix i)) =
      heatEnergyForm ω B (siteRotation i x) (siteRotation i x) +
        heatEnergyForm ω B x (siteRotation i (siteRotation i x)) := by
    let J := heatSiteMatrix i
    have d (C : SqMat (HeatIndex n)) := bracket_pullback ω C J (heatSiteMatrix_skew i)
      (siteRotation i) (heatCoords_siteRotation ω i)
    change heatEnergyForm ω (bracket (bracket B J) J) x x / 2 = _
    rw [d (bracket B J) x x,d B x (siteRotation i x),d B (siteRotation i x) x,
      heatEnergyForm_symmetric ω B hB (siteRotation i (siteRotation i x)) x]
    ring
  change _ = V (bracket B (heatHamiltonian n ω) + (1/4 : ℝ) • ∑ i, _)
  simp only [map_add,map_smul,map_sum,a,j,smul_eq_mul,quadraticGenerator]

end H2Path.Model.ResearchQuestion
