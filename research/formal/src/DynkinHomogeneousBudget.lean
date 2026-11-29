import DynkinWeakStep
import DynkinCalibration

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace H2Path.Model.ResearchQuestion

open private siteTurnOperator from DynkinElasticBudget

private theorem quadraticValue_smul {n} (B : BilinearForm n) (c : ℝ) (x : State n) :
    quadraticValue B (c • x) = c^2 * quadraticValue B x := by
  simp [quadraticValue, smul_eq_mul]
  ring

private theorem quadraticGenerator_smul {n} (ω : ℝ) (B : BilinearForm n) (c : ℝ) (x : State n) :
    quadraticGenerator ω B (c • x) = c^2 * quadraticGenerator ω B x := by
  have hA : elasticDrift ω (c • x) = c • elasticDrift ω x := (elasticOperator n ω).map_smul c x
  have hJ (i : Site n) (v : State n) : siteRotation i (c • v) = c • siteRotation i v :=
    (siteTurnOperator i).map_smul c v
  have pair (u v : State n) : B (c • u) (c • v) = c^2 * B u v := by
    simp [smul_eq_mul]; ring
  simp only [quadraticGenerator,hA,hJ,pair,← mul_add,← Finset.mul_sum]
  ring

private def stepDefect {n} (ω : ℝ) (B : BilinearForm n) (h : ℝ≥0) (x : State n) : ℝ :=
  (∫ u, quadraticValue B (physicalMeshStep ω h x u)
      ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
    quadraticValue B x - (h : ℝ) * quadraticGenerator ω B x

private theorem stepDefect_smul {n} (ω : ℝ) (B : BilinearForm n) (h : ℝ≥0)
    (c : ℝ) (x : State n) : stepDefect ω B h (c • x) = c^2 * stepDefect ω B h x := by
  have step (u : Site n → ℝ) : physicalMeshStep ω h (c • x) u = c • physicalMeshStep ω h x u := by
    change rotationOperator _ ((NormedSpace.exp ((h : ℝ) • elasticOperator n ω)) (c • x)) =
      c • rotationOperator _ ((NormedSpace.exp ((h : ℝ) • elasticOperator n ω)) x)
    rw [map_smul,map_smul]
  simp only [stepDefect,step,quadraticValue_smul,quadraticGenerator_smul,integral_const_mul]
  ring

private def unitMomentum (n : ℕ) : State n :=
  (0,fun i d => if i = 0 ∧ d = 0 then 1 else 0)

private theorem unitMomentum_energy (n : ℕ) (ω : ℝ) : 2 * totalEnergy ω (unitMomentum n) = 1 := by
  unfold totalEnergy
  rw [Finset.sum_eq_single (0 : Site n)]
  · norm_num [unitMomentum,energyAt,Fin.sum_univ_two]
  · intro i _ hi
    simp [unitMomentum,energyAt,hi]
  · simp

/-- The common constant is chosen on the unit energy sphere before the initial
state, the time step and the Gaussian direction. Homogeneity gives the full
pointwise energy factor, including at zero energy. -/
theorem quadratic_elastic_rotation_homogeneous {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (B : BilinearForm n) (hs : ∀ x y, B x y = B y x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (x : State n),
      |(∫ u, quadraticValue B (physicalMeshStep ω h x u)
          ∂Measure.pi (fun _ : Site n => gaussianReal 0 (h/2))) -
        quadraticValue B x - (h : ℝ) * quadraticGenerator ω B x| ≤
          C * (2 * totalEnergy ω x) * (h : ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := quadratic_elastic_rotation_step hω (unitMomentum n) B hs
  refine ⟨C,hC,?_⟩
  intro h x
  change |stepDefect ω B h x| ≤ _
  have en : 0 ≤ totalEnergy ω x := by
    apply Finset.sum_nonneg
    intro i _
    unfold energyAt
    positivity
  let r := Real.sqrt (2 * totalEnergy ω x)
  have hr : r^2 = 2 * totalEnergy ω x := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · have hn := norm_le_of_energy_eq hω x x rfl
    change ‖x‖ ≤ max (r / ω) r at hn
    rw [hz,zero_div,max_self] at hn
    have hx := norm_le_zero_iff.mp hn
    have hd := stepDefect_smul ω B h 0 x
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at hd
    rw [← hr,hz,hx,hd]
    simp
  · let v := r⁻¹ • x
    have hscale : r • v = x := by simp [v,smul_smul,hz]
    have hv : totalEnergy ω v = totalEnergy ω (unitMomentum n) := by
      have E := quadraticValue_smul (energyForm n ω) r⁻¹ x
      simp only [quadraticValue_energyForm] at E
      change totalEnergy ω v = _ at E
      have hv1 : 2 * totalEnergy ω v = 1 := by
        rw [E,show 2*(r⁻¹^2*totalEnergy ω x) = r⁻¹^2*(2*totalEnergy ω x) by ring,←hr]
        field_simp
      linarith [unitMomentum_energy n ω]
    have hvdef : |stepDefect ω B h v| ≤ C*(h:ℝ)^2 := H h v hv
    calc
      |stepDefect ω B h x| = r^2 * |stepDefect ω B h v| := by
        rw [← abs_of_nonneg (sq_nonneg r),← abs_mul,← stepDefect_smul,hscale]
      _ ≤ r^2*(C*(h:ℝ)^2) := mul_le_mul_of_nonneg_left hvdef (sq_nonneg r)
      _ = _ := by rw [hr]; ring

end H2Path.Model.ResearchQuestion
