import DynkinSplit

noncomputable section
open Set

namespace H2Path.Model.ResearchQuestion

/-- Polarization of the energy specified in Model.lean. -/
def energyForm (n : ℕ) (ω : ℝ) : BilinearForm n := by
  apply LinearMap.mk₂ ℝ (fun x y : State n => ∑ i, energyRate ω x y i)
  · intro x y v
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [energyRate,Fin.sum_univ_two]
    ring
  · intro c x y
    rw [smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [energyRate,Fin.sum_univ_two]
    ring
  · intro x y v
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [energyRate,Fin.sum_univ_two]
    ring
  · intro c x y
    rw [smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [energyRate,Fin.sum_univ_two]
    ring

theorem energyForm_symmetric {n} (ω : ℝ) (x y : State n) :
    energyForm n ω x y = energyForm n ω y x := by
  change ∑ i, energyRate ω x y i = ∑ i, energyRate ω y x i
  apply Finset.sum_congr rfl
  intro i _
  unfold energyRate
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem quadraticValue_energyForm {n} (ω : ℝ) (x : State n) :
    quadraticValue (energyForm n ω) x = totalEnergy ω x := by
  change (∑ i, energyRate ω x x i) / 2 = ∑ i, energyAt ω x i
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [energyAt, energyRate]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem quadraticGenerator_energyForm {n} (ω : ℝ) (z : State n) :
    quadraticGenerator ω (energyForm n ω) z = 0 := by
  have vel : elasticDrift ω z = referenceVelocity ω 0 z := by
    ext i d <;> fin_cases d <;> simp [elasticDrift,referenceVelocity,undoClockRotation]
  have hA : energyForm n ω z (elasticDrift ω z) = 0 := by
    rw [vel]; exact referenceVelocity_energy_rate ω 0 z
  have hJ (i : Site n) : energyForm n ω (siteRotation i z) (siteRotation i z) +
      energyForm n ω z (siteRotation i (siteRotation i z)) = 0 := by
    change ∑ j, energyRate ω _ _ j + ∑ j, energyRate ω _ _ j = 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i
    · subst j
      simp [siteRotation,quarterTurn,energyRate,Fin.sum_univ_two]
    · simp [siteRotation,energyRate,Pi.single_eq_of_ne hj]
  simp [quadraticGenerator,hA,hJ]

/-- A single-site physical quarter-turn fails to commute with the elastic drift,
as witnessed already by its first position coordinate. -/
theorem elastic_site_rotation_noncommute {n} (ω : ℝ) (i : Site n) :
    ∃ x : State n, elasticDrift ω (rotateState (-(Pi.single i (Real.pi/2))) x) ≠
      rotateState (-(Pi.single i (Real.pi/2))) (elasticDrift ω x) := by
  let x : State n := (0, Pi.single i (fun d => if d = 1 then 1 else 0))
  refine ⟨x,fun H => ?_⟩
  have h := congrArg (fun v : State n => v.1 i 0) H
  norm_num [x,elasticDrift,rotateState,undoClockRotation] at h

end H2Path.Model.ResearchQuestion
