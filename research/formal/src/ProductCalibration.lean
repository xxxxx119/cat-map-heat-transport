import ProductObservable
import DynkinCalibration

noncomputable section
namespace H2Path.Model.ResearchQuestion

theorem quadraticBracket_energy_left {n} (ω : ℝ) (D : BilinearForm n) (x : State n) :
    quadraticBracket (energyForm n ω) D x = 0 := by
  have h (i : Site n) : energyForm n ω x (siteRotation i x) = 0 := by
    change ∑ k, energyRate ω x (siteRotation i x) k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k=i
    · subst k
      simp [siteRotation,energyRate,quarterTurn,Fin.sum_univ_two]
      ring
    · simp [siteRotation,energyRate,Pi.single_eq_of_ne hk]
  simp [quadraticBracket,h]

private def componentForm {n} (i : Site n) : BilinearForm n := by
  apply LinearMap.mk₂ ℝ (fun x y : State n => x.2 i 0 * y.2 i 0)
  all_goals intros; simp [add_mul,mul_add,smul_eq_mul]
  all_goals ring

/-- For the kinetic energy of a single momentum coordinate, only that site
contributes and the physical coefficient is one half. -/
theorem kinetic_coordinate_bracket {n} (i : Site n) (x : State n) :
    ∃ B : BilinearForm n, (∀ u v, B u v = u.2 i 0 * v.2 i 0) ∧
      quadraticBracket B B x = (1/2 : ℝ)*(x.2 i 0 * x.2 i 1)^2 := by
  refine ⟨componentForm i,fun _ _ => rfl,?_⟩
  rw [quadraticBracket_self]
  congr 1
  rw [Finset.sum_eq_single i]
  · change (x.2 i 0 * (siteRotation i x).2 i 0)^2 = _
    simp [siteRotation,quarterTurn]
  · intro j _ hji
    change (x.2 i 0 * (siteRotation j x).2 i 0)^2 = 0
    simp [siteRotation,Pi.single_eq_of_ne (Ne.symm hji)]
  · simp

end H2Path.Model.ResearchQuestion
