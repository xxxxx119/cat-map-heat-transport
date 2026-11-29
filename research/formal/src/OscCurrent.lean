import HeatExpansionAlgebra

noncomputable section
namespace H2Path.Model.ResearchQuestion

def oscBond {n} (x : State n) (i : Site n) (d : Fin 2) : ℝ :=
  x.1 (next i) d - x.1 i d

private def oscPair {n} (i : Site n) (x y : State n) : ℝ :=
  ∑ d : Fin 2, (2*(oscBond x i d*(y.2 (next i) d + y.2 i d) +
    oscBond y i d*(x.2 (next i) d + x.2 i d)) +
    (1/2:ℝ)*oscBond x i d*oscBond y i d)

/-- The polarization of the corrector for the outgoing physical bond. -/
def oscLocalCorrector {n} (i : Site n) : BilinearForm n where
  toFun x := {
    toFun := oscPair i x
    map_add' := by intro y z; simp [oscPair,oscBond,Fin.sum_univ_two]; ring
    map_smul' := by intro c y; simp [oscPair,oscBond,Fin.sum_univ_two]; ring }
  map_add' := by
    intro x y; apply LinearMap.ext; intro z
    change oscPair i (x+y) z = oscPair i x z + oscPair i y z
    simp [oscPair,oscBond,Fin.sum_univ_two]; ring
  map_smul' := by
    intro c x; apply LinearMap.ext; intro z
    change oscPair i (c • x) z = c * oscPair i x z
    simp [oscPair,oscBond,Fin.sum_univ_two]; ring

theorem oscLocalCorrector_apply {n} (i : Site n) (x y : State n) :
    oscLocalCorrector i x y = ∑ d : Fin 2, (2*(oscBond x i d*(y.2 (next i) d + y.2 i d) +
    oscBond y i d*(x.2 (next i) d + x.2 i d)) +
    (1/2:ℝ)*oscBond x i d*oscBond y i d) := rfl

theorem oscLocalCorrector_value {n} (i : Site n) (x : State n) :
    quadraticValue (oscLocalCorrector i) x = ∑ d : Fin 2,
      (2 * oscBond x i d * (x.2 (next i) d + x.2 i d) + (1/4:ℝ)*(oscBond x i d)^2) := by
  simp only [quadraticValue,oscLocalCorrector_apply,Fin.sum_univ_two]; ring

def oscCorrector {n} (a : Site n → ℝ) : BilinearForm n := ∑ i, a i • oscLocalCorrector i

theorem oscCorrector_symmetric {n} (a : Site n → ℝ) (x y : State n) :
    oscCorrector a x y = oscCorrector a y x := by
  simp only [oscCorrector,heatFormSum_apply,oscLocalCorrector_apply,Fin.sum_univ_two]
  apply Finset.sum_congr rfl; intro i _; ring

def oscLocalU {n} (ω : ℝ) (x : State n) (i : Site n) : ℝ :=
  ∑ d : Fin 2, ((x.2 i d)^2 - ω^2*(x.1 i d)^2 + oscBond x i d*oscBond x (prev i) d)

def oscWeightedU {n} (ω : ℝ) (a : Site n → ℝ) (x : State n) : ℝ :=
  ∑ i, a i * (oscLocalU ω x (next i) - oscLocalU ω x i)

private theorem osc_all_rotations_twice {n} (x : State n) :
    ∑ i, siteRotation i (siteRotation i x) = ((0, -x.2) : State n) := by
  ext j d <;> fin_cases d <;>
    simp [siteRotation,quarterTurn,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,
      Pi.single_apply,ite_apply]

/-- The physical generator, with angular variance rate 1/2, gives the
outgoing current after subtraction of twice the discrete gradient of U. -/
theorem oscLocal_fdr {n} (ω : ℝ) (x : State n) (i : Site n) :
    bondFlux x i = -2 * (oscLocalU ω x (next i) - oscLocalU ω x i) +
      quadraticGenerator ω (oscLocalCorrector i) x := by
  have hzero (j : Site n) : oscLocalCorrector i (siteRotation j x) (siteRotation j x) = 0 := by
    simp [oscLocalCorrector_apply,oscBond,siteRotation]
  simp only [quadraticGenerator,hzero,zero_add,← map_sum,osc_all_rotations_twice]
  simp [oscLocalCorrector_apply,oscLocalU,oscBond,bondFlux,elasticDrift,elasticForce,
    Fin.sum_univ_two,next_prev,prev_next]
  ring

theorem oscWeighted_fdr {n} (ω : ℝ) (a : Site n → ℝ) (x : State n) :
    ∑ i, a i * bondFlux x i =
      quadraticGenerator ω (oscCorrector a) x - 2 * oscWeightedU ω a x := by
  rw [oscCorrector,← heatFormSum_generator,oscWeightedU,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [oscLocal_fdr ω x i]; ring

end H2Path.Model.ResearchQuestion
