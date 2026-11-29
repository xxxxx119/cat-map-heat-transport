import OscCurrent
import OscEnergyBounds

noncomputable section
namespace H2Path.Model.ResearchQuestion

def meanNext {n} : Equiv.Perm (Site n) := ⟨next,prev,prev_next,next_prev⟩

def meanSiteSum {n} (a f : Site n → ℝ) : ℝ := (∑ i, a i * f i) / size n

def meanPair {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (f g : Field n) : ℝ :=
  meanSiteSum a (fun i => ∑ d : Fin 2, f i d * g (σ i) d)

def meanQQ {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x : State n) : ℝ := meanPair a σ x.1 x.1
def meanPP {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x : State n) : ℝ := meanPair a σ x.2 x.2
def meanBond {n} (q : Field n) : Field n := fun i d => q i d - q (prev i) d

def meanQ {n} (i : Site n) (d : Fin 2) : State n →ₗ[ℝ] ℝ where
  toFun x := x.1 i d
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def meanP {n} (i : Site n) (d : Fin 2) : State n →ₗ[ℝ] ℝ where
  toFun x := x.2 i d
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def meanProd {n} (f g : State n →ₗ[ℝ] ℝ) : BilinearForm n where
  toFun x := f x • g + g x • f
  map_add' := by intro x y; apply LinearMap.ext; intro z; simp; ring
  map_smul' := by intro c x; apply LinearMap.ext; intro z; simp; ring

theorem meanProd_apply {n} (f g : State n →ₗ[ℝ] ℝ) (x y : State n) :
    meanProd f g x y = f x*g y + g x*f y := rfl

def meanVirialLocal {n} (i k : Site n) : BilinearForm n :=
  ∑ d : Fin 2, ((1/2:ℝ) • (meanProd (meanQ i d) (meanP k d) + meanProd (meanP i d) (meanQ k d)) +
    (1/8:ℝ) • meanProd (meanQ i d) (meanQ k d))

def meanCrossEnergyLocal {n} (ω : ℝ) (i k : Site n) : BilinearForm n :=
  ∑ d : Fin 2, (1/2:ℝ) • (meanProd (meanP i d) (meanP k d) +
    ω^2 • meanProd (meanQ i d) (meanQ k d) +
    meanProd (meanQ i d - meanQ (prev i) d) (meanQ k d - meanQ (prev k) d))

def meanForm {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (F : Site n → Site n → BilinearForm n) :
    BilinearForm n := ∑ i, (a i / size n) • F i (σ i)

def meanVirial {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) := meanForm a σ meanVirialLocal
def meanCrossEnergy {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) := meanForm a σ (meanCrossEnergyLocal ω)

theorem meanForm_value {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (F : Site n → Site n → BilinearForm n)
    (x : State n) : quadraticValue (meanForm a σ F) x = meanSiteSum a (fun i => quadraticValue (F i (σ i)) x) := by
  simp only [meanForm,←heatFormSum_value,meanSiteSum,Finset.sum_div,div_mul_eq_mul_div]

theorem meanForm_gen {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (F : Site n → Site n → BilinearForm n)
    (x : State n) : quadraticGenerator ω (meanForm a σ F) x = meanSiteSum a (fun i => quadraticGenerator ω (F i (σ i)) x) := by
  simp only [meanForm,←heatFormSum_generator,meanSiteSum,Finset.sum_div,div_mul_eq_mul_div]

theorem meanVirial_symmetric {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x y : State n) :
    meanVirial a σ x y = meanVirial a σ y x := by
  simp only [meanVirial,meanForm,meanVirialLocal,LinearMap.sum_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,meanProd_apply]
  apply Finset.sum_congr rfl; intro i _; congr 1; apply Finset.sum_congr rfl; intro d _; ring

theorem meanCrossEnergy_symmetric {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x y : State n) :
    meanCrossEnergy ω a σ x y = meanCrossEnergy ω a σ y x := by
  simp only [meanCrossEnergy,meanForm,meanCrossEnergyLocal,LinearMap.sum_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,meanProd_apply]
  apply Finset.sum_congr rfl; intro i _; congr 1; apply Finset.sum_congr rfl; intro d _; ring

theorem meanVirial_value {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x : State n) :
    quadraticValue (meanVirial a σ) x =
     (meanPair a σ x.1 x.2 + meanPair a σ x.2 x.1)/2 + meanQQ a σ x/8 := by
  rw [meanVirial,meanForm_value]
  simp only [meanPair,meanQQ,meanSiteSum,quadraticValue,meanVirialLocal,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,meanProd_apply,Fin.sum_univ_two,
    Finset.sum_div,Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _; simp [meanQ,meanP]; ring

theorem meanCrossEnergy_value {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) (x : State n) :
    quadraticValue (meanCrossEnergy ω a σ) x =
    (meanPP a σ x + ω^2 * meanQQ a σ x + meanPair a σ (meanBond x.1) (meanBond x.1))/2 := by
  rw [meanCrossEnergy,meanForm_value]
  simp only [meanPP,meanQQ,meanPair,meanSiteSum,quadraticValue,meanCrossEnergyLocal,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,meanProd_apply,Fin.sum_univ_two,
    Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; simp [meanQ,meanP,meanBond]; ring

end H2Path.Model.ResearchQuestion
