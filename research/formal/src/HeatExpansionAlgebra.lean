import ProductObservable

noncomputable section
namespace H2Path.Model.ResearchQuestion

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem heatFormSum_apply (c : ι → ℝ) (B : ι → BilinearForm n) (x y : State n) :
    (∑ k, c k • B k) x y = ∑ k, c k * B k x y := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem heatFormSum_value (c : ι → ℝ) (B : ι → BilinearForm n) (x : State n) :
    (∑ k, c k * quadraticValue (B k) x) = quadraticValue (∑ k, c k • B k) x := by
  simp only [quadraticValue,heatFormSum_apply,Finset.sum_div,mul_div_assoc]

theorem heatFormSum_generator (ω : ℝ) (c : ι → ℝ) (B : ι → BilinearForm n) (x : State n) :
    (∑ k, c k * quadraticGenerator ω (B k) x) = quadraticGenerator ω (∑ k, c k • B k) x := by
  let ev (u v : State n) : BilinearForm n →ₗ[ℝ] ℝ :=
    { toFun := fun A => A u v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let gen := ev x (elasticDrift ω x) + (1/4:ℝ) • ∑ i : Site n,
    (ev (siteRotation i x) (siteRotation i x) + ev x (siteRotation i (siteRotation i x)))
  have eqgen (A : BilinearForm n) : gen A = quadraticGenerator ω A x := by
    simp [gen,ev,quadraticGenerator,LinearMap.sum_apply,smul_eq_mul]
  simp only [← eqgen,map_sum,map_smul,smul_eq_mul]

theorem heatFormSum_bracket (c : ι → ℝ) (B : ι → BilinearForm n) (x : State n) :
    (∑ j, ∑ k, c j * c k * quadraticBracket (B j) (B k) x) =
      quadraticBracket (∑ k, c k • B k) (∑ k, c k • B k) x := by
  let a (i : Site n) (k : ι) := B k x (siteRotation i x)
  change (∑ j, ∑ k, c j*c k*((1/2:ℝ)*∑ i, a i j*a i k)) = _
  have term (j k : ι) : c j*c k*((1/2:ℝ)*∑ i, a i j*a i k) =
      (1/2:ℝ)*∑ i, (c j*a i j)*(c k*a i k) := by
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [term,← Finset.mul_sum,quadraticBracket,heatFormSum_apply]
  congr 1
  conv_lhs => enter [2,j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]; simp only [Finset.mul_sum,a]

end H2Path.Model.ResearchQuestion
