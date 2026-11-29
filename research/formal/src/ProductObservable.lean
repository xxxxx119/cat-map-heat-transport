import DynkinElasticBudget

noncomputable section
open H2Path.Model
namespace H2Path.Model.ResearchQuestion

def productValue {n} (B D : BilinearForm n) (x : State n) : ℝ :=
  quadraticValue B x * quadraticValue D x

/-- Covariance density in microscopic physical time. The sitewise angle has
variance rate one half. -/
def quadraticBracket {n} (B D : BilinearForm n) (x : State n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Site n, B x (siteRotation i x) * D x (siteRotation i x)

def productRotation {n} (B D : BilinearForm n) (x : State n) : ℝ :=
  quadraticValue B x * rotationPart D x + quadraticValue D x * rotationPart B x +
    quadraticBracket B D x

def productGenerator {n} (ω : ℝ) (B D : BilinearForm n) (x : State n) : ℝ :=
  quadraticValue B x * quadraticGenerator ω D x + quadraticValue D x * quadraticGenerator ω B x +
    quadraticBracket B D x

theorem continuous_productValue {n} (B D : BilinearForm n) : Continuous (productValue B D) :=
  (continuous_quadraticValue B).mul (continuous_quadraticValue D)

theorem continuous_quadraticBracket {n} (B D : BilinearForm n) : Continuous (quadraticBracket B D) := by
  unfold quadraticBracket
  apply continuous_const.mul
  apply continuous_finsetSum (f := fun i (x : State n) =>
    B x (siteRotation i x) * D x (siteRotation i x)) Finset.univ
  intro i _
  have h := continuous_id.prodMk (continuous_siteRotation (n := n) i)
  exact ((continuous_bilinear_state B).comp h).mul ((continuous_bilinear_state D).comp h)

theorem continuous_productGenerator {n} (ω : ℝ) (B D : BilinearForm n) :
    Continuous (productGenerator ω B D) :=
  (((continuous_quadraticValue B).mul (continuous_quadraticGenerator ω D)).add
    ((continuous_quadraticValue D).mul (continuous_quadraticGenerator ω B))).add
    (continuous_quadraticBracket B D)

theorem quadraticBracket_self {n} (B : BilinearForm n) (x : State n) :
    quadraticBracket B B x = (1/2 : ℝ) * ∑ i : Site n, (B x (siteRotation i x))^2 := by
  simp only [quadraticBracket,pow_two]

theorem quadraticBracket_self_nonneg {n} (B : BilinearForm n) (x : State n) :
    0 ≤ quadraticBracket B B x := by rw [quadraticBracket_self]; positivity

end H2Path.Model.ResearchQuestion
