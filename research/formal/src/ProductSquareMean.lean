import ProductFixed
import ProductConditionalTransfer
import ProductSquarePrimitive
import ProductSquareCross

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- The second moment of the compensated observable pays precisely the diagonal
product-generator correction. All quantities live on the same actual Wiener path. -/
theorem referenceSquare_centered {n : ℕ} {ω : ℝ} (hω : 0 < ω) {e : ℝ≥0} (he : 0 < e)
    (B : BilinearForm n) (hB : ∀ x y, B x y = B y x) {t : ℝ} (ht : 0 ≤ t) (z : State n) :
    (∫ b, (referenceMartingaleProcess ω e z B t ht t b)^2 -
        (∫ r in Icc 0 t, quadraticBracket B B (drivenPath ω e z t ht r b)) ∂siteWienerLaw n) = 0 := by
  let Z := drivenPath ω (e:ℝ) z t ht
  let F := fun r b => quadraticValue B (Z r b)
  let G := fun r b => quadraticGenerator ω B (Z r b)
  let Γ := fun r b => quadraticBracket B B (Z r b)
  let M := referenceMartingaleProcess ω (e:ℝ) z B t ht
  let N := observableDynkinIncrement ω e z (productValue B B) (productGenerator ω B B) t ht 0 t
  let W := fun b : WienerField n => ∫ r in Icc 0 t, (M t b - M r b) * G r b
  let μ := siteWienerLaw n
  have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have h0t : 0 ∈ Icc (0:ℝ) t := ⟨le_rfl,ht⟩
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have N0 : (∫ b, N b ∂μ) = 0 := observableDynkinIncrement_centered hω e z
    (continuous_productValue B B) (continuous_productGenerator ω B B) ht
    (fixedInitial_product_expectation hω he' z B B hB hB ht htt)
  have Ni : Integrable N μ := integrable_observableDynkinIncrement hω e z
    (continuous_productValue B B) (continuous_productGenerator ω B B) ht h0t htt
  have M0 : (∫ b, M t b ∂μ) = 0 := referenceMartingale_centered hω he' B hB ht z
  have Mi : Integrable (M t) μ := integrable_referenceMartingaleProcess hω e z B ht htt
  obtain ⟨Wi,W0⟩ : Integrable W μ ∧ (∫ b, W b ∂μ) = 0 := square_cross_centered hω he z B hB ht
  have decomp (b : WienerField n) :
      (M t b)^2 - (∫ r in Icc 0 t, Γ r b) =
      (N b - (2*quadraticValue B z)*M t b) - 2*W b := by
    have cZ : ContinuousOn (fun r => Z r b) (Icc 0 t) :=
      continuousOn_referenceState ω (wienerAngle e b) (continuous_wienerAngle e b) z t ht
    have hh := square_compensation_identity ht (fun r => F r b) (fun r => G r b) (fun r => Γ r b)
      ((continuous_quadraticValue B).comp_continuousOn cZ)
      ((continuous_quadraticGenerator ω B).comp_continuousOn cZ)
      ((continuous_quadraticBracket B B).comp_continuousOn cZ)
    have hh' : (M t b)^2 - (∫ r in Icc 0 t, Γ r b) = (N b - 2*F 0 b*M t b) - 2*W b := hh
    simpa only [show F 0 b = quadraticValue B z by simp [F,Z,drivenPath,referenceState_initial]] using hh'
  change (∫ b, (M t b)^2 - (∫ r in Icc 0 t, Γ r b) ∂μ) = 0
  simp_rw [decomp]
  have hsub := integral_sub (Ni.sub (Mi.const_mul (2*quadraticValue B z))) (Wi.const_mul 2)
  simp only [Pi.sub_apply] at hsub
  rw [hsub,integral_sub Ni (Mi.const_mul (2*quadraticValue B z)),
    integral_const_mul,integral_const_mul,N0,M0,W0]
  ring

end H2Path.Model.ResearchQuestion
